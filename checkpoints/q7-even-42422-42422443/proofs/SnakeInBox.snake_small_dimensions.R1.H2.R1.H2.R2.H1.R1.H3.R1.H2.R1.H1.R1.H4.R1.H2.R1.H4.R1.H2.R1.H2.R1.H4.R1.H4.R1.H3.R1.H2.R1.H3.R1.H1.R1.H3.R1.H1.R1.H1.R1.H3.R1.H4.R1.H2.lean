import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 1062968269248233492) (lf 90117)) (node (lf 6510092321) (lf 6641611572038928285712) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 7379535397975390371892) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 91265841102886) (lf 1974385) (lf 1974385))) (node (node (lf 900799099506311300) (lf 1008895936393117712) (lf 7748434242956652068902) (lf 900799099506311300)) (node (lf 16040452267) (lf 9298167898639304491024) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 7379562422871689527354) (lf 62127843385361) (lf 62127843385361)) (node (lf 2072701) (lf 909834889686761540) (lf 2072701) (lf 2072701))) (node (node (lf 10035389081661512712200) (lf 107214061633582) (lf 891820483057057852) (lf 10035389081661512712200)) (node (lf 93696104730989123407855638) (lf 1008916274136809496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 9298239987019668127816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3285391) (lf 882780298319003656) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 109964249989192) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 8855301932278463594524) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892551) (lf 860285394758287372) (lf 1892551) (lf 1892551)) (node (lf 3506491) (lf 6272640659568023879692) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3506545) (lf 118758664650788) (lf 1204363)) (node (lf 10773348927598900822020) (lf 7600869285471334072336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328519692063694914) (lf 8265042163909842763828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 1004418177033715754) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 113262784528408) (lf 8707745999584586399782) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 1134992876326060056) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970954113218) (lf 9298239979323086733370) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056887) (lf 111057050402890) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 107214598209590) (lf 1098989372906750020) (lf 14161240211)) (node (lf 35737953558581) (lf 981902372551442456) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 1080981565829988436) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 7231889363602151653384) (lf 3277077) (lf 3277077))) (node (node (lf 10478020867438799962132) (lf 138551552344148) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564855) (lf 1134992876326518812) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 860278798225293332) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1098987170125365260) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 111055640952868) (lf 9463472261)) (node (lf 3825508361) (lf 7379562399781945344016) (lf 3825508361) (lf 3825508361)) (node (lf 1663117) (lf 963869284357554228) (lf 1663117) (lf 1663117)) (node (lf 2023543) (lf 1004418177570586674) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 878301993364799516) (lf 1098986072626987050) (lf 1187981)) (node (lf 8929061901273753084066) (lf 98961684070424) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415303) (lf 981890277923520576) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 118761349439570) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 981886984287633466) (lf 134154915758154) (lf 99516339626117)) (node (lf 4362543129) (lf 7600842270470639566876) (lf 4362543129) (lf 4362543129)) (node (lf 942183) (lf 8855446081551400173658) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 1062924286098374664) (lf 3473695) (lf 3473695))) (node (node (lf 221207) (lf 1135030262339436640) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 837765193840148526) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 134150351478804) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244369) (lf 1098971777499217940) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 118761349333028) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 927820693713305616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 864791189650931766) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693423836756623416) (lf 118760075100216) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 11745239183) (lf 1134996726765027356) (lf 134154915561522) (lf 11745239183)) (node (lf 134702591025331) (lf 102260219002904) (lf 134702591025331) (lf 134702591025331)) (node (lf 15034163400) (lf 9298239982621621616704) (lf 15034163400) (lf 15034163400)) (node (lf 8658034785) (lf 630578717038575624) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 963875884313002048) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 6863008536317934354460) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 882810539452432392) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 1062968268442927112) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 79170474541072) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 8265123225404600696878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 122609640030244) (lf 7584211051) (lf 7584211051)) (node (lf 3490135) (lf 118757188403220) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 801731996492808228) (lf 155655)) (node (lf 12953329809) (lf 7600842263873569800208) (lf 12953329809) (lf 12953329809)) (node (lf 110514274869385) (lf 9297996781644673400884) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132323242064) (lf 122610043371558) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1138699) (lf 107212048367632) (lf 7231952430489609371686) (lf 1138699)) (node (lf 8781505959233624260750) (lf 783712100156669976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 8855301948771138011194) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1711438235534573628) (lf 118760409915460) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 720655664502898824) (lf 963877534721294388) (lf 134153572483132) (lf 720655664502898824)) (node (lf 135802102669491) (lf 113255335444504) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794205) (lf 1080977167783460942) (lf 1794205) (lf 1794205)) (node (lf 3326217) (lf 945830694041714696) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 900805693018800156) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781959) (lf 909832137485139980) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3408249) (lf 134152364376100) (lf 1597587)) (node (lf 30239724199943) (lf 8264952072126085890064) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 8265069185507607035956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 134153237774378) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 119859854393368) (lf 8707773021182350671910) (lf 9887580933094851559428)) (node (lf 92487031319406406334308386) (lf 927837185984806936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 8043681241621995257920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007727) (lf 122610043666506) (lf 1007727) (lf 1007727))) (node (node (lf 29139004465171) (lf 1008906383028650038) (lf 1098993770953326660) (lf 29139004465171)) (node (lf 4362543159) (lf 1008926169741606936) (lf 4362543159) (lf 4362543159)) (node (lf 1585337444088922192) (lf 1080987063388209236) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3408153) (lf 972875385174114312) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 117660831383638) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 9298167905236374257692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846266603) (lf 860285395295158292) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 747678904554389524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 16375054372) (lf 13221601413)) (node (lf 1400875) (lf 8043645186436697161744) (lf 1400875) (lf 1400875)) (node (lf 15906414733) (lf 9298140896832749518900) (lf 15906414733) (lf 15906414733)) (node (lf 8121147447) (lf 1062954527366152242) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286285) (lf 927831143905607708) (lf 1062968270724628522) (lf 1286285)) (node (lf 1482805) (lf 1080962874132037656) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1135012667535818816) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 134154512121919) (lf 2023663) (lf 2023663))) (node (node (lf 98966046916740) (lf 1080966176089964602) (lf 134156257165392) (lf 98966046916740)) (node (lf 106115288719541) (lf 6715425576528734748700) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 9298240000213807661152) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 882780299124572168) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 1135039058432458864) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 900815591039369262) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517284) (lf 105015306240036) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195219) (lf 828743699323617300) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 134156257165348) (lf 7305658333200028598407)) (node (lf 1941645) (lf 963849490866536464) (lf 1941645) (lf 1941645)) (node (lf 999912930287337614) (lf 900819989085880374) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615675) (lf 107758515421244) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 837765199141748782) (lf 134152767111224) (lf 11745222791)) (node (lf 134152768102578) (lf 1135009369000722456) (lf 134152768102578) (lf 134152768102578)) (node (lf 12765696389844703002698) (lf 981894675970031688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8657838145) (lf 1098955284019249160) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 9297978754052024352796) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 105012487913480) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 6124985642184786214924) (lf 3506479) (lf 3506479))) (node (node (lf 1564815) (lf 1080943082922508304) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 1080959576134516782) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 16376127524) (lf 7449927727) (lf 7449927727)) (node (lf 3440987) (lf 882786896194338836) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 909818389160312868) (lf 1138821)) (node (lf 1335331) (lf 8264925050528321617936) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 7896071253637961613364) (lf 14564270277) (lf 14564270277)) (node (lf 16175194349) (lf 134155385225254) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 107212852920344) (lf 1098979475288686630) (lf 9597722763)) (node (lf 16174817455) (lf 864776894657298456) (lf 16174817455) (lf 16174817455)) (node (lf 50033618231379) (lf 1008908577555513402) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599029) (lf 134153573490756) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570453523) (lf 107214464286772) (lf 16375218236) (lf 5570453523)) (node (lf 100617327796375) (lf 113257751363608) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072733) (lf 8265123242996786741326) (lf 2072733) (lf 2072733)) (node (lf 3293453) (lf 747672308961034248) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 113262784872526) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227950108) (lf 7896134290838605381660) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16175112393) (lf 118760074739724) (lf 16175112393) (lf 16175112393)) (node (lf 3473729) (lf 1098976175008923660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 909828284765110308) (lf 2483101701)) (node (lf 819750800901554310) (lf 7084369458605781860368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772377291) (lf 963869282075836468) (lf 15772377291) (lf 15772377291)) (node (lf 9224480056519836713138) (lf 105015306321970) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206980094371930116) (lf 13087211544) (lf 1098993768940060710) (lf 1206980094371930116)) (node (lf 102816619602099) (lf 1008901980485435416) (lf 102816619602099) (lf 102816619602099)) (node (lf 1531270608053633044) (lf 927847081992372288) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974943) (lf 134155385520202) (lf 974943) (lf 974943))) (node (node (lf 46732801155093) (lf 1135007172595253302) (lf 1098989373040967750) (lf 46732801155093)) (node (lf 8120639543) (lf 1135030259721961496) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450596896) (lf 1135039055815114836) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522841) (lf 7305739390291907379208) (lf 3522841) (lf 3522841))) (node (node (lf 10805813397) (lf 1080983770423492698) (lf 10805813397) (lf 10805813397)) (node (lf 12953526433) (lf 6862999539014284247086) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 1004411578487455764) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 81369229459476) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 118760409694244) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 9298023783451228373008) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535523139655) (lf 1080962874669400116) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 105015708975160) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 882803388063383602) (lf 3154255887)) (node (lf 33538661834789) (lf 864791188308672536) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061472918) (lf 963875881427320896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1958079) (lf 129756869156972) (lf 1958079) (lf 1958079))) (node (node (lf 1677910035) (lf 1135009371618508858) (lf 1677910035) (lf 1677910035)) (node (lf 12416630964) (lf 7600869292068403839004) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 860264503768612872) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 972886380290555912) (lf 3375401) (lf 3375401))) (node (node (lf 1319067) (lf 702640708586242064) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 9298086850338686091310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941739) (lf 12818284580) (lf 1941739) (lf 1941739)) (node (lf 3375445) (lf 828743700665794580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852274697) (lf 864770297587589136) (lf 7231889380094826070054) (lf 40133852274697)) (node (lf 61026049810447) (lf 79172890951696) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 1008906378532257846) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980599003) (lf 14497079356) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 107214061338670) (lf 972886383511781432) (lf 1187857)) (node (lf 134152768102548) (lf 963875879145439256) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825607806998102042) (lf 8043744296414825070664) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248952545) (lf 7231790284410349322248) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428896601853558792) (lf 105561169854499) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 8264979100320919928860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876165) (lf 1062954524547579912) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 972858892767887372) (lf 3277107) (lf 3277107))) (node (node (lf 2214830097) (lf 6641530507245635469328) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 7084369478396991160372) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 860285396503117862) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 1098987170662236180) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 134151558971428) (lf 1138823)) (node (lf 417827) (lf 6715425569931664982032) (lf 417827) (lf 417827)) (node (lf 972888033719779464) (lf 864790092555223092) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2105585) (lf 882810541734133802) (lf 2105585) (lf 2105585))) (node (node (lf 11476787339) (lf 102265520603160) (lf 1062940778772791334) (lf 11476787339)) (node (lf 16174817425) (lf 963856087935844376) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 8265105217603160948794) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249050861) (lf 122610043633734) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161191059) (lf 878304194132918326) (lf 16376332348) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 123151745450008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 1080977168320561230) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 8707610875103090622472) (lf 3440913) (lf 3440913))) (node (node (lf 33537319477269) (lf 123156241842260) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 963856087936303132) (lf 516151) (lf 516151)) (node (lf 15436906696) (lf 134149814607884) (lf 15436906696) (lf 15436906696)) (node (lf 3178821) (lf 882782498147827724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 1062950674377408548) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 819734305072136208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 98964100251700) (lf 1663173) (lf 1663173)) (node (lf 138554908754100) (lf 1004413779524010034) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1155211) (lf 878297595318222876) (lf 972878685990748202) (lf 1155211)) (node (lf 133603213615283) (lf 819754091852234776) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248672278) (lf 8855365002464456196160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105591) (lf 14967046224) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840614172431630340) (lf 927843788759089210) (lf 1062968272603676742) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 6641611578635998052380) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 9298140915524447191126) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 8707691939896383438856) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 1080987066810892384) (lf 270363) (lf 270363)) (node (lf 565315) (lf 6863008546213539004462) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 118757188689940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408207) (lf 747678906030800916) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 123156241842243) (lf 118760812396580) (lf 10134560903)) (node (lf 11745452171) (lf 8043681215233716191248) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 837769594302578742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1112522164304265398) (lf 909832140437930040) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3154239495) (lf 1080953531236483100) (lf 1098987172675502130) (lf 3154239495)) (node (lf 33538930286613) (lf 1080963973643681816) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687688) (lf 8855446067257749012544) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658067569) (lf 16376389848) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838921751) (lf 105564055699520) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 8264952078723155656732) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 860278797419986952) (lf 1990891) (lf 1990891)) (node (lf 3522857) (lf 118756383260680) (lf 3522857) (lf 3522857))) (node (node (lf 1826977) (lf 837748699420622864) (lf 1826977) (lf 1826977)) (node (lf 1026930679425286276) (lf 95665565368366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 111063492804644) (lf 16980484325) (lf 16980484325)) (node (lf 3539285) (lf 882786895388966932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 110510650499207) (lf 927848735286345744) (lf 801731997163995174) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 8265123208911926280208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 8265123229802647207990) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250203) (lf 16376127548) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 1008901984982138926) (lf 134152767275064) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 105561169854488) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119115) (lf 9298140907827865796680) (lf 16846119115) (lf 16846119115)) (node (lf 3162371) (lf 765686706262540296) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7379562406379015110684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 860268902083624972) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 882782497342259212) (lf 3424567) (lf 3424567))) (node (node (lf 4362346521) (lf 702640712344371216) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 8855256909476329340980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 882810541465698342) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 945837291111841812) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 134154915315732) (lf 155653)) (node (lf 10805813393) (lf 6715398548333900709904) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 837768492375031860) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856946257) (lf 945860936248999974) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 109960357789828) (lf 1008913528579162128) (lf 8707664934791293583398) (lf 109960357789828)) (node (lf 11745419407) (lf 1080943083460100112) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192721) (lf 7600923351756606799930) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727732019261) (lf 107758515519556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956873) (lf 1135002774548742190) (lf 909834881834975292) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 1080973869248479256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843419) (lf 1135017065582624840) (lf 1843419) (lf 1843419)) (node (lf 3293443) (lf 891787497707962376) (lf 3293443) (lf 3293443))) (node (node (lf 10537361547) (lf 1135017065582231587) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 864776898415689756) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892519) (lf 860288693293219852) (lf 1892519) (lf 1892519)) (node (lf 3522875) (lf 6567788564747913576460) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3539313) (lf 134151827439652) (lf 1335435)) (node (lf 1368103) (lf 810727103401459728) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 8855337974269622157364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 118760074985514) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 13086916632) (lf 1098986072358551590) (lf 1155085)) (node (lf 32439284424723) (lf 810743593928343576) (lf 32439284424723) (lf 32439284424723)) (node (lf 981902380672499858) (lf 1135009369001230394) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056879) (lf 1004418179181199434) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 963877534855512118) (lf 118760409792580) (lf 14161436819)) (node (lf 3825655861) (lf 1008923970718318616) (lf 3825655861) (lf 3825655861)) (node (lf 1827031) (lf 1008926169741606996) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 972870987127537672) (lf 3293461) (lf 3293461))) (node (node (lf 10478020867438799962124) (lf 981902379597906006) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564847) (lf 8043744272225569259548) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 747678908379611156) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 1098989369148653580) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 5369200676) (lf 10000343173)) (node (lf 162731479318564) (lf 7600923328666862616592) (lf 162731479318564) (lf 162731479318564)) (node (lf 15906463885) (lf 9298122882434240004148) (lf 15906463885) (lf 15906463885)) (node (lf 8121147507) (lf 118760075051058) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 972888581595545642) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 963869282075574296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 1008911876090396736) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056431) (lf 122610043732050) (lf 2056431) (lf 2056431))) (node (node (lf 810733704834072708) (lf 981891933633462330) (lf 134154512121936) (lf 810733704834072708)) (node (lf 8120705081) (lf 783712102706954268) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 1008926171352268890) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 134149545885704) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 1135030264486920288) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 837765196256067630) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 134155385077780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293521) (lf 6789203541226405904404) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208417415) (lf 878297594512916496) (lf 134154512121892) (lf 11208417415)) (node (lf 1400973) (lf 8265069165716397735952) (lf 1400973) (lf 1400973)) (node (lf 131405532717199) (lf 8265006136212335362102) (lf 131405532717199) (lf 131405532717199)) (node (lf 206716776947768) (lf 122610043519032) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 13892722831) (lf 1135014318951071772) (lf 1099008063396741170) (lf 13892722831)) (node (lf 134702322573461) (lf 1008908577555300376) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 1135012667536113728) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 6789032397843495747592) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 963877535526600768) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 7084369465202851627036) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 882780300131205128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 134154915217416) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 963849490866044944) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 981880384332185646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 14497079332) (lf 7584211023) (lf 7584211023)) (node (lf 3539287) (lf 1062930883168141332) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 828753594659684388) (lf 155659)) (node (lf 15100813457) (lf 783705505637187600) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 7379562419573154644020) (lf 14564270279) (lf 14564270279)) (node (lf 1657395039200723024) (lf 1062954526560845862) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 828753596270444582) (lf 2885787659)) (node (lf 1581231) (lf 810733698323546136) (lf 1581231) (lf 1581231)) (node (lf 12396716473473078771728) (lf 864793391090106426) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 14020102025499227553852) (lf 122610043617348) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1204243) (lf 1008905283517022260) (lf 118760543928380) (lf 1204243)) (node (lf 101717107859607) (lf 981897974504865816) (lf 101717107859607) (lf 101717107859607)) (node (lf 2072801) (lf 1135020364117213262) (lf 2072801) (lf 2072801)) (node (lf 3178765) (lf 118756382900232) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 981897981551394894) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 8265042150715703230492) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 76972189941772) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 972868788372684812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 101159096746020) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 8855247882485865283600) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 8855364995867386429492) (lf 14698537163) (lf 14698537163)) (node (lf 16846315731) (lf 134155385258026) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206973497100812292) (lf 123156241842200) (lf 118758396526630) (lf 1206973497100812292)) (node (lf 92487031301390908245950482) (lf 95663149137944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 8265042170506912530496) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007711) (lf 134153975185471) (lf 1007711) (lf 1007711))) (node (node (lf 29139004497941) (lf 1008913531129298998) (lf 1062968272469459012) (lf 29139004497941)) (node (lf 35737953558553) (lf 1080983764853276696) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457250336) (lf 123153356161108) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424537) (lf 1098976174740488200) (lf 3424537) (lf 3424537))) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 1080949680529866780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 860288693830090772) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 828743699055018004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 891820483057057828) (lf 13221666949)) (node (lf 32438747488267) (lf 8265006115321614434320) (lf 32438747488267) (lf 32438747488267)) (node (lf 1941645) (lf 8855446060660679245876) (lf 1941645) (lf 1941645)) (node (lf 7986798647) (lf 1062972119552196658) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 927848736091652124) (lf 972878686527619122) (lf 1171471)) (node (lf 33538930286643) (lf 98964099989528) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 8043744292016778559552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023647) (lf 134154513014866) (lf 2023647) (lf 2023647))) (node (node (lf 810733704834072708) (lf 1080971125435793466) (lf 134154915823698) (lf 810733704834072708)) (node (lf 105565532897460) (lf 6862999529118679597084) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 1135030259722158176) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 7748515291257270468616) (lf 3260709) (lf 3260709))) (node (node (lf 778263) (lf 1135039060579942512) (lf 778263) (lf 778263)) (node (lf 11953940565910847266882) (lf 9298059828740921819182) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441600868452) (lf 122607492284452) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227987) (lf 7231952420594004721684) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 6567806593440074252326) (lf 1122313)) (node (lf 15839084684) (lf 981863889644453904) (lf 15839084684) (lf 15839084684)) (node (lf 1071978770998050958) (lf 8265069186607118663734) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255135803) (lf 6375997500) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 864786796906020910) (lf 882806687403638840) (lf 13892706439)) (node (lf 1098979476296319124) (lf 900825483422728216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765570287405265141786) (lf 1008916274136907848) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249050865) (lf 666607514057605128) (lf 17249050865) (lf 17249050865))) (node (node (lf 84626873552489231146975240) (lf 1008913531800387648) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 7084387479601361141788) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 74773166686216) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 6789068428839538032652) (lf 3522863) (lf 3522863))) (node (node (lf 1826959) (lf 79172890460176) (lf 1826959) (lf 1826959)) (node (lf 113812943986823) (lf 9298239972726016966702) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 16375341092) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 972885281584218132) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 91264834125860) (lf 1204357)) (node (lf 303139) (lf 8855220860888101011472) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 8043645206227906461748) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974511) (lf 1004400584847409194) (lf 1974511) (lf 1974511))) (node (node (lf 10403029131) (lf 95668450738200) (lf 882796790993616934) (lf 10403029131)) (node (lf 1581201) (lf 900805692213133336) (lf 1581201) (lf 1581201)) (node (lf 63228026183699) (lf 1080966172667183162) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599021) (lf 134153572704324) (lf 16980599021) (lf 16980599021))) (node (node (lf 10134659219) (lf 1135006073083625524) (lf 118761349333052) (lf 10134659219)) (node (lf 135801968418983) (lf 1135020364117164056) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499271324) (lf 981897976518230094) (lf 138553499271324) (lf 138553499271324)) (node (lf 3326221) (lf 7231871349203642138632) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 131956832239816) (lf 122610043158540) (lf 131956832239816) (lf 131956832239816)) (node (lf 3506497) (lf 972878683977482252) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 101160438923300) (lf 4630585349)) (node (lf 1035927981531652258) (lf 7379517363785671557136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698504331) (lf 981883680853753908) (lf 14698504331) (lf 14698504331)) (node (lf 139104664461493) (lf 122607492366386) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940491) (lf 138549404860440) (lf 1062968270456193062) (lf 9731940491)) (node (lf 100617462112403) (lf 1080959575597105176) (lf 100617462112403) (lf 100617462112403)) (node (lf 186922681532436) (lf 7896134310629814681664) (lf 186922681532436) (lf 186922681532436)) (node (lf 909407) (lf 115455096930384) (lf 909407) (lf 909407))) (node (node (lf 46732801187861) (lf 1135014320695902262) (lf 118760544010310) (lf 46732801187861)) (node (lf 66524279136281) (lf 131949449314328) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821465) (lf 138546787582036) (lf 17248821465) (lf 17248821465)) (node (lf 3375389) (lf 7453313342881852227592) (lf 3375389) (lf 3375389))) (node (node (lf 10805813389) (lf 119859854639194) (lf 10805813389) (lf 10805813389)) (node (lf 17248559289) (lf 810743596075876398) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 118757188206612) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764803079) (lf 89619861889040) (lf 134153572483108) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 7600959357463881646096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 61028331806795) (lf 9298239976024551850036) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781975) (lf 122607895019576) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 134152364458034) (lf 5301739535)) (node (lf 33538661834773) (lf 927841584031383576) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 9298122889031309770816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 129757339123820) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910023) (lf 1135014320964337722) (lf 1677910023) (lf 1677910023)) (node (lf 12886417590) (lf 810733700471226396) (lf 12886417590) (lf 12886417590)) (node (lf 1990887) (lf 860268901815189512) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 1098987169856929800) (lf 3424553) (lf 3424553))) (node (node (lf 1319063) (lf 783705503086870544) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 963865983540953134) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980517101) (lf 14965768228) (lf 16980517101) (lf 16980517101)) (node (lf 3391829) (lf 972878684514353172) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899086345) (lf 864780748316999696) (lf 7453250308979743342630) (lf 4899086345)) (node (lf 11142112669538808283150) (lf 1134986279256752144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434569) (lf 1080963973643927606) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980598971) (lf 14967046204) (lf 16980598971) (lf 16980598971))) (node (node (lf 44531361898509) (lf 963877534318641198) (lf 1098987173078155320) (lf 44531361898509)) (node (lf 1499191) (lf 981890277923356696) (lf 1499191) (lf 1499191)) (node (lf 14698569931) (lf 8265105225299742343240) (lf 14698569931) (lf 14698569931)) (node (lf 17248952513) (lf 666607517010395144) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330428900450345598984) (lf 105564055994432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998078634) (lf 8855274910680699322396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 134153237495816) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 1098959682334261260) (lf 3309875) (lf 3309875))) (node (node (lf 4362346525) (lf 6862891436130552741904) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 7379517383576880857140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194287) (lf 801731999512805414) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 7748542319452104507412) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 828755793682972708) (lf 1204359)) (node (lf 1368227) (lf 6862999522521609830416) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 9298023803242437673012) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 909832139498405930) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 107214866432024) (lf 134151559151654) (lf 11476885643)) (node (lf 131954281660560) (lf 1008892084880637976) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 1008908579166224442) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549869) (lf 134153706717247) (lf 16980549869) (lf 16980549869))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 972886384317087812) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 131948912214040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 9298239990318203011150) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 1098969577670623240) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 123158389325908) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 1008892084881096732) (lf 516143) (lf 516143)) (node (lf 16108011720) (lf 134155385012236) (lf 16108011720) (lf 16108011720)) (node (lf 3195205) (lf 7748515293456293724172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 134152767078436) (lf 2483200005)) (node (lf 3825524773) (lf 7084387473004291375120) (lf 3825524773) (lf 3825524773)) (node (lf 15906463941) (lf 1135006070466052148) (lf 15906463941) (lf 15906463941)) (node (lf 134706416615604) (lf 97862910869554) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731940485) (lf 810737553593761820) (lf 882798990016872490) (lf 9731940485)) (node (lf 102816619585683) (lf 864790088797028376) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 927847084408291392) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105583) (lf 129749620613200) (lf 2105583) (lf 2105583))) (node (node (lf 83418980840616371454885892) (lf 927848738104918074) (lf 134153975234634) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 6715398554930970476572) (lf 3825639449) (lf 3825639449)) (node (lf 876645) (lf 1008923972329013334) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 1098979473275420680) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 1080987068958376032) (lf 270359) (lf 270359)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 122610043224084) (lf 1941613) (lf 1941613)) (node (lf 3457359) (lf 1098969578475929620) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 89619861536784) (lf 134153975185444) (lf 11208302727)) (node (lf 15772016811) (lf 8265042144118633463824) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929432590) (lf 9297996782744185028662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 206716776947830) (lf 105015709139000) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 5301985295) (lf 1080971123422527516) (lf 1098989371698790450) (lf 5301985295)) (node (lf 31339638464533) (lf 100063611633688) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034163414) (lf 1008911877701107776) (lf 15034163414) (lf 15034163414)) (node (lf 8658067553) (lf 134156257845356) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 105558753960000) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 8855247889082935050268) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925315) (lf 801715506838388744) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 134149546049544) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 864770297587499024) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 12818448420) (lf 1941733) (lf 1941733)) (node (lf 3359063) (lf 891794094777925652) (lf 3359063) (lf 3359063)))) (node (node (node (lf 110510650499205) (lf 107212048072720) (lf 7231925408891845099558) (lf 110510650499205)) (node (lf 91277957943849737030778894) (lf 981863891657768976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 8855446061760190873654) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250171) (lf 16375341116) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389073414974177288) (lf 1008913530592428078) (lf 1098993770148020280) (lf 10035389073414974177288)) (node (lf 65424633258007) (lf 1135012667535654936) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698504347) (lf 1008916275747618888) (lf 14698504347) (lf 14698504347)) (node (lf 3187075) (lf 801715503818375176) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 7600923335263932383260) (lf 35738222026805) (lf 35738222026805)) (node (lf 13208400242012120989734) (lf 105012755988492) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506487) (lf 76971182948364) (lf 3506487) (lf 3506487))) (node (node (lf 6509830169) (lf 8264843985735028801552) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 819754096281436212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 891817740720455718) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 118757188567060) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3260771) (lf 1099008061383475220) (lf 548869)) (node (lf 12953329821) (lf 7084333429808762830864) (lf 12953329821) (lf 12953329821)) (node (lf 44535120437257) (lf 8264979113515059462196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657395039200723052) (lf 1004418176765280294) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 109960827576454) (lf 1080953530431176720) (lf 1098976176753754150) (lf 109960827576454)) (node (lf 16040452263) (lf 9298239956233342550032) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771784) (lf 864793388674187322) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 70926889492541) (lf 945863686705791044) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 9731940489) (lf 1135014320159031342) (lf 945863679390810172) (lf 9731940489)) (node (lf 101717107957927) (lf 109959216431128) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101288605) (lf 981897974504915022) (lf 15101288605) (lf 15101288605)) (node (lf 3318163) (lf 909801896485879816) (lf 3318163) (lf 3318163))) (node (node (lf 12550643867) (lf 1135017065582231619) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 105012756185100) (lf 16040911047) (lf 16040911047)) (node (lf 3178813) (lf 6789149493632830849036) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597579) (lf 3252619) (lf 945853783786012708) (lf 1597579)) (node (lf 3691372583) (lf 7896017190651223769104) (lf 3691372583) (lf 3691372583)) (node (lf 12175328513094792527882) (lf 900818889574252596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 118758665084970) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 117658683621400) (lf 972886382303821862) (lf 15944059559947)) (node (lf 63225878470707) (lf 819750793317302296) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089988771729391762) (lf 7600959383852160712768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056863) (lf 118760813355082) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 981884785264377910) (lf 134153572581444) (lf 1220629)) (node (lf 31339772813337) (lf 1080981565829988376) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 1080983764853276756) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 7231925392399170682888) (lf 3326229) (lf 3326229))) (node (node (lf 10478020865789331144716) (lf 1008923977362178134) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 8265105201110486532124) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 860280997248581652) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 1098993767195230220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 14496006180) (lf 13221568645)) (node (lf 162731479318536) (lf 864770298930003984) (lf 162731479318536) (lf 162731479318536)) (node (lf 1941701) (lf 8265123228703135580212) (lf 1941701) (lf 1941701)) (node (lf 8121147495) (lf 118759201955890) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 134151827750954) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 981883680853491736) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415255) (lf 1080969471202066496) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056415) (lf 1062964973599031378) (lf 2056415) (lf 2056415))) (node (node (lf 85771907383428) (lf 1008908582051905594) (lf 129756868477008) (lf 85771907383428)) (node (lf 66524816023577) (lf 7895990175650529263644) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 1080983765390327898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 7305793433487435923464) (lf 3522847) (lf 3522847))) (node (node (lf 516123) (lf 131952335061104) (lf 516123) (lf 516123)) (node (lf 1663171) (lf 864786791604420654) (lf 1663171) (lf 1663171)) (node (lf 1639371844329750628) (lf 105014500835364) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342673) (lf 801722101559345172) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355901063) (lf 810727101253836816) (lf 129756868476964) (lf 13355901063)) (node (lf 1941675) (lf 927820696129224720) (lf 1941675) (lf 1941675)) (node (lf 131405532684431) (lf 864791192066850870) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 1062954527768805432) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 810743601377476654) (lf 882806686598266936) (lf 11745222795)) (node (lf 134702591025301) (lf 1080966172666970136) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626072694859) (lf 8043708267617806041160) (lf 67626072694859) (lf 67626072694859)) (node (lf 8657969249) (lf 7231754255613330292744) (lf 8657969249) (lf 8657969249))) (node (node (lf 963870385950048390) (lf 981890282822516800) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 819740899725983772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 891787499385962504) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 1099008060578168840) (lf 3440943) (lf 3440943))) (node (node (lf 1564823) (lf 981863889643962384) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 8855446057362144362542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 14967046180) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 134150351192084) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 91263491948580) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 7895990169053459496976) (lf 15101075617) (lf 15101075617)) (node (lf 119310502125705) (lf 7600923348458071916596) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657395039200706640) (lf 134153237741606) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5033271307) (lf 1135014318145765392) (lf 972878685722312742) (lf 5033271307)) (node (lf 1433745) (lf 819740897712504856) (lf 1433745) (lf 1433745)) (node (lf 12396716473473078722576) (lf 9298023806540972556346) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1711438235534458940) (lf 1062957277017636932) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 3422724115) (lf 1008913530995081268) (lf 118760812396604) (lf 3422724115)) (node (lf 135802102669479) (lf 1008919572671741976) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843357) (lf 8043744299713359953998) (lf 1843357) (lf 1843357)) (node (lf 3195149) (lf 1062924286098178056) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 900805695434719260) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 945860934504169484) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 1098969577939058700) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3449251) (lf 882806686598234148) (lf 872488965)) (node (lf 100617059360903) (lf 810727105817378832) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772278987) (lf 927840487338524724) (lf 15772278987) (lf 15772278987)) (node (lf 16846315699) (lf 860288695843356722) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930122) (lf 123158389325848) (lf 134151559315494) (lf 1206980094371930122)) (node (lf 92487031319405306755432466) (lf 963865983540641816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 186922681647172) (lf 900825486644019264) (lf 186922681647172) (lf 186922681647172)) (node (lf 1007679) (lf 134153976143946) (lf 1007679) (lf 1007679))) (node (node (lf 46731190542357) (lf 1080963977066709046) (lf 134154915708996) (lf 46731190542357)) (node (lf 66524816023607) (lf 1080987063388209176) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088922144) (lf 1135030259721961556) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3473689) (lf 828737102253850632) (lf 3473689) (lf 3473689))) (node (node (lf 10537361549) (lf 1008926174237950042) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705601568) (lf 9298239962830412316700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 105013293056020) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 81367887282196) (lf 3162443) (lf 3162443)))) (node (node (node (lf 882786900221427845) (lf 3473791) (lf 909834881834975268) (lf 882786900221427845)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 129755929673868) (lf 1008905280631341108) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986667575) (lf 134153237839922) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973579) (lf 107212853379100) (lf 8707691962986127622194) (lf 1140973579)) (node (lf 31339638579237) (lf 1135006070465789976) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 8265105220901695832128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023615) (lf 134154512228434) (lf 2023615) (lf 2023615))) (node (node (lf 98966516703364) (lf 102265521111098) (lf 134156258050156) (lf 98966516703364)) (node (lf 105565532897460) (lf 7084360458003596869660) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876163) (lf 1135039055815180400) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 972885280778911752) (lf 3309861) (lf 3309861))) (node (node (lf 778255) (lf 138549404860536) (lf 778255) (lf 778255)) (node (lf 11953868501719538221060) (lf 927837186387722286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091627) (lf 105015708942372) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277139) (lf 7305739396888977145876) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1140924423) (lf 837759150552727568) (lf 6789167522324991524902) (lf 1140924423)) (node (lf 1433647) (lf 1008885487811330064) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 927841586850152502) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599027) (lf 115461539381308) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892968591) (lf 878307492130979886) (lf 972885284000137272) (lf 13892968591)) (node (lf 1098979476296319124) (lf 927847081589604376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696389844703002650) (lf 1080973869248577608) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249050849) (lf 6789068426640514777096) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330320810210796666888) (lf 1080969474624847936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 7379535384781250838556) (lf 138001260109979) (lf 138001260109979)) (node (lf 1941733) (lf 118756383383560) (lf 1941733) (lf 1941733)) (node (lf 3162419) (lf 666609714691473420) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627507527822) (lf 1134986279256260624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 1135002771931463726) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 16376389668) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 1098986071150592020) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 118758396182564) (lf 1335429)) (node (lf 319523) (lf 783705508053106704) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 8265006135112823734324) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 860288695306485802) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 107214061027352) (lf 909818389160493094) (lf 11476770955)) (node (lf 1974465) (lf 927827290380009496) (lf 1974465) (lf 1974465)) (node (lf 102158438020456222141603906) (lf 102262635135034) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141304224719085) (lf 108858027147334) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 1135014320561684532) (lf 134154512121916) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 117653516222488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1008919574282502222) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 747672310303211528) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 16108011748) (lf 1062954524816015372) (lf 16108011748) (lf 16108011748)) (node (lf 3522881) (lf 1098979473543856140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 945857082320945188) (lf 1409392645)) (node (lf 1035923583015338118) (lf 819734302656217104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1008905279020630068) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554908754148) (lf 882810542271004722) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940491) (lf 138551552344088) (lf 134154915463206) (lf 9731940491)) (node (lf 133602945179827) (lf 95665565057048) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 8043708263219759530048) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 14497079376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83417800140907063963435012) (lf 864793393975787578) (lf 134153706799174) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 1135039055815114776) (lf 4362543157) (lf 4362543157)) (node (lf 15101272225) (lf 8265123247394833252438) (lf 15101272225) (lf 15101272225)) (node (lf 3391773) (lf 828737103596027912) (lf 3391773) (lf 3391773))) (node (node (lf 10537312397) (lf 1135026963804553306) (lf 10537312397) (lf 10537312397)) (node (lf 1153027620231119008) (lf 8264952088618760306734) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 81370236452884) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 134150350995476) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 89620667195420) (lf 118760543928356) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 900799095949033488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028331806791) (lf 1135006070466347060) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781943) (lf 882810542673657912) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 1008895937198424092) (lf 972885283597484082) (lf 3154239499)) (node (lf 29140480991253) (lf 100061195714584) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 8855419045659984740416) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105473) (lf 16376332479) (lf 2105473) (lf 2105473))) (node (node (lf 3691192343) (lf 927847087293972544) (lf 3691192343) (lf 3691192343)) (node (lf 12886417588) (lf 7896017197248293535772) (lf 12886417588) (lf 12886417588)) (node (lf 1892547) (lf 666607518017028104) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 972888579313844232) (lf 3457321) (lf 3457321))) (node (node (lf 1319055) (lf 810727101253746704) (lf 1319055) (lf 1319055)) (node (lf 15369576645) (lf 1008901980485746734) (lf 15369576645) (lf 15369576645)) (node (lf 16980517101) (lf 107764957872164) (lf 16980517101) (lf 16980517101)) (node (lf 3424597) (lf 8707691946493453205524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899151881) (lf 864770297789153296) (lf 7748398214159633039398) (lf 4899151881)) (node (lf 11142328850567594852390) (lf 963849493148254224) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523123217) (lf 100063611879478) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315739) (lf 129755190755388) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361898505) (lf 981880387217866798) (lf 972888582535069752) (lf 44531361898505)) (node (lf 31339772796967) (lf 1008911876090232856) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119123) (lf 8265123239698251857992) (lf 16846119123) (lf 16846119123)) (node (lf 17248821441) (lf 972858892499451912) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345582600) (lf 105561169879104) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078618) (lf 837755300651417628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 134149546172424) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 747674506507878412) (lf 3326259) (lf 3326259))) (node (node (lf 6509830173) (lf 7084252365015470014480) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 819754093865517108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943823) (lf 860288695038050342) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 972888580119150612) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 93462515236900) (lf 1335431)) (node (lf 1400995) (lf 7084360451406527102992) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 7600959377255090946100) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 93464864358442) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 105564055535640) (lf 882796791798988838) (lf 13624369291)) (node (lf 1466419) (lf 1080949679992307736) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 9298167921729048674362) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153060609606975724) (lf 134153706922054) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 1098987173883461700) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8053751832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 981902372551442516) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 6789167505832317108232) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 131954482479188) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 1080949679992766492) (lf 1581247) (lf 1581247)) (node (lf 16107995336) (lf 105013292859412) (lf 16107995336) (lf 16107995336)) (node (lf 3227973) (lf 972885281047347212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 107756703416356) (lf 4630683653)) (node (lf 2617548809) (lf 837748701165731856) (lf 2617548809) (lf 2617548809)) (node (lf 13624713357) (lf 8043744285419708792884) (lf 13624713357) (lf 13624713357)) (node (lf 1135041812513980596) (lf 122607492530226) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537279629) (lf 878300893853155356) (lf 1062942977796046890) (lf 10537279629)) (node (lf 133603213598867) (lf 900818886352863256) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415315) (lf 9298086860234290741312) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105567) (lf 16375341136) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371656237060) (lf 107214866645050) (lf 1098993771355979850) (lf 83418980840616371656237060)) (node (lf 8120639541) (lf 6862972507520915324956) (lf 8120639541) (lf 8120639541)) (node (lf 942181) (lf 9298167937122211463254) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 909801896486076424) (lf 3408159) (lf 3408159))) (node (node (lf 270351) (lf 123156242038880) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 1062954525352886292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178833) (lf 6789167512429386874900) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 107212047581200) (lf 14496170020) (lf 13355786375)) (node (lf 12550758539) (lf 900799098364952592) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 7379562420672666271798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1693423836756623416) (lf 101161445752888) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 9731956875) (lf 89620667629596) (lf 134152364621874) (lf 9731956875)) (node (lf 33538661720085) (lf 1135007169977434136) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564376776) (lf 9298167925027583557696) (lf 14564376776) (lf 14564376776)) (node (lf 8658067521) (lf 134156257165407) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 107215269298240) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 810733702887145500) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 860288693024784392) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 972892977360420872) (lf 3244331) (lf 3244331))) (node (node (lf 1269903) (lf 900799095143333904) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 963865985822670894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2072813) (lf 6375997476) (lf 2072813) (lf 2072813)) (node (lf 3408215) (lf 909808493555843092) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 963877532305375248) (lf 7453286337776762372134) (lf 79174032212100)) (node (lf 11745452199) (lf 8855446040869469945872) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 1008906380142968886) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846119099) (lf 16376389692) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035389081661512728588) (lf 1080959579020197934) (lf 1062968271664152632) (lf 10035389081661512728588)) (node (lf 93694038668630720082395158) (lf 109956800512024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16846119067) (lf 9298167929425630068808) (lf 16846119067) (lf 16846119067)) (node (lf 3219847) (lf 828737101985251336) (lf 3219847) (lf 3219847))) (node (node (lf 6107127827) (lf 981894680869027912) (lf 6107127827) (lf 6107127827)) (node (lf 35738222026781) (lf 864776895999770652) (lf 35738222026781) (lf 35738222026781)) (node (lf 1958119) (lf 860278797688422412) (lf 1958119) (lf 1958119)) (node (lf 3359035) (lf 118756651335692) (lf 3359035) (lf 3359035))) (node (node (lf 4362346513) (lf 702640714760290320) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 9297978767246163886132) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 909832139229970470) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 134150351355924) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 765703198936973348) (lf 90119)) (node (lf 15100813469) (lf 7379481334988652527632) (lf 15100813469) (lf 15100813469)) (node (lf 13490512069) (lf 837768494790950964) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792662171728) (lf 118760074952742) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 109960827576452) (lf 89619862323216) (lf 828753594928267302) (lf 109960827576452)) (node (lf 96218744414351) (lf 1134986279257047056) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632502259728) (lf 8265006138411358617658) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1711438235534573676) (lf 118760410701892) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 10805715081) (lf 107214463991860) (lf 118760409694268) (lf 10805715081)) (node (lf 101717107957911) (lf 1135017065582231576) (lf 101717107957911) (lf 101717107957911)) (node (lf 2072795) (lf 1008919572671791182) (lf 2072795) (lf 2072795)) (node (lf 3326211) (lf 74772159692808) (lf 3326211) (lf 3326211))) (node (node (lf 14698127515) (lf 113262784577614) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 7600959364060951412764) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 882810539720867852) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 747674507984289804) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335443) (lf 3375481) (lf 118759201587236) (lf 1335443)) (node (lf 3154436103) (lf 8043591143241168617488) (lf 3154436103) (lf 3154436103)) (node (lf 12175328519691862294538) (lf 927840484922605620) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 1062954526829281322) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 117660831105048) (lf 7748542329347709157414) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 900815587817930776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 900825484228100160) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007735) (lf 118760812568650) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074131) (lf 981891933365026870) (lf 972892981386952772) (lf 46730922074131)) (node (lf 66524279136309) (lf 1135024762163740696) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 119854821228628) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 7748434226463977652232) (lf 3375385) (lf 3375385))) (node (node (lf 10478020867438799912972) (lf 1080981571400237142) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11806208975238779568160) (lf 1008892086491807772) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040960235) (lf 1004396185324437524) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 134154915250188) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 129749620326436) (lf 10000375941)) (node (lf 162731479302152) (lf 7896071233846752313360) (lf 162731479302152) (lf 162731479302152)) (node (lf 1613965) (lf 981883682867068980) (lf 1613965) (lf 1613965)) (node (lf 8121147479) (lf 122610043469874) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155205) (lf 878307490923020316) (lf 1098993769208496170) (lf 1155205)) (node (lf 8929061901273685835922) (lf 1008905279020367896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 105561170018368) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383))) (node (node (lf 98966516703378) (lf 1008913531397734458) (lf 16376332368) (lf 98966516703378)) (node (lf 8120639513) (lf 783712105122873372) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1080987063925211232) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 7453367386077380771848) (lf 3178789) (lf 3178789))) (node (node (lf 778267) (lf 131954482544752) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868458) (lf 105014769303588) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162451) (lf 1098976175545794580) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 810727102260609040) (lf 16376332324) (lf 13356032135)) (node (lf 15906201741) (lf 9298086833846011674640) (lf 15906201741) (lf 15906201741)) (node (lf 1071978770998051014) (lf 9298023804341949300790) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 107764957872188) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 878301994572759086) (lf 118759604322360) (lf 13892706443)) (node (lf 101167217918100) (lf 102262634922008) (lf 101167217918100) (lf 101167217918100)) (node (lf 50033349713947) (lf 9298086864632337252424) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657969217) (lf 972854494452875272) (lf 8657969217) (lf 8657969217))) (node (node (lf 13745439023113) (lf 981891934036115520) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 819740902141902876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 666609713080860684) (lf 3457327) (lf 3457327))) (node (node (lf 1826967) (lf 1008885487810838544) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 1008901982096457774) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960495) (lf 129755190755364) (lf 7449960495) (lf 7449960495)) (node (lf 3391835) (lf 7453367392674450538516) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 882796790993436708) (lf 1106053)) (node (lf 1008911880453062800) (lf 8043564121643404345360) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 864790090139303988) (lf 13490512009) (lf 13490512009)) (node (lf 16175194349) (lf 134151559438374) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033517067) (lf 89620666875928) (lf 8707691956389057855526) (lf 5033517067)) (node (lf 1974447) (lf 837755296490422296) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 9298059835337991585850) (lf 1728595) (lf 1728595)) (node (lf 139105067245805) (lf 134153572483135) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570207763) (lf 98966986227764) (lf 14496170044) (lf 5570207763)) (node (lf 135802102669463) (lf 1080977167783411736) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980385949) (lf 9298122896727891165262) (lf 16980385949) (lf 16980385949)) (node (lf 3244301) (lf 134149545689096) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 11658630518499585720348) (lf 9298059818845317169180) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16175128777) (lf 1004418175020449804) (lf 16175128777) (lf 16175128777)) (node (lf 3440961) (lf 7231925394598193938444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 891813885987192868) (lf 1409359877)) (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 9298086853637220974644) (lf 13893197963) (lf 13893197963)) (node (lf 16309182643) (lf 1004403883919212594) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094170578948) (lf 131952334995480) (lf 972892979373686822) (lf 1206980094170578948)) (node (lf 92487031319406406267060242) (lf 981880382318559256) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 186922681647124) (lf 9298059838636526469184) (lf 186922681647124) (lf 186922681647124)) (node (lf 974959) (lf 134153975357514) (lf 974959) (lf 974959))) (node (node (lf 46730922074117) (lf 1080971125167358006) (lf 1099008064604700740) (lf 46730922074117)) (node (lf 3825655833) (lf 123153356161048) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450596896) (lf 131949449314388) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 7231952413996934955016) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 1008926176385433690) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 1134992876326813724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 882810540257738772) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 882786895388770324) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 3506559) (lf 107757508788260) (lf 1105927)) (node (lf 10994520702000933650442) (lf 864770301345923088) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 134155385323570) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973575) (lf 963877533110681628) (lf 1098979476093993010) (lf 1140973575)) (node (lf 31339638579221) (lf 837769590141796376) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 8855401031261475225664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958111) (lf 134155385585746) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 107214866939962) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 7379508363183486566428) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 105014501302310) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1098986070345285640) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614215221262) (lf 138551552344184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 927837188803641390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484331) (lf 122607894986788) (lf 16980484331) (lf 16980484331)) (node (lf 3342675) (lf 7453313349478921994260) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1677860873) (lf 878304191582781456) (lf 765703200144965670) (lf 1677860873)) (node (lf 61026049810471) (lf 1080943082922999824) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 963870381587464246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599019) (lf 122609640030268) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600842263877932630150) (lf 927848737299611694) (lf 1098986073566511160) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 105558753935384) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696389844702937114) (lf 109959216529480) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050817) (lf 666607515668217864) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598996) (lf 1080971125838446656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 837755298235498524) (lf 138001260044443) (lf 138001260044443)) (node (lf 2007269) (lf 122610043125768) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 7231790286609372577804) (lf 3227955) (lf 3227955))) (node (node (lf 2214830105) (lf 6420169578360718196752) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 6863008549512073887796) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343)) (node (lf 3539291) (lf 7748524305053594992660) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1062940778772611108) (lf 1597573)) (node (lf 352291) (lf 9297942718657935556624) (lf 352291) (lf 352291)) (node (lf 14564270217) (lf 8855301945472603127860) (lf 14564270217) (lf 14564270217)) (node (lf 17248952557) (lf 105014769451050) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 107214597963800) (lf 118758396362790) (lf 13624254603)) (node (lf 1974417) (lf 85767544340504) (lf 1974417) (lf 1974417)) (node (lf 102157552558725185994768402) (lf 1135009369000935482) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249050869) (lf 1004418178912763974) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 129756868476988) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 119852807913496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 9298167932724164952142) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 972868788104249352) (lf 3408145) (lf 3408145))) (node (node (lf 15944730714125) (lf 119859854393428) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 927827293198991388) (lf 516155) (lf 516155)) (node (lf 131956832239816) (lf 134153237528588) (lf 131956832239816) (lf 131956832239816)) (node (lf 3547567) (lf 882782497342455820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 118759604289572) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8264961079325340647440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1080962874132299828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135041812513980596) (lf 1004411580500721714) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 1098976177022189610) (lf 10537246859)) (node (lf 102816485367955) (lf 1135002771930857496) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248672326) (lf 8265069192104676802624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105595) (lf 14496292944) (lf 2105595) (lf 2105595))) (node (node (lf 83418980840616371656237074) (lf 878307492936286266) (lf 1098993771087544390) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 138546787581976) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564909216) (lf 981902374564741206) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490077) (lf 972878683709046792) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 1135026965952036954) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 810743598491795502) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 118760074805268) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 6789149498030877360148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 105564055560256) (lf 134153706717220) (lf 9597689991)) (node (lf 12550791339) (lf 7896107262643771342864) (lf 12550791339) (lf 12550791339)) (node (lf 61028197556295) (lf 7084387493895012302902) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577650871) (lf 891817741928415288) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 1008913529384468508) (lf 1098986073163857970) (lf 5301723147)) (node (lf 33538930286629) (lf 1008906378532012056) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159866687688) (lf 981890279936835648) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658067577) (lf 16376332383) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 927848738507571264) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 8043591149838238384156) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 105012487553032) (lf 1892515) (lf 1892515)) (node (lf 3506473) (lf 1098989368880218120) (lf 3506473) (lf 3506473))) (node (node (lf 1564833) (lf 819734300642705424) (lf 1564833) (lf 1564833)) (node (lf 13490495621) (lf 1080959575597416494) (lf 13490495621) (lf 13490495621)) (node (lf 1974509) (lf 108864469516324) (lf 1974509) (lf 1974509)) (node (lf 3490133) (lf 1098979474080727060) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 878307490117713936) (lf 8707628905994274553894) (lf 79791760533807327459983364)) (node (lf 11142328850567594852366) (lf 9298122862643030704144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192783) (lf 8043744286519220420662) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315707) (lf 16375078972) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361882121) (lf 981891932828155950) (lf 118759604486200) (lf 44531361882121)) (node (lf 65424767508531) (lf 1080969471201902616) (lf 65424767508531) (lf 65424767508531)) (node (lf 14698569883) (lf 981894677983346760) (lf 14698569883) (lf 14698569883)) (node (lf 1157563658807279808) (lf 1098959682065825800) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269787) (lf 107215269593152) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 9297996768450533867548) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 134155384979464) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 828739301008506892) (lf 3359031) (lf 3359031))) (node (node (lf 2214797329) (lf 7379400270195359711248) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 8264961099116549947444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 105014501015590) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 1098989369685524500) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 882798990016725028) (lf 1597575)) (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 900818887158333492) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 945860936517435434) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 107215269134360) (lf 972885282792177702) (lf 13624500363)) (node (lf 32439284441139) (lf 85769960259608) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1080966173204283450) (lf 133605092909203) (lf 133605092909203)) (node (lf 1056891) (lf 134155385487430) (lf 1056891) (lf 1056891))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 972888583340376132) (lf 12013756563)) (node (lf 1515577) (lf 138546787287064) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 1008923970718318676) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 765686707470549000) (lf 3522833) (lf 3522833))) (node (node (lf 10477894764999764770828) (lf 13087211604) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564859) (lf 85769960718364) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 122605478903828) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 1098986070613721100) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 108856349261860) (lf 4630814725)) (node (lf 3825524745) (lf 9297996761853464100880) (lf 3825524745) (lf 3825524745)) (node (lf 1941707) (lf 8265105214304626065460) (lf 1941707) (lf 1941707)) (node (lf 138554908639412) (lf 945860937054306354) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10537279629) (lf 819744752848519196) (lf 972885283060613162) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 927840484519739416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 963875879145603136) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105535) (lf 118761350226002) (lf 2105535) (lf 2105535))) (node (node (lf 99516339626131) (lf 963877535123947578) (lf 1062968272872112202) (lf 99516339626131)) (node (lf 66524279119897) (lf 7084333436405832597532) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 1080981566367072342) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 118756383096840) (lf 3440927) (lf 3440927))) (node (node (lf 778273) (lf 123158389522528) (lf 778273) (lf 778273)) (node (lf 680003) (lf 7084387489496965791790) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 134153237594132) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211601) (lf 765693304540315668) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 16375218212) (lf 11208351879)) (node (lf 15772115115) (lf 9298059812248247402512) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717255) (lf 7600923349557583544374) (lf 131405532717255) (lf 131405532717255)) (node (lf 206716307161144) (lf 945860937456959544) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 9731956871) (lf 107212853674012) (lf 8707809056576439468082) (lf 9731956871)) (node (lf 101716973740181) (lf 864793387331960856) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 1080969471739166784) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658034801) (lf 134156258107500) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 963875879145439267) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 9297969746852769595420) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 105012487749640) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 1098993766926794760) (lf 3260715) (lf 3260715))) (node (node (lf 1564827) (lf 927820693310210064) (lf 1564827) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 9298122879135705120814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 115461539381284) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 81369229656084) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900799099506311300) (lf 981891930814890000) (lf 801731998506172454) (lf 900799099506311300)) (node (lf 11745452175) (lf 1008885489422041104) (lf 11745452175) (lf 11745452175)) (node (lf 53331750363153) (lf 1080963974181027894) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298289549712696230074) (lf 891820484734795844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035389081661512728584) (lf 1080971124630487086) (lf 134154915610680) (lf 10035389081661512728584)) (node (lf 93696104730989123407855654) (lf 981894675969933336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 1080973869785677896) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227907) (lf 74770817515528) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 1008916278633300040) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 8265006121918684200988) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023655) (lf 860280996711710732) (lf 2023655) (lf 2023655)) (node (lf 3391803) (lf 134149814124556) (lf 3391803) (lf 3391803))) (node (node (lf 6509830161) (lf 9297861653864642740240) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453701) (lf 7084387492795500675124) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855513644349823500462) (lf 105014501179430) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 1098993767732101140) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p31122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fe10f863e88d3149423444678a4a119a236c52508d90c5e1d0831686370e8418d431d87420c72250c3c709410de61cf837886e70e7c1b94371873e0dc211bc21b046d08ce10d82328473086c11c515d843a457215fc21f057d0b0e10f82c289530f1c25444a3878e128a118c21b04610fe61e183f889a7148c26944d18a461342267c523099d0c561d0831486330e8418c42c7843e0b1a160c21f05810b1610f82c484c3087413043fb87860fea1fbc3c307ed0fce1e183f287eb0f0c1fa44a7878e129a265c5230995133629184cca4fb17c48af45018a421402937c3c324dd48b61e3922ca32b148c8ca51b7843e46da8cec3a12339172e10d85caa4f7010c9198142a4f305bc93bc7f70e5720b439542358b1a08d239ec73d039d49d62b785950aa618da3a9c82d0ea51f863fe87e08ef320b43bc527384ae0dc2938c185036d49be033858d07f5039607480e500550f461dc83d0a4db155400f91d4a4d7145c374852ca2b306348ac526986fa4912252c3c70949499e0f9837d02f20682932c18f01ba07b2931c6e10a36497424887e50fce211c41e87f30fba14b40dd84b8a4c315b42cc525f8dc2494c0fa87ff03421ce63cb8738a48b0804922525d82fe19ac24884eca4b719cc1b945318a2e14c21ecc04507b1135e291851f09ad49662c185988bdb17bc2f68562a4af145c370852d0cb649563fb882b905a20aa929c51703ea14b2928c34706620d0c568524f8b06165291ec04300f9129631784a4a47748f491d524d830602dc0db524b8dd6175434e51159f7642c425590a2a2133f9488a84ab2211129609184a4a4932c740378a70a48f0df457352458a2e1ba429691c50759490e0bd849109d549061e285b70ac548fe597806f14fd0dd61cf8374a47b0d041978c64a4772b6c1948af8a47304642535237802e007c03e523580860514919c01b00f948c6291851f09b548be02d8236a45b148429184a0a457162c2c386d285570864155522989563d3264acb9f192a0df46635227878e046425252258ce60dd28ddc6eb23750ed637783b4a4470f1c25252218086020a90fd11d22421144892521d8436160c119517981a20e642f286e5090647243058763a2f21d8a90dc0d104f10dde1cf8376a4330e7c3398376a42f1b5c34445fba42248522fbc5fb0bee158a1e6c3b90799485610b808b04a914de3788536a427168c10b808b23f60954908c7cd0e15456e8ad921124262fc41a28bfaa4270cac1998c18a423456c5658ab9065a2aea907c6d90d1145c61de85a522e2483610b808f04a9482e2b383d28f431fc43d047238fe21c8a904c6190c261b4a392c7890e49481e2a885530cfd45862c69160a40b04cc0d05203873a1bd410683b4a40317941cd80d104ed206641d883d103147fe36e83aa8a5f145c37284830a5d47f61dc8567079d47ee04591a8a3f315a42d182170116088412991f78f9a1d1a8f9c6f523e547d604782528edb20d43b651f38a3e083429b51f181c604228f7d1ef048208fc80751efa11208f481651eda0a615a489751eba29247a62b39124a3cf048c254430187320c028e0c3952381479601983ce846b086c03382850469478e3c591e1908e1d8a8efc1d703d204228eec7f50e6b20f439a51db8c9246fa8ecc60b22f21eda336c66f0cda158a8ebc5af0bfd475610d8234a2c3086c8b051d3873a0ed28e8c56f0b29473e0e180fca39b05ec27751cb8bca182a8e4c5e5044a09e2235c52501da11aa8e3c5170402470429791c58f261fee3fe87faa3870e6419491c184020eba8dfc399044a179413c81c9060546f61cf867b237717b436951b98a420e7c33e86d2a36f18bc09182c2a36b187c31d51a58a8a46942e451b38af201541f151b18136155c2aa855104c2062401551af8ade43fa8d6c6730da546ae4078748a35300b407b80aaa34f1bec3cc51a5901a20d44004221842600dc11051a38b4217128d0c5a30b89467e1e785c923331e74407c825101d1d6e8cc875aa33b195c0b18318a337084c11047ad8f5a466641a8798a32f06d40a251958cae058c267519383ea073c296873b108e1fca390c13b0e96205439051918f5a20d4385518f82ae191c8c6c1730cc2462e39787fd1061462620b8084829b0e640aa86490606051e3308777108e209a043c14d0026051a042c087001e02128c3c51f0a6d172e2c1830b00c608da2e3c5cb0a76171a8c2d17f0285460e2d085c8a3030f0420883d8a2ff045408981ec88d717f42355155843e0b8c8aa517d8a4a11aa3d5c7f10f5545ee35a860b108a45e642388168f4b20d43d646fb8df61e928bbc117029145d613490648f9b20d43ad47a78dfa1eba380c7010f991dc638087708dfb1bf43d3517387820f628b8c42522df1c143b047b3822e052a382c7050f6545b63b7875d904a1d728b5c10122d31fe438dc81f0e35459e0ae8161005545960af815b0055458e06880fea2c3019c11b515f8a4210ac23543ad872a0eb28aec09904fe098231fc2df022e0b0a31cc63f0a9618e28add15b22ba0cfc1938ad0a2bb456c632832515f1456e19c8321066e2b6a8aac1170c4a0b0a35ec6bd0d760f0c1e2846ea2a7454c8aa9049059a434a8acc6bf0d6e09741bb5153a2a60b2c16b9028a2af1afc35b818506e945568749153a0760b448675151808e052a8a7c2010755) (ReplayFast.packedGroup 6 0x4cde1d681a3266b1cdc3c952b7a5364b64354933518aa2d749998a2d03e2028c51684410a5e11ac3fc8c2d0e36034c07e46a9a5b2315494d8c19145a2d740f885dd0a16313495b837d180e1aa412b826a8fdb4cbc42646a9a5b2315494d8c1916ba28b40f8850b189a4adc1be86e9176e0344298884d0a0e1fcc3fc8c4723c21f9438d817b0fda08fc41b82730d5217ac41d84eea66b180414d52d9a53630645ae8a2d03e24b6c3c987fb261a313494ec78d102a1b741c592d8a5370a541458c51176e4a6c62a929d2667142c626529da64628b294dca2d05162edc068829518a22d740f886d925364c2c612930d189a47cc26a8acb0a0630e4620806f188e4a9494e80fea6634be41e8436782f20d9a0c1c181030600aa1b3c38506cd4cbe1a08aca8f731f9c3dc532d80e64a3a995d27702e94ca63898812a64f0984135532598a228b45db93238dca4c86985852ea63f193c36944598bd6116298ec67706ea18a631486d2a63717ac13b5319807202ba98bc05d00fd4c562da8260a62705e41be81a2a5b70e2c96d5299a53203f2988c0d101f94c3e3648288a61b1b6c298530b8ff220748e543678cd20d9a984c6dd075a4c1e34588150f194c1603880fea6071c4c3a2530184024ada97fd2a90c114bf60ff807125f714c493b8172a5f31d3c3d152f7a2d214c297ad2a702e54bce8b2831aa5e3036c22d52ef8cfa140205dc12d02dd02ce05d80b300554bb63fa88150d114bae1d692bb01f94ba6395816e8e7b1cd439e52e78e72210a972c17f09dd4b8e2c192e180b647528e7d1cf03454b7e2c191d4a5bb055c0b952db8dba0eb296cc503188e4b5e33386888e531ca40b652d58bc61162969c1dd02114b4633384eea59f1e2442052cd8ad24b2e93f91ab0b914b26215846aa58f01ac1ed8418a58b0f9c23452c3825a0682960c3e708da1b24268460d82da1cc43f746078c1a1a8c30352bf83e64af637383aca36b46d436952bb8e3a1e4a95cc6e907594ade37483ad238a14c295ac71b01fd4ace954860aa56315bc2cc52af903a182a956c79510451ca639a8728a5570d041d352a9a53e14c2953c72f0f254a960bd86672547124427652a18bc6182a94fc7fb10414a7638f87eea53701cc1458295176e314406886d90902472c8ff80fea5331edc38a52978526021294ac5eb04f14a4e2c1922ea52316042cc528f81fe47fc305528d8e021e7a945c66709d94a2640a880aa50f20543fa52738a5e49968b480fea4c7081c8c3525d889a10ac2895251900a1fca921c7070fe548ee02b805903d91d0e3818742a43715b42ca516b890645ac297520b839e20228ffc71f104547d62f8846ca3cb0a4c51651db8ada493a8e6c3e709a1471e33387f0a387034c07f51bb8db64a0a8cfc1230c5e0b128c9c00f0036052a8b8c5172325458e1dc919ea29f191c93148518662476a427c519248514b6370852c909b0e548e3414d86660532425c39f24e521262909264908f146492e483d8cde46ea41dc08f22e120de1cd921a906b494491d482d872a47fa412c3b92415207e1dc91e48ffb16948fa47f18a324732153c6e92385086610c82a6875f0e541d74277873609da128c21704a1095610b825484a7085c1294429877a10a23f6c1fd22c50f761dd83dc87c70eec1f1430387320c0a13cc39b04f109ce1cd8272884b0ef421242ff87320bfa17ec39905f909ee1cd827a84eb0e6c13a424f842e093a157c219055d0ab610c82ac855308641544797872a453a1d5c39507550ea61ca83a8874f0e541d343cf87720f3a1e5c3b907950f4e1dc83d287bf0eec1ef43e187760f821f2c3bb07c912561df849489330efc24c4497877e125a275c51909d513be28c84ee88b3147422c44e98a3213a239fc7970e7d1e563cb87948f071e5c3c1476b8f2e1daa3acc7970eb11cc63cb87308e3f1e5c38f41cf8ffa073a3ebc7fd0fad1cde3fe87368f131ff43f6471d8ffa1c72397c7fd0e5d00363c4800c8e9f1e243a747138f121c4a384c7890e111dd63c487748e071fc438147c38fe21f0a388c7f10e21207640f881c8f77207c3dd4767903e1d9a3aac81f0ea91f5641687d48fbf20b43ef4815907a20ea3f3c83d0fcd1f4e41e87d28eff20f43bf4805908e2012383c8470e0d1f9642387e48fb7211c3ed47b7908e1eda3bec8470ef91dde42387768f0f20543c347c1904a1f023d8c8250f611c3e412870e8f7f20dc3df4801906a200237cc8350df11f1e41a87c68d6b213435a484590a21ad2405c8490d69202642786b4900f212c35a4805908a1ad22bdc80b0af5151640285449007200c2a24801900215123a2c8090a891d0e4038544839f1d0c0e747418e82073a39fc745039d1cee39f81ce8e0f1cec0e7400d8e0e0032381c70300191bfe37f800c8df31be400652858cd21a221b2c39706c90d9e1cb836689e3146427844ed8a3213b225bc51b096d12e628d84b888bb147422e445b8a3a116a211c3bd0845109e1de842688430ef421052838a2e14b2294c5170a5114ae28b852aa4d70804935525b873e496a1ecc3c107b114de28f8536876b0e741da522f843648ba920c21d248148961cf9224a4730f1c91c452f83fe14ba940c6e9238148362d2920ca3cf18bc8f3527f8ad208828d9c3bb236546062b8918085130e8c144446f8a4a11ba21bc3c5086d)) (q (ReplayFast.packedGroup 6 0x4ec4ad8e0d1bde382c9c28749101e04e46fb838b0b9137be6e2803b27164d84164877b0e9a1c8c09d8139073e1a6c6fb8c9786fa0e2c64b477b9b8a00ec9b082c90ef6466a6a7c4110b3504e66e2877b0271256e6e2877b8ad2382c2b584451bf10bde22381b68273371417b803b26c20b248cd874d1c1a4e3c09c8def072737149b082c90076466c3a4880f0d36382c9c285c882731c8c9c58dc50076084c9b082c91a9e0e7c1c983a107460e7409c813b03de32145e28c6112b605e40aa8cc7269a1dec0e780d901aa1c0a9c7c681271e37be70382f71c1a4e646fc856f1b8a4d84164803b23361d34388839f0746104431a91730ab2004402482611afa4e4c9c38deea73315bc2558e03272f188c31a53939afa4e4c17b538f9b8a4d8416482f70076466c3a6872327164e3c09d5393833637da9c7c39f073a32141c28df6a717043c0868e030d0a37c28c0c3a1073a0d4a342c39f07421a0e091862f058d0bde6d0936105ee37c41718e0c8887012c8c042f79bee37149b082c91a9e0e7c1c983a107460e742218e0b0ad24e4c6be803724fe1d1c3a487cd101e4e142e493810b8a1a0c3428def0c02383414d82e501e237d49c78c57177e0bdc9c553858b464e146f753939bee4d841cf83a1073a098c6f7835918ae38341728df5065e2b7a221c2651bee37149b082c91bde0d649c984491bf215ac01f919b0e8e1f349068442a72b0004001825522da0ab2221c4431bf94e4e6f78dc526c20b241d1839d1afa00dc0458615053603c49c992150a76466c9c8d3910e994e4e0458dc5006e1d849c8c71101554e3e6e29361059215a493f93850e9a1d24388880f01620e142e4538da4fe1d2440785690b894e2e2f282750ed621129c4c625058130261be8c08a70f022c0575385873e0e8c2cf85a104c2027c6fe53838d0218f29c0c3590b4648529bfc70f0e914df60da9150a6f71a6c31c4b5f8c461a6c31e4b4b969a2d2c1bf8b5ea6f3014c1f153778aea0f629bac4bb08164dce2c083f8a6e304640a453658aea4d8e20983d8a6c30e7c1d0936326c237c29b1cdc507420e749b293631bee0e841ce8bf1073e2fbc1bf837d17fa14445a4536f882a4db29b1c3a1073a0d2c9b153698e9e466a9b1d363073a4da46fa536d8ae20f629b5c62324714da6194832f15754d9e1d0839d06954d8e9b18df107420e746e29365859a0d2c6fa5363873e0e849b0c2c10c4a38329afc05b04614d761cb8669100931460ea81dd18a14bae37381fd25d5127e24f84d28c5318b4314535b8cd21a2a9acc1db0a01116606d845898831b6c62040dd81ba037c01552bba5760eba9abc1790cd20d929aac65506394d4e10591868c9b07fc23f853082b319340ac8302a6a3055c32384b8a69f0adc1ba534d866605543248302a69706ec25c534982c6134a9a3c1fb02e50486323865c823b048408e81eca5f71b840fd92faa68b199c90747d983f20e2436e833707551f4625787d10fb21f9439884ed038205b29a1c39f030a07b29a0c18506ed346623c8cba94cb29946a38a8308f23462532ca65090611ec68a4a6594fe11dc532533f8bfa03b42364cfb890633ea99ec04b02911dfe3bf878ca573080495c5339830a4892990c321147116763c583ae8b37166c2a3859ca5ef1b642419320a39f07c438e8737239d4bd62419322a2d345a407e529d83fe4bdc07f52438a2e055c92185308c6f15cc31b51f180e205ca62ac12b03de0682628c0c9036d313608b82be988f058c2684c41a5da4a0a5e7c0d301a22f3a616c2c50631309697381a298331cac39d4c07a5ce1a225fdc17b09d92d7605587130f452b2e05e91f0945b0174910491180860522487d2f5075d1aa65ae850d0a22313462a86a90db62b2c0fd92830ffe1e545fd93388d53311c5ae851118aa143462686a91222243c516848308fe11e46288c25185a14942f88c4118320dfc6038185253a163c2c8931d0ac64cbe33d932b84be0dda98ec39f26394a76354850d189a120c30c8c50a3cb010c91d802a98832d74354850d189a28b42418c40988f2d742868c4d188e491460c4c4796ba14346268c471881470691d807c988f1aa424191e4976f4a1c9414b5d96ba2eda61cc72b0f1e0eba5aecc3918321b9c94e850b189a2d7461c8c1903e64a0c3ff879517f74cbc8e04bb798a20a5c94e8a2d18723064354850b189a120c23f8c51184a1bac62383a30742163c5db8bfb069a08cc19482251be94a7662a932b189a2d7461c8c1903e64a7496d532b96ba30e460c81f325b64ba63c987fb24d5411e1f584689e833d0484c823d208d46d60fa812d2656494a61cc29316ba30e45164c478d522444487847f08f2309461685250be2174c2c785910cda46d434e4c399872310614a8c50987307c4354848309023134612920323e6142c281831f09aa31546238c391596310409692a502ae4ba43f447ed808645fc0a446a98d520a4c60c87ed0a1a1aa41498c3918322d745658355010e0d040968fd0a67715242ac863aa6730a4c60c53338ade18ea96cc12d033d1aa6354851125b11fb662686e90fd94c963f387f4a5b3315435492d9264a306436e87eca64b0a5414586a9264a4b662868c4ca56f07dc94dc06f01fd1aa65168b5d03e24a6c60c92d918aa1aa405192b718a20a3c5db93110e361fe499986e90a61) (ReplayFast.packedGroup 6 0x1e12381c2c9069f15ac01f895a812b0e7c04a834f1b520b4460183590e050d3e1cf839d05ba300c607837d01922d4a04ac3a1073a0254740834f1c591dbe340869b1c920be62d185c8812b0b4417c870309562cf42b5803f159e02548cd8749101e1dba59ed3ab1c52387c3b9c57316bd025676d8ec51c4e188c3b980948edf16843b74acf8f0a37dc04a933b1d591e162208e1a8ee7152431d476f8b921a0413186391c511c0e2b5803f1b4a4eac04a8dbd0b3e15242ac919b0e92203c2e493831b7d0be61688139073e0e841d182f887231e5441942f986b22ec41128bee833305a46ea8d7b0ede4d846e681991b3a0b946f44199859237446e4812505de06640ca8de305f21a049d987731bce159c01e810d077204e410a8359072218d42a384411bb2023c906883b0ec2113c3d08703079e013c02a83fd07ee375a3bac2ad0eea1d121c8c03d021a0e423b9c03d021a4eac2b98dc70c6a0d641c8c61b0c460ab46ef87730956371217cc10d05f2379c9d585730d36371c31a83590c360e44156876d0f090be608682f90b3e168c6b042f98ace00f46d0916309560ff417c8dde833300f46e88c570956377c6f186230332371c9d580951bce167c2a485670c6a1a048b183fd05f3137425d8ddb07fe375a0ccc139073e0e841d1835903322cf41128b6083330d6409c839f07420e8c1ce812d03322b3c5dc8bbf17860be4632c6e318b719744198795075d2b3e1cf83a1159e3166112813898af04341648c570a8614f46b98da11ba1315e6e882c9021a31646e38359007a0ab43ba8c5698b34eac04a8de70b3e159c6d04c578f4620946b9476f9af631d43b78dc902720bd418f839f07420e746e88c5705ce3164632837d036a2d9a62bc2cb02720bd41cf83a117de0d641318dc68edf372470682691b9204e417a831f073e0e841ce8dab0ede0d148ad8c5718b6319c6e88385036a2d8a62dcde71b921a046e882e906b23a1c6e38ddf1d961874088880d0eda0aaa3b7cdab04d2372409c82f51bd2379c7438ddf0c3a0444155876f036a203c9c28dd118b60d649d9cdc7012a4e762a485590c69316e1cf83a1073a315c62d838b16c14e161cf83a10d0237447658dc706b22b3a765c567012a167c2e44e91873e0e841ce8bef17e20df45a44e878c4604642538e5f8a0e37f62b786349b57372409c82f5063e0e7c1d08d9d0956377c6f486231ba20b9c5f7863b06b215246b0c0951b8d31d66e4813905ea0e841ce8d6118c20d1463a4d97863e0ba26b0c13905ea0e8456a41698d0a05a46b08dd51af6377c6cb82c91bd20b8c6ce8e55095609a46ce8dd104c6371c6f385a31b4300f41cf839d07a61e8c3ce8725101e04ec2e4838b190b0e146424d97873e0e8416086251bd135ce1348de69ac305a46ea8de90ace159431293851bcd05a614e813902d215ac6fe416982724ed40b48d611b42365c6b993b29b43368434281391b5612ac7658d730476397a6d5d1811b553a161fe80849b5700fc09c83a3073a08ec134829b1cca098c3008e150b460f4c8cc85c49b433a048c08daa9ac336846b04e5582164e726b0cd611b06365c6b9c39f074235ca6b0c139047a04146b04d738c4a0b841604d6187420e746ae8d7305c20d320b4d3b5053a04e46c38daf1caa05a411e8d609d0308ec09c4dfd9bfa3a4417093b89ac304146b04e55859237f20b4c2691d1a399c01d86851d0a0a741cf83a123361d1c3a687490f9a1c8c4078dfd1d22189417082c71caa004c00d816908823a047438e1984c63862743c5a30b920e149064169821e04d40b48e871ac2105c03f53b9847639529dbc22b049a20029dac3a1073e313416f813927624ece11d8d82a763045c8cb53af8a96154c2cc4095873e0e8c04a5197808e465a9d6c041020a01fa9d5c39f074616b404a53a987460e7414d51aba35617129d3c3a3073a175c14d53a58e7e1f8c9a853a381820a6a9cac359272936266bf8df71b111e9e3d38424a7430e8c1ce91df05354e7e3119222a73b043c1cf83a10d0a0b1c3128eca8eb71d6c1e7473b8ef21cea9cdc35305cd4e6608b82c6a727055c090938fa31605ba9c5c32918e94e262b993858d3618d29b2c4f309414d869b38dcc9c1b0b2c6e84e0b801e006c0a44e03873e0e841d18e030461381e3a687a1079d380e00d82c70aa608ca6ffc2c1057e154c00d82389bfb0e7c1d08e91271238d204ac09504c137ee04580aa9bf31bec3cc881e9bef0e7c1d18df58b6e027c1304df18fc2202209cc40902713716391813a9b430e841ce88349afb16942124d598a3a036c0e74a2d93ae0cb44ed440987420e8c90e43d988120f624adc3d326d21e8a09ccdff1b8a4d8416481391bf2111421c84471c1637f46be8569270a00dc93f808d0ef71d1c3a687490f4a1c444078425015611ec2e241399bfe04e46d08dc526c20b242b5803f23361d343d083cf07fa0ffc2028dfb145a35621c9c74d0e2202ba09cce0d1c064e2c6e2803b02724d84164877b0e8e1d343b68723026a15bc4ad82e11bee37c41be838b055a14f430d83930c6937be02e83f892b737d44ad812526c2381c6f75363811e16942134e079c0e37149b182411ab14d3604680ae9c0746044ad812526c237d40b48d591c0e4d946f7cdf90956380c34282e692b74e2c3bd93610592371401d874d0e46))) (q (q (ReplayFast.packedGroup 6 0x256a0bac66310621cbc0b8c175037605c29f7c1c103414fb624784aea7d730ac515847918954fa6518832714390c9619293e913aa0c9c4eb53e986660cfc50c432594721aa419289ea97f34fa43548bf906662b229f4d3e9067e0c9c56c53e998fe0c9459953e7868e2bda9f2c063046d4f8e785905d080a41429f0c06723a94f7e1c883aa997332e423c8cd8a7bb0eac1c88660a7b719249df53d98dae19729ebc0110032020a9eac64902aa482a9e9c05b00b20c729e8c6e103f614c29e7c66710094f36787840120ad4f2e0178f00a793045c16153c7a4d647143cb40b18cd64942056c6490cc10006058800101594f16207805d07ed4f0e92a85309b8b3714330481b9056206a9e0c203036d2cfe2a58547060a2cfc00d82c68eeb0efc3ba475f8c3a1d7a3a2c2d30e89490e0fd9242a2c7159c8b14721806e1c829dfc6d717dd2ec60168bb0a5fb11fc97e531b8afa4c6a772c1ff1dc92f1e1cf8bc6a77b159c8c1531183fa4c42296c5170a5947261cd91c8829b1b840a653b78ad64eda3b9c03f0ee5127e327849ea6af0e149ab52db83e64b6a9ddc1f526191ff610b87fc8f2f1ba43cb53b7807e0f3a9dad3b5276e25441be88e0a76f0dfc1c588c2a76b24d44bc838511894ece04585a304a54eae21780e708d1488602e840d2441311e32b8c46a73715bc20b9258a70b15f42bf86d2a7071894170863a9773160c5dc53618c920c029a4c25718054cde36486c30c6217b2992d325080a100c88d53259ea20ffc7a6531b8b4e15b42b1531380c207b297fccb708ea32aa974c0db0bd61172969c20301be07b2957c6290589229e29280e303d9229645288a70ac548b60f981fd03f227428f3c5170a3634ea8b5d16b235a303c0958aeea35b04cc0968abaa2d72a445a6813116f945a62fa85629dcb034424191690a5d2136374884c88b7034c23d85e308b53b6e31286349597080c5654ecb840a474a762c17b1d013ab642393250a553a360fa81a09d0f07fc23c930c9d0307d40d14e7983e64c4a73ac32d06562cba736c6e1024138ae7588d951c55399e17082c29c6b010471a4e539a1234a423c8a6e9c9309f41bb47ab8f561d3271fc021086d38d602d8e2e9c670c14161801b167d38c608b937c9c5f041403e4e2d9c5a0b3416b8e329c5b394c1688e2e9c5348c47454e27809245ca70fc1ff22d51dd6088861d0ee9050e0ca81429c37028c1354e1988a236ba70bc043246605226c4c1951b11093e31282e3049d383610086e925d20eba249c6f909262002703c47901a64a726f4c5230a4a38249378e989bcf045c1624ddf8bc611dc6ecc6e525fd374694f86089b93189408b82e30589371e32d8dc59056201a6dece07233536be02a857907c1136628f8523082613626d6c6ff1b571ec45af4da983f636963708bee9b430d1c8c74d9d8dc245c26cac5210a4a363604f85b7086d362634085129b0f148c2908c569b0b189431e4d8381b64c6a6c0c1f5256535fe37385e303fa11ec6b0cd61075d35e637284830a5e35ce94f860a8e1f1c3c37f4d61a55e1e426acd2311b2531d6311922c98b304642514c57878e479a1fac05d07e91a3636d868c980719f40c8837697eb0e2c1c28ade97df145c29692550cb92f1e37591ac978707449694bbf8b062cfa3bdc08d0b421dea1fbc58107ed1c8616e819b0e42466a5dcc27d23a92ec607b80b096c302340554187830e14025afc08d0b42109259fc305046d2cf6339869c959f1b0435c895b8c661a72412c09d013e0dda3c2c65726911dce01b80311dc91dbe12e818d06e11d7e08882d1055a06648cd474580760d6408682550ebe1f343b88747055a14f48cd472385ca4d9a31bc623077313cc91c42f5807e15ac1e942298ad600fc8cd41998eda1d1a09dc1f3266d02560cc8169012a38c47338dad1b0a00fc2b582d523361d343d0813b1cea209411482631c2d08a66d68e79095639b4311813b1cea00fc2b58e3105aa466c3a4880f0b4608a42e4422b9ab2202209dc03f0ad638c46d682d523361d1c1dc93ab1c2e04ec11584ab1cda1dcc73c424f8d3618da115c139042a0e7c1d083a317ea300c5d982a5276d04ee1d0839d273502560cc816903ae077c04a8d871b0235e40db803f0ad60b44086919b0e8e1d343a4874f0eda1c8c407822b05de04ec156861b049e4e246ca424f8eda0434156861b0f9a093c6c4918304531a046fe413b821a0ee41d083a3073a0d646bf8d8905ea04ec2558d8d0c464e246ca918306fe2cfc1148b6285eb0d646c48d7f021a0ee41d083a3073a0e141be91831b2a1a6c6338bc704530a9409c8215073e0e8c114422b82723a4417a93671b0508a611582290e8a1be42cf808904c102560cc8169012a36bc01d8e3505a209a4746856923361d1c3e6876d1c32093e086813906b2168c4ad8218812b00fc2b5809505920bbc8cd874d0e921e84407824f1b521e141e984ab1c7e188c2b7876f0c691e1601f856b0592466c3a687a10f0a0f4a127c03f0ad60b248cd87470eda1f343818acf049e098c6d2424f86b22cf4128824f0a86002c1564b3d86b209a46de85a318b209540058218959f00fc2b582c923361d1c3b687cd027204343c2835904320ab42a1895b844a09423c2c03f0ad60b248cd8749101e098c255856b1c3e188c2b786350d021a6c71385c90b42) (ReplayFast.packedGroup 6 0x51fc8ca45ff8afa17fa3aac7550e59544e1f38c46874f05cc95383a6aa23016ca7c550f97822f141be8b42aa1b06341bb54f3a9e63ed24adc29712b5542e1a18b2e9ba31b946e8940a92b717744ad944eaa13161c11952ada55a52aa84bd0971e7e08f48225507a10e3cb411e902aaa0b0ac492d508f86a63c663c284da9e1b3c6481c95051e193c66847950504763c62847cf39047a423aa82c241047e405aa81cf61216608f483254dfa3f648449d952ada55a537a6bec08f1af94246120823d2121540611f90188e8701543a15331845215ac01f9330a9f753ec1a952f984524be49db54ff85e2538c17454fd85e253ee18282eea9f3161c8ea54f78b0e0a148ea45d98bb2256a264c4c90a0143ee87784ab21f553d628381929ebf3bdc7a784ab1ebd53ce2559062a9e3134c26d54ef808e528aa76c56d0b2d53ae79b9037047a4232a73c37d29cd4ace37292b2a1173d6482e823d21553c5684594eb1e2a3c1aa75c23f0482404a845d08b206608f479a4f1584763c52569c32d15a5501610f9404a98318bca604ef180763bc2a74c56723d952361be894695372a6ca4654e782f204eaa72c33318bd52b6199946896cf52b45b354978cd613baa46d49729190e463718391075d52b61a294ac9ceb07e44554baf9cea2ebc1a28ad6a9571b9c1d75473a9560d14a39529f8dce1822303d29f0c0d538e08b8144a9c307bc96c54df8dce1812a6ec42b08d1536e3738605257b4ab495e4c9d83a6078c08444b78c8e12da5d4c3c30782106254dd49703f207cc54d4b7197520dfc1c58b70975332741be8ba8a9b3030422654d78cce2fea5b3cb6706562a7a651c2c705dd2ebe73a8c7c96eb2ebc1bf838b16e92ebe5d7837d1945501e2c29406a7871b849e18e6ca9ab27cc5284c878da21b3c2d88261190e02640f654d3a6c207041b254d1944211c450f4ca588f232921c8c3910cbd533e8cf8784a607190c3229302a99b1b5c94149f393e627d41c28a3aa9970f9c2694b8587020e0c5c249f386fe0e2c4f954c985ba3ff2a63c1f903de27d2a62c14505cd530e2ec8562a80b501401554c18246129aa5fcf3b080243baa5ed4bd297e293c19f89daa97f0cdc19c89eaa97b1aa450e834513a94fa6892913508023d6a990d32127d2293a990d32106720cb450c5321a6421aa2a40c2b129020dd29fdd3fb230d0f9602a83e4a977010403f4a2da97628b41a28333146152ee52789eb065628e2a5cc6c30d761a72a5bc47114cd4bfe97f8a4aa96b0fac03454b38b46458aa58cf3721ee100c87854af827e06daa19c6c30d9250caa56ca91065a2a32a55d473065a225aa54c3811901529e158876ea80b1b44367811b2809321e04d949496ff2dfc643838519b9529686e82d120bd528e08c8144a9430dfc5b6549f87ce136aa4ec6250585526e0718468a9331b843718cd8a7bb1b8c9ee40df81be01a2852c6c306ea52527b8c02d005e3dc2028c05300a24292a4bc20103ea07ec54854958b620982899d3251eb2448c2009132a92715bca2654918b0a0fcaa47c0df02be01a2644cce117020e146444663a88a198a5bbc37b070e0e245bb548d95ea07bc5bf548b80320982634c33918d152262b6944c8127024c04881eca90f4a7ca055485953604cc563548385624894a40c1db063151fe0b19443063951f60108144a8eb0ccca3a547b868a4fbaa36d46d0e4d02c628b80b124a551e60bd9170a8ef4774740481b9036197aa3ac6d703de04b4a3440bb83de02ea944c6672511497e096925ea8e7227c199891ca8e307fc23c8530a8df07cc1c5882d07224f62a36c17b0e0d51ae2a985590bfd4fbe09681f9071620b43c787930e561cdc9f7546982aa19249c75467866e1aa2a32c319062e057c8ea54578db604aca2b546382aa49e2a1ac6d703ea50d2902c1790702481293bd27725054efe0fd93bea8c304b49c7545f830a51761588374a8b7086c10f8316a8b3495432f5435871a50d2a2bc1ef25061fdc3fa872b0e6a4fbe9f7816ea86b50d4941545590721a22a29c51b254a199ca28c7e71015513e2be8594a89b15f42c951698bf245a215cc2b906e9512e096852b24ee05b2a24c131271d511e0238144a88b0f1c1e184caa887087c1e3862f0ac551061e4844ca87f0ad418c527983f604b493c9252a87b04c40ba543b82621b7c0ba4663a2ce134232fc6630d42197a942c37f250950e607781eca86f089488a54358fee1fd441588150cba1a9c90b541589a2505426554338a02076c2695431826204b459c542f8cce05ec973c68925ce06825dbcbb726b550b61c493c6a85704b40ba54298922450a387c70f015d4e3e9c7865ca84f1fdc3ea84aea84b008400d80eea8470ac48ce542182c60c72a0fd421283e2d6aa10c12b025a30daa0fc131173947768ee9282a83b0174234541b85620bbaa0cc4910971505e1c593c6a80305541999401015950560ae84a6a8270ac4912541183b60c72a07c15526c150363728530a8171b9429453f7a7ee1c9aa04c64906661982a03c3e70bfd306660c816ea80b047c0f654038c9205548c65401a31605ca1f2c57907c94ffe0c88189094d4ff60b1831a82b3006c03f4147828e05629fdc1d309a14fe60e99186a7ef1ddc18153f583e64fce1c5882ca7e31f9c3c641a78922452a0d2c1a50372069a4adc6c30d76)) (q (ReplayFast.packedGroup 6 0x117e18f83452ad632a21f7c45f08da0fbc2644585888209aa264d2b1009110a603f80490d62146435285170c4610a49d7445f809217c4a49442989aa0f9c5948d43267e47d43c28be11a8231e4199865d104e47843bb91be80ff012428e85190a36132439486c90bfa01fc30d86250c464eb4267845f03b63a9c7608e45022212643e587b10852108c7128089214901fe36494450bea0124a0a83e707e201fc2ba9173002a161203fc04900fe25fe2b791688e531324024851522fa11b430f83e707de0fc4394807f0ade25f61e2957680ff146428b801512fa26b4abd935300fd1ca61e2857522e60054abb44c98992457a30fd54f0c46187c0f284ce8993229c02487290c461b24a2285f50bf213242b148a78ade0122394c6c926b24eb2264c6c30e52076c21584c908d11ca600a85f10da21b0c3648517099e47348b9850312fe26e424088810e5213dc45347298a2e140c28488d5043e08740e8850706f222ac4e087291289552e35d86b92a9555fe2a9855707de55f20c5c18b005555f68b4846708da10d40f1955d0ac555ee74484051ad94d66361845f26b2133aabcc1dd08c214029d6c4cd0996078c364846c99d34eb46745577885a158aabac46708d21b24ab9c1e309a51ca60968728a5df1dec93f4e6983224bba394c1c7037e072c1c281a11cd21ca2ab8c5190a2e348aab6c51b0a2e347a734c4051cd155ae10691d29d9b3b348be555588ce45f425d83ef03ba19e42805433a866119aa26c4d50a325134a3ec50319d1513628c85031a4e3b5c58b53ad94d6120469246798cea19e42b1536d8be245f2946c6b1037e1a949464cc18d6214640df86a51a4e2c5c660928d868a316a76bc0751dad460e071846c9dbb012c8b94ed7868e1ac40df81cb0d4a4632766c5f128993abe00a802702893a76008947c9d2715fc32785629c1f0a3424f4deb8a32146c68e4dc180720f743d683ce9b3355441e744298a3a146404785a5085135d628e85190a36145c69a83e71a2133ce37693528f5f1efc3d74cf1803605123e0c5190a2e14242868cf48f3720348c14539802201f2210c4d523e50f7628e85190a710f4e02d8bb880bb01749d640978122025c8be404f8a3a14642d084208093013c749857107a635d4024851d0a2e0f743d487c1090a18049278e0f047a37aa1eec3d31aea013c74980490a3a146caaa804f1d2615c4024851b24b21664707858123663a721e9c04f26de3a4a1e6c045082a0202027ced700920f3402780490a3a146c3cc86fb0816105cab643cda76e37aa027c04f1b8200f4024851d0a2e3b5c1e68565079e1e6c3df922109090f360278dc100920f34766851d0a32146c28b83d30f321e6c37d87bf090a18041ee8e9d097633cc2818cf087bb147428d83dd0aee165a29cc08d08450f4e0278dc100920f34766803d0a3a146428d851723fa0f3c76e853b0a7210fc2258eaf1b3210843d786fd0f7e0f742438e9d01ee160425d8def1ae90f3601e84ab079a4a340874049809e37041fe80491d2600f420283ff1aea3b5c74e85811bde12ec76684ab021e1c043cf83d30ad637aa024c3fd009e370428e936d1aea00bc2b891730092366407b844508723b74aa48eaea6db0ff49b6410f8a32146c0878496aaab101caaa404f809e55aaab6cd752aab3a746fcc05307bd013e28e851b1bd615ac0278d752ada555474e80531bf20f7aaaaced71bd6013c6ba956d08165554910c6010b35013e91080431bd6147428b93b70f321e6c37d87bf090e03c403e851d0a36013c02e83df1d39555628e85172aa955be30e8498a4430ffc76b92211d3955b6202956b9d26110c76b55698c3a0aaaab3c5a1084d5596241847b1851558e11280ad04861d663ac88329b4307dc0378da0aac32af40378a1eaabf01d403989d4aabb194c268555b8aa215242cc55598c520b02aabc62b0c4e1b4aaaad3b72aa21212aa9c583046d55463e0879caa9f188430f86d2aa9b199c34352ed827e050407252958db619a497685289cc7036c94a4e619cc639840f654c38d5e1982953c341254d173e2e794c2aa8f07f4aa3554b87ce47340f1846caa932d848c88b5eaa8f4aec07f52a780de4d1c953928098cb191c6325545905619728f8c1f723e1550e1f3933e8ec71b7c06891cb0ec64722a9fc6df090654fc3fb87f91056207432d95418d5e182aa9fc1ff090614c2a9ec38b027554ee2f280d1265954e602494918ae245ca2d5c5ab086d16261f994910b121b4aa9bd3850b2552fea5f90f2aa6b120423d8c1caa67206ca97530fa61e0c72a98c1fd075954be36f860aaa5b154c2c9552b8b02164a975c47b25d554a61fc806122f9549e1a18390aa4b180c343552383aa077405e93c1295e050406e550d8b1e1644336413d85920d4209bc13d000604daa77c581081e165a9a7c56d0aa216526c0c6e51b0116161e18584975b027c6fa934f00552dfe1bf8bac96e32dc45bf54e984ba5432a63c1b529dd52662dd94e8a91307dca63543f8dbe5262a07c651287d4ff6199940ea5e317ac97853e18cae4ff224fc58d27c1124e0ae849e877f0efc249532d89024cb2319c6c30d7615f4a44869d0c661662a44c60f291154861a083431639547e84f823b20a116162c28562aa3b46641e5551b843a09aaa8cc2452a2f1d4c3c75515934e26c4248899ca8ff) (ReplayFast.packedGroup 6 0xb343918e609bdf36e47118d911bc639c49c082d10f9a1d1c93f4db99b7200fc6f14db99ce20e8c1cf8df51d4a3b542b38db904c636446f18dd5811a1684168927f25961d1c3a687a50e22109c05784e3070a4dac3af8ebe9b7339c41d1839f1bea3a941e48db705a636e405180949b73159c6c8808d033602bc388874d2336378a6ccc523263d06f631482c682030a0c8ea40fb81f606f40804d6d8dbe1e3c3c8882b103a3596aa086609ac70e640aa873e962f076c1ba44b3a50612cc3e9c7d30fe92c5636e817b02752b5606992ea8ecb194418d831d056a0d5217ecb1d1b320bf458f850b05160a4c4f08d6516310bf614989e10dae0bf45608b151632480c14a828b063e0d2458d8aab15aa034432491c92a8a1d9258acd990dae0a4c4f084831ad90ae633b82b885fb358c54b833d1b72358c54b838d0d020b2431c8e7b1cee0cf436b829313c207c414a828b16362aaca9d85e515fa47cc26a85030cbe2c5458b88270c8e4f3a13dc22505fa0bfc0e486af04f536e658e94351631366614a8b1a9adb14bc985828b1555181e24186070a5d358e2868d631ada2c6228ac3830a2935b614a8b1b0516359697a8aaa9ac70a4c4f04d4186864a0269cc34927c11b3e36186cf0d764e148e84d3789ea1282612c5691849348e87d8fd686770cec1a386a89a2b53043c24d1385be0d52686c49126a130e60b881f9187133de088956899eb04440cc956899d31b24a88831a99cb53049b582e89983435c16a8fec995318d42a985949933058c41a40a9806e466c9bf80a898f300e46cc848c98ef0d0c9f34c5b96660d0466f4c25806e4bba603c5510a9216525f0d10b221e11448864ba58aaa15342ca4b5d8aae153c2ca4aff8aa215242c94a79988e127c9f04a6b8ae2160420385989373060c0db49999baa04e48c093b8914f00d40cd80ae8e870e7c1d082df057d1ac60fc81fd13cd1aae2e7869c842f085c04586f88d4308543a14539803214e2310cb5d103d187e20892588a2b0c9c14f86490cd2145441393d88a2b1ddc3be94d2899307d4620449d8a5e4714a5544358d421a7c24884b909da071e3f387dc82df51b40b740498a3a10d40248519093a071c28d8d0d09aa33946898ed716150fce2c083f2893b10d428e80490a32071c8f98cb516164a3468944358a06071a0e5c435230d071e28b851d0092071c0e58b948317063c0c541cb8a2e147435881bf03961a946838d15161a04b41a3938e838f012428e85190a2e1424688407f984a1a22024c8a700fe071c02484358d2e18d21ecc4e109b60f9c22f41c780fe0f6437a849d086a146c28c8d371996071c35881bf0d4a316a21ac07f07b21bc402486230a96154c35d86b908be0f9c2c943d9893a012431185610abe152c03f86bf0d761ae428c851b0a2e34d422f83e719ea10d426781db03a6078c0ae8b2922fa10bc26485190a2a145c6918ec11ada0f648f28e89095636e2264c5190a2e01ac038957b14f210f464e44358a2e127428c807f0d721aec02486230a3634d421a845e893b01fc35b86bb0092188c21584672af245f222fd57308d910d61f384e080ff012403f845f093a10d42a586210c461324aba83e72ae255e476644c988be01fc28c85170856348a263c12b186910d624e845f00fe145c26484c7086a266445391690856555221ac0490ade127426484c708be01fc28a8517133210d2263c3c7078a0f0ca194435a2d255fcabe86790ac610d48be81e9098e1b4a264c45f00fe55c224ec45f00fe55b222fc45f00fe012428c8515099203c430f84d50a06142c6748cc1073a127230fd18703a60754960861f00fe1464a3e461f8a0613241fe80f100fe012428c851519d217c4285861f1bf9132603f85190d564d4c264497f87ce4eb2355c07f289913262818a6a88bf01fc28c851b0a0634720e3c5190a36332c1a28b2080ff01fc28581c680ff071c28681c700fe13240e385030092117c31c81c700fe146428d8d390d56332c590947518ee210e1a492028d5751ec59044c98a32146c2818ba2838f01242b78049108601fc28d85171a7a146469a86ab038e06fc35286350c4610ac2848e69174a32641c284c91645210e28c85170a3601fc2838d348f972e940968b228e53064433e837488cb210c3ca83ac88bf01fc8f3807f0a32146c2818d36885316046f7407f8092146428a807f03aa07a4071842908be11948c384d519ee29ec240850b1a8a12762f8849c88cb146428b8d4288bf145c28c807f0852117c2328cf507ce038c53c86b10a3206fc0e586a50a2e2ca43e58c7906661ca23e5c7852982467418f872888cb10a422f85190a2e3b5c594445f8092119422f85750872142c9cb957488bf119403f81d5230e135421480e308be1f2c4bf83ff010a35924bfc0851ac51f2e20284031cfd117e3588519037e072c3528aff14b2117c394c06f2319119603f81d5230e07a4024851508ca1304aa786d30d2237f2263c6c1098e55e2214c42900fe141c0f4851500921276aa78dfc88531b2403f81e308ca134c24e80490c460f1c23180eb01ce4e2428385f50c6a00ac2ba83ef818e113203fc3ef00fe0f9ca6e407f80fe10a427045f58a9e158431a44c9980e4b0a214c50307df0fbc8be84690be20f9ca49804887df10a403f80490a32145c1e283ef09aa0f9c4d6897f08d9)))) (q (q (q (ReplayFast.packedGroup 6 0x48dc4ae43bf87824144164895d077e1d1c3fe919b006e3e7408292368ffb0f048288569225618545d243bf878241442aa83bf0ad244ac896861523a10efe1e083c5223e258c8288213078e449c1e1911b076e0efc936909f2a3e15e487688010c3a44b417090d4877f1e943e68963042609b43fe90bf04fa098c84f8f9d00aa15e401b808d077e109a4b1c5a10b4a44ac13290be862f0ac418b83150d822c5a3adc0390eb64eca4aecba90a9a15542cc49578ace207a480c5e50bc626442378900926f159c2e29199103d24760fc8341295523b61e083c7118f44b480184ab2295227e360869c90ef24cc3c289aa8e7b0e641cd88e6817b24dc4b5851710ee02f44bd918d11da0e6c1e083c512ee255c06d8dd10a22231c0fa8ddf12ce11344b180a3123a257439e889e92cf25bc3f9893712d6227c0ab8dd1017a25ec2838967250610d44ae496f90ee25dc6e8918d11da255c06d893712d6145c1cd896f0e0d374605e897b0a0e259c0bd8511118d25de1e183c5293525be0ab889e926f02f4285897a90ef463414d80bd12f60f041e285d3089a21dc05e897b0a1625ac4b78511118e07c48c688ed01a2028c07e871b0ff214b44bb40bd926e37442dd938112d60f041e2896f10ee02f4226496f890611e44b7937f12ad24de9c091bf12d502f649b80bd118d46fe9c786db0a2e46fc8c688ed0736479c9b58808a3cf4a344bb4dd1a70225ac36d8937118e479c6e8938112d61b6c420936b8ff614a26e8cdd112de4e044b58937118e0f041e2937f12ae11e443b8dd9817e175c2264dd1a70225ac6ec936b231a23b42f28dd0a6d70f0c1e2847726d537668c688ed0bca21dc0ff84831bb14e0649b850d118d24de8df918d11da0e6c1e083c512ee4a3436b938f277225ac49b8385279e201441c938103e221dca6c85bb0d154e068c688ed073625dc94686d7237e4e3c9dc896b279e211449b817927021cfc9dc896b123a258c49b838512ee140c4b3910f12b94f3e28c850312cd24de49b81ef113d24de8df83c7078a24dc734896702f625dc36b928d231a23b41cd938f0a3221149c0873f123a258ca29895c923b0f0c1e38785123a055444f51bf878a0f1c33491bea7734e3c4bb86d7251a4634476839b078a0f1c28b81f525061fcc3fd880926ba46fa9c7d18d11da0f0c1e285df0bd6119c4ab5381a31a23b41e183c501a2036c9b58876a6ff0f0c1e2915ea6d7526c4ab518d851a46326efc5bb0ba6377c4b7528f8dbe034c23d85e3251d4b661868236913722a4734889a8e7b1cf496c535987860f1c0aa8157268f24ac3c289a490d721ac3c2887ca63f07448e952efa7a221726b9cd730a514bae97589bf0dca271a975c6df0dc226ea973c20507694636145918ca59723043c288cea5831b7c6d047b9a5aa1ee43f8528d87860f1c3248647123a1e144b1527385620ba28f3c5092a9a259a8c6c28f2319473609992e6a31b11bc4ab896f0bc621dc23d80d323ce25ec36c918d239a4a3a8f3c877231a25bc237895708f6034c8e2850b12d547360fb889ea38b07fc939446f8bfa11ba8dfc9370cce39a44b3446f87860f14076846ea31b21dc037889ea2bf17c4233499587860f1c0aa8157124324843c28994a21f199c95286d70fca5152604c38b16952dde5a58b771811442e1bf8c40a1f743e482f82d722210b4e59c8fb505a640a234cc6d309fe36da349c6990d261b4a852d55109113b5e15883549dab0e140fa94769da33ff425591429d9b0dfc9ad4ec1813a10da2d4c4711895169e2d385a90da53afe0aa8333268d3ad61f6865728fd3a9e16b91189d4b176c2e885629943507c54e8133159132265ce8cc51a52505c6984b7f89e6144a5b9cc8916fe2dcc1c58ca096ff0df45bf4e919c46048c8ca4e898c46129a646c38d191939fe32b8350967b1bbc59e4e7b80720f3a73bc6b9063939c601e83ce95df0bf45774e558a760f3a722c479161d390e12b82889c4b46bc2ca48198d0e20643024e238cae50826f7ccc120a5378e27994c09bab1204a994db987ce460a6dbd557094d164e2a9854b0b2536463118b6b89e6129a59ccb3905aa0b748694b399fca0b447e3419782d6065c07c473b82aa1cec9fe468582f20e140d143f18be20fc423642f7a99e4672133ce7104ce26640eb81df1b7236dc17b86850336111c6c846858d0a2dac74881390746089459c4b6b9b7236dc16e8de296972d2c5bb8b8516d536e66f1839f0d0a0e846268e4304ce266476a8445088e10e47688d911d4a15a401b8dd48d0b0b241338999088e36446f1844508723b443428ea48e431114223826a8d0b309475a42679daa378c3428e43007e15ac6dc8ed11ce2099c39082d123361d1c3b687cd01160d6412a875f241a150c75f8ea5055a188c279810b094d099e6f78de30d0a390c7388db91da23b542b9803f0ad60f2409c81e503d2075c0ef8d91012a099c71183590ebe08ec75f8e610c460b9431e4def9daa36e434d8ed08e43099471146859daa1a1475f83c902d215ac1cf8dc91b6e395425587211ce136e61cf83a11daa36e472186851b9218946f18ebf1b6e0b0425587029b73378c6dc87cd0e8e159c01f8e25233536e66f18db91c46159c01f8def01460f2404a8ed51ce20d643af920d1d7e18dc7524e259bde028c1e480951daa07940f481d703be) (ReplayFast.packedGroup 6 0x11340518e790c7902c62888609229e1b849bf866b0a320e5c1e183c7016249b446588cf0f0a23044b1918d117217ac40287f30a5a07ec44840b1816249a48c640b18c12453c9bf808311da07d430486e102fe19ac28c839701620a6442e40b18c124ff43ff81f502fe146405888ef251a034c6b1889481631824370839707860f1c0689479029e218c48f85eb01621904a784863a7fa1ffc0fa86e102fe14641cb86491ac602c42f588a090bb21e4431886b01b617ac9ea885c915318241e183c5078e4bac454899d137626c48a789a70f0a24bc47b88f3231a23fc2f59575131d23ce19693c706fa23ca47bc3c3078e453c4d38785125e19241cb80b111e7144446d48a9a5d623cc4d788a9131611bc4bb88f725ea21fa454c517072e0f0c1e384770a22234c0fa817924a61ffc934918d11ee036c45492431ac6479a479d2eb072e18241e183c70a3219ac4799347133640044048789130224ac3c289a50922253a4c0c51925d640043049347100a1c9c4cd8fb3115a0ccc0aa80ba929f2fec7d948f3a5d61824479890112ee253c2f185e5130e23bc8a7918d123e258e1968e0c9243191c3248920929f4bac4798901129e11dc6b9494f92ee0e5c3048987229e247c32480b10a22232a480c66b0a320e5c30483c3078a0f1c43d914f10fa21ac3248901100a1fcc97784772aea21e2480c5e30bca21e4237886291e705fc3358519072e18240ff84830a5e1fcc47986471d5a2402479c8f30c11240640285e30bca39544c348f38a5e1fcc28c8901129e192440285e30bca262423788f2929f258c6bc49018a5e1ffc3f981ff07860f1c4808963100a1904269814f0e7e0344069894e92c7178c2f2894f923e11bc94649018a5e1fcc0ff8649100a178c2f28901231a0cb424e490187860f141e3957511dd23b693480bc91bf178c2f588fe91630cb4940488987860f1c323864923cd1826458894f11be4bac4e3890111da1fe440e8609116226fc46f89c7120235e444485bb133d23b646f89c7116226fc24188ec929f22c44df88df25d6271c297852911db222423b89771321237e45889bf07820f141e388ed1cd2141c4a789cf0db6142446f81f5070a05e45db94770b76258a476c9b311da14444c0499f87820f14a6c498191be22c44df81f526fe26444c0926b0a5602f423c8299111126060bd88b1137e07d44cf87f50e6a4d842e983c1078a067c4b1c0a3089923b645889b30abe153431a89cf0a2623b41e083c51bb123b61e388b1137e4dfc4c8888908f2450c9bf8991116226fc74387f5102a11e433386db07820f1447681b5089a16ec34348eda6fe26444cf83c107860f147fe84ab243d22c62af854d0a16140c31a89b31162258c4d448b1974a143446f937f1322267c01483c1002e0f144588145025a23b426a89811fde3fcc7f484511fcd3fce1ff8ffc9fdf0f0c7f84963974a143446f899f26fe2644248896326c20f0c1e283c71fe63fe42288fee92c714344b15361825a22c299cc8831fea146489687770e0e4fe49b0817f053a4ce44a353fd8dc2494a9fcc8d7225a220c0bd8ff50e0d4f9e0f781f710c14b2e1e183c70c8e4b2a9aec38906721e5a886c3c5078e20149ae866722194f3e2af854d0ab615541e183c70c8e19244528785112d4ee615882e6a76711f48e55393817a1bcc765534787860f1c3238649268d4e3e1118e629347146c28c89a2a7030d149fa4ff581a603447fa489b878a0f1c44d536b86920ac4175491f87860f1c48f8785131121ae1e183c710d521de1e183c702ae055443b465d8dc20f0c1e3865d1cda4b2e3248876a51b0f0c1e388e70f0a23ca936c3c3078e191c32492ca845717ac115523787860f1c9c9946923cf268c3c28926a37f0e2c58a516da91a235a156c61d055944b61ca839b231a23ea893c24904d544364d78e69128d4356373860aa003178c2f28ff5931a11bc47d4feb81a621ea62ac38b18aa4cd43ec4fb38a22235a72ac46f11e1377e4d3829910f937462f2898e981307cc0bd81a09753199c36e868896ef0a64a1c477f8efe4d5a58bc4cd0d724fe24bdc1e10da525be8c688f0855b04441ac82ad22da48324b5c47b2345259e1ff84511cf61eb45af4907830a0dc23fec2d70451050e28d85190931020e0a183fd12ba007c00b80828e0b0b74801463d852a02f21dfcc0916ed050e0a183bf07821c1488393b70f3a203c88c83c5221a0f04883855f0a9a18f434093bd0bba445a382c143077e1c1448382d105ba1ff49db879d101e259c16e855f0052153400b814b0c7a400a4b3c029002e0f14340814b20063fd434d93bd2001241e2af80290a9a005c483814b0c7623b23fec3c1002e43543d98fea8e0b050c1df855f0052153400b87050a22241c31e814911d91c1616e855f0052153400b85110c7a05248014143877e1c148108967208a0f0c82a83c520b20f048288029002e25ac7be808d0ffa229c05781431f651ff638587130f4a1e8c1e7853b011a1ff24b5c70504c640824b3c3c120a200e41318f7c8e0b0f1482c83bf0abe00a43828761241a0d5c162902706b24112382c3c520b2169404783c320aa1c143fec42508a241721dfc3bf05924be43fe49638052005c0a247fd878641541e2905920ba11441df87fd01e203047be8039011a02ac38587130f4a1e8c72a84248ffb)) (q (ReplayFast.packedGroup 6 0x224493688cf08ce4d442ef8df085330f0c2af854d0c6a0f1c89b845508a206840128609078a254c4718e69136e05ec471804907860f144228993135611bca4d8469120a2234065839b03e222d443b93a48343143422a855f0a9a18d430483c3078a0f1c0d0914b226e114426d84b52aea22220d0c5090a1a218422a855f0a9a18d430484ab034221fc248887c834314341e083c3078a114474d8ff1036a11342dd81a1135e11dc2eb89b08343114c02484e509220a6496589c30dc249440d0429980920f0c1e386d72a9a210441c87fb100a19249a3847908ee49ac43580bd0532377c3c2892e90c32184284855f0a9a18d41e083c7225221841e283c3243e21fc24886090a1a21f643e937f111121f6304887d1113264c48f898d0c7a228243ec3c3078a0f1c4bb957510fa22244d2487f87860f141e3898b0a1a25dc9bf9575135e21fc444c4832a2921862af854d0c6a0f041e391290abe153431a802507820f0c1e283c7243e21842898e691276251c437c97726fe218e4378483129521861e0855f0a9a18d41e283c3243e00943048029002e140c42288630922234c0a288611135218e1e0855f005215342ad8555002e233c0a288a510c304b47f6484587860f141e384b52aea247c4c988cb28ea228222ac55f0a9a18d41e083c52242211428488450a1a157c2a68635078a21141e3913d09563fdc0da83c322623aac8a083c1089a16ec024860907860f141e384db0f0a55d443086d710c64d1c4d784551319218e30486d710c6225c49381fb2a9a4a1c29648638c121b5c02480250c9218f4450889b08ab1154944954c8c7b192431e4861938622d449986e103f652b2422c55f0a9a18d40148017078a0f1c89e84ab028a3fda0c3c6e10a51052e1e2913a816319cc925408387860f1c49f878512310096041850d0c12061c36b802524da02c405e837f11220d140fc93df27b102c60148017028a00941d2918d117223342af854d016218d400f83c10aaa0f1c0a588c1047250da0a5c0251122157c2a680b10c6a23340a5860907820f1c1a483471a45052e0c38025119a157c2a680b10c6a00a41e08017078e052c45e83832211020e0418025030e235c431918d117202f414a829311b64bdc430463d86664efa041c50901061af430481870dae0e5c1e183c7108a145c431918d017a18f432086491112134c473817f029e4f3c0fd92830fe60a54383892f01a20a4c480463d8c7a145c36b8669072e0f041e2880510721a1c2dd88958192113231ec863231a0f0c1e283c70c7a55d446f8dd111dd18f631e88638cd208048854845830e182435e86690abe15340588635072e0f0c9a389af125614640bf884525a2218c4dd937f131a225422b84532269225636b8669072e201c402882b10724f64942831f2725218e9a386d72002201c41593d9066622b2422d3470dae19a41cb87e50f1220e44049285200202f414a89ba8f2f11bc4bb937f11e221ec4ce852f0bca494235ec3c3078e1e14041c4db0105061e01280b10c120f0c1e389a111c6061c3c289ab0a1a270c8a78509136d061e058802511c6061c106c50d1385061e0588933004a238c0c3860925960e5c1e183c50a2e1b840d087f3100a177c1068467132508360d087f7105617ac482918d065a19720d0c52d03f622d20c3c3c5078e19943358187136d00962af854d016218d41ab86090052007c012855b078215541e38179112a268410689c30dc207d494187f30fea1ffc39a8795108a1e5c8c68261120a1af416389330472218c0d08125286d218e1af835b216d1af644a80b10f2e463448280bd0c1208344e181f50dc2268494187f30ffe1e544228665078a0f1c33589b70a0207740e887f50e6a481448a91e10692218c1af91d30d7a360c4c94863912a02c430489a1041a270c0bc925f11691e5e30480b1112a08344e181f50dc24a0c3ff879506fa0d0c3cb484583ea1b8428b92cb072e20144228905231a0df41d648458bd6179421ac99326fe272a106c609072e02c444a89a102f206541ab8029004a0f0c1e3851f10c6211435286df0dc6272c8c680bd26fe241410689930a06036c0c989b7086a26ac3c28933116a0ccc43b81ef025a306221ac39d003e009421a814f16ed218e3358503136d21163048397016222544d092cb07860f141e38845132611bc9bf8503120a272caba89a3136e179443189aa908f1e2442348458c1202c444a89a1259623b44e58503136e21141478904908b14740bc839707860f1c2f580db108a20243c4884713561e1449988b503de358a476c51d0c120e5c058889513424b2c1e183c70bc6211440487310f12140c4db884713561e1449988b5066621dc05d4895912a228c44a885d0c121b5c3348179072e07bc4ca88ed11e223cc4c388f712ee034443d48f787860f141e391711336140caba84671346177c90548f38a3a08aa476c99503de1824237918d130e4e0428e8793039e0a347f548a9930e25dc43d4895870a06542af854d016218d401483c1002e0f1c0a291088163141c05848798c8e218ea28884690bb18241e183c7124102c628588a901620a5c4d786090c7a1b8443f937f131651c43ff87951a8102c645486090162174c0bf835707820f142268fb30a22028c31e86e322da04ea058c5d30c120f041e280b10a2223349fe87f50e6a) (ReplayFast.packedGroup 6 0x23aa1e3c41f043e365a1e1c41f043e0f1c18f83c308a70f04475833711250f1e481845311d219a41e088eb06fe23f437383c7112607e4983882c883f107c2fa4455878223ac3ec889288a7087c10e8906883f087420f80c1083910d62ee80c92a35107e1e0829a883b177413543c7843a16ec064826a878b4b9c75743c385d223921e0c54f0aae0a542ca43b78256224a1bcc21f04732ce4824422ba136412411e8f4282df06440b74215843e087492d420d8dc6551a104c6c10d724c7c1ba40ad8dc202b20d0cc350906288a0c3c03322c505f61c28c1a82df087c10e867d06f1052e0f981f110e5032e0658389070e2e82065cc3b07162d4a05ec4e1188d020e3738d6080532f0c0db402583a6474a00fc1db1095005e05e801f019600a40fd86090dc2005c9368bee802f144400b401f8c1200a437080cb002e009400f893d24a6141c3fb89430fbe052c93c83331a1a020a0a5c0cb004a05540ab8082803f007c30480cb068a3834014401f878e0f14734860900521b84065918d017a007c1158997132a23c4a3c80d101b622a200fc60900521b84065801f07860f1c92987f7105649e48da814f00d6257426d84d30c82198205ec0cb068e1822014c0cb003e005c01286091336251c89693590a0e26bc0a5888303ee3fd40b780bd0dde05f4014831f06660cfc8e9892b121a0744a09417d803e3ecc00b416f803e052c4418ff5019607dc00b8507135e00944a3867326b218249a3912d13361b8c1a29449121a00a446b945f12564ce42ce40298a3200a20a5c01f002e141c4d7851901964d64896899b0c1225dc288898d11ae07bc096817b02960d1460c80db051a23ea0a5c01f002e141c4d7851111ae05ec065899b025a07bc4bb898d0a324d64896918d017a23ec377820901b6474c18f8c188197007c4568609002e144444881f5279e495a014c12d02dd007e2858017803e052c47180cb0342157c2a686350052005c45a8145025a3ff20a5c17d041a007e2af854d0c6a06840658435003e182436b817d08aa14740d0855f0a9a18d401283c3078a0f1c4a3912d268e39a44d7954d226a20e488684572275007e30486d702fa115428e81a10abe153431a83c3078a061c00f912d268e24ac456833327b2209c89d913508ae443200fc187003e15541db918d017a08e4901855f0a9a18d40d0814b0b42032c01280290782005c1e183c7224a44d48a191e9215a12ac10a85791ffa052416f82c90eea43721dbc1870c1206842af854d0c6a0e94a39835321f1061e22983c3078e1e14065817d0342157c2a68635004a0f144a389a51cd250a44d7417d82fa149c35e417d8c12068427281870fee20ac012817d076e24620bec609034213940c387f7105605f41dbc64906624f620bec3c7078a39a430481a109ca061c3fa88150dc20f0449386672a9a1a242dd817d231a0e2c44a88c082fb157c2a686350c121b8427280cb0342061c3fa88152a9a199c3f987b70fee1f543fd87ff08aa147400f83b70aaa0f0c1e3873d0472239c2f580db08b24bc4404841f083a190432386430c8a248c2698897029e07ec39f84e702fa12b425790b10ace00f435044e58c12068406583c7078a00944a98e69136e061c3fb882b0cba157c2a6863507860cc44998785285226aa25cc49108df12e40e0928a88ab114c06581a10abe153431a80250c120f041e283c7224a450c8a384ab1ffa115436b846f1276263473481871316144c3fa81b5102a11342dd954c88df0f0c1e283c72aea136a22ac3c3078a0f1c4a989931cd255d44db84911355114e06581a10abe153431a843580520f0400b83c7224a450c2558ffd053314340a240cb8342009430483c5078e217449e89a11cd21b5c4cb85190cce08ac065898708de4dfc478899d0bca45ea065c9a1078e0f14012893d1cd2265c28c843501960a6221ac4350342157c2a68635029510d64cd8609034226841e383c5004a24f47348997030e146436b87f30cce217411588050abe153431a83c308ae44d2115c395073625ba0d0c0250c120f141e380490342217449e89a11cd21b5c4cb86670456266c2298987086a144a229c46f0f2e0e6c4784435878a0f0423c847710f637644ce42998a1a2332115c1a113421434466804901970f1c1e28025127a39a44cb817b0cce182436b885d114626540f780cb130e08ac478918d07160d149ee422b873608aa065c1ef132a0f0c1e2846f08d223c4065839b11ed06862af854d0c6a182422a886103420a6425584e50a06114c22888450ab61b7c36b84348ab7009430483c3078a156c4c5889b29364f9c1a392368ab700a400b81450abe153431a80250c12156c2aa83c3078a12444d5893f1312233c452949b28f651d49f380bd124650bc9b5838d1211114e2558029002e0f0c22944e590c20a6425581a108aa157c2a68635004a00a400b83c3078a0f1c2898e69128e21bc49d845108a705147f84299834211542af854d0c6a00941e183c5078e44dc22882990a2639a44a3893b26fe526c43142998c120a6443083c30abe153431a83c7226e115422881a1108a0f1c0148017028a3ffc01e86090dae0f0c89b83ff08a23b2401283c1078a140c272866708a613b43f288392a9a16ec8fe844d0f321e946be8263218d1396469812d1135114e36b804907860f140bd86671196))) (q (q (ReplayFast.packedGroup 6 0x4ed405483a9044e1e4c42092db12d2116436d81f523b9089e1e08027032a4ed405483a90e6e089c3be878b10724b6c22cc21d126a25a433486db1d02197434542278f121cdc3fd83c1004e06549da80a907520de413682110436116442b893512d24d5c1b393bb1d02092c74691c709e200d40868965053625b407884771bf62554385842b0df2089c84a44598e6e087496d878d102a0d2c4a28e81014609ac2dd868c875302a401383a916b90eae1bc826d043a4e8c13543a9878206549da83a9126a4b6c3c98789238e11621d4c3c106960eac1d484f1843a028c1c943ab87820a5c0a543a982f21a1439987e525a2140c4b243938c2a09aa1a5d2db0f1a205436e8179043a3b3432e813a81530f040138195276a25440bc83c112f207cc1bc821d01522704374813b014605be13585bb0bae27242f294da815302a414b8179078225e44e492bf0f261e242819497136902a61bc83c104da0a6c44583ab0bea087479e86150b09009e1e0821f043a05bc1b983710d4219940bb8185004e25e449889b511c20ca40f980a909de1fbc3ca83af0dc62732054c379004e1a844988225078225e410f821d06e2061447083570436106c054826b07260e1c3ba834b105a1f3440693bd088e403a1a5c77506ae0d2c3cb439384360874837900d21320d2e90685690f9a1e6a054c357004e1a84498821d08360de411283c1043609a4054906f201a3e1c9069211103102a601386a11262087c10e8371030a2384134841b06f208941e0897904360e1c05490071f02206438884450e9a08a483840a9804e0f044bc821f043a0dc40c288e1070e244c1ab86a1126209a420d8379044a0ca410d920d0b4a023c3b08711015220647c183931f0902a610d8f75201640640cd82e51f51009e10f821d06e2061435083c106f20d2c1d482250e7a231419480a9004e087c10e83730d860dc40c283c1118a1b7420d81dd06f213c41d7878b23c2398c8be88c889e307f4060885e804f0e241bc822504d211040b783570ac2087c013821b043a42a4808907320fa15a42d186bd094e429a054c3c1043e08741b8818506961a841d4873d118a0ca41bc816f044a05dc1b9866506ae09ac21f88c5071222ec10f821b043a02a47ba8f831f023e247c285a5011e0e4e3a28f6905ca3e32054c8c507120de4468821f043608743ec882d006e0e4c839907d0116485429d85e70ebe02a427888370ed61fba1c9c03704360874906808d088a41c41c98228905b086c10e9007241a40423ecc4450ec21c443ec8819806e20b23ecc21b043a401c8078039270d1cf61bc83c1043e08741b8818506961a841d4822506e619941c6873d0fb209ac1c583790bae25b42f286d9103120b61bc826d043608742eb829b01e237ec055808d20e51f66134877586ae086c10e901720ee1104854920d0f9a1d1c223822921411cf61e0838b071a1a8410f821d06e206141d485bb04d61e5c39e87748f2f05bc1ab8561043e009c10d821d200e41ac2b4844720e200fc3af84a720e91dd61e0821d0b7609ac1ab821b0eea111c807856708824044906883b0f9a5364406901312d621ca3bac5a3043a16ec13580a306ae087c10d85690eea111c83d82290e8e1f34906844120f91dd60b783c112ca146410f821d06e205dc1b9866506ae0de435e84ed0fde1ce40cf874501aa358c44e46bd8c3a4e543af43a992360e2c45f434b87820de41d4822506950ea610f821d06e206141b986650d4205bc48d89250d7a22fa1a5c21b0d420f041d482c906460d2c84346bd83e62c5432e930887530f041ab816f043e08741b88185043641bc0bb83790d7a231446886dd06520ea43c9878b0f124784731883b25a11af610d900d043a41bc1ab86bd213210fc2229095212648348fb82288d7b0f040b7821f043a0dc42dd826b014605dc35e89650dba54f235ec3c1043e08741b885bb04d61af4051817703461cf6060814a8d7b028c58a821d043e0dc40ee83730d860de439991e10fca398c8e38955083645f2350c21f043608741b983710d82504232ec5bb1c35182610d821d20de08f480e45f580de22ca2cec23f2029157e71184da8ab723541be89448aab21cc436837d10bd15360fe94aa89cf388c26e40838686020a22cc50312810de622c837889cb01bc44e4459851e2d7222bc503086d11567c28f77047a3b8a1e3c1e305110eae00e801500f90de61bc83b708aa240c1e088eb078e22dc1c583ab11f2028c58a850311e911561d5850b11f10eae1e388b706f20f04475821d0dd20eac48182150baa23a4229c45304d50eae1e088eb0dd20f1c45b81f3043e08741c583ab11d205bc1b988f50cca2c5498480a30b76546a1d5c3c111d60f1c45b81f30756114e05194e6883f01bc0b843c786f20f0e06483b78bae546a1d5c379078223aca8d85bb0baa240c1bf866926110de61d588b70a220de21d5c379042a23a420f83c111d623f4373821f03e60edc1be82ef05d2049418f83aa876f23941db8379042a23a41e088eb11ca0e1c0f988fd0dce114c1d5c3ab0f261cdc9334379883e0f044758903078622dc1c583c711ca11543c9873708b223d40b788e908ae04941bc4459878223ac0bd8c5511250f1e48183c111d60f0c45b838b03e6107c10f83c727e61e4c39b82ef024a115c474816f181223d222bc3c124ce) (ReplayFast.packedGroup 6 0x36400a837901aa0df44a485e501821554241816f1162253206ac21f043a009c92d80050ab6036400a80811186236406a835906f2087c10d822520fd036600a80050102087c10e802724b60de414a85d5052e09ac2aa80a301b2156c09d88c306b2089419482a70f1e1e2c3bc91e105fe1abc41b413b83fa0de4068837d075a0a9a06cc21d004e175413582950c0200540028081043e496c34083790436231449a83590702089484190090b8e204c3a78229088e41ea00ac21f043a009c92d83790736086c00a80d916ba0a5414b891b118a0d2c4398e2301a2258444e897302ae367206cc015000a087c10e802724b6251446a892912d20e04485834904e5035624180c10aa9005610f821d004e496c002855b002a38341a188dc802b08740138005043e496c1be83a8800b087c10e802724b604ec00a8005122e22fc06a891b0dd209542ea845281ab0a8c1bc8293052a21a449684830dca4c2c2984005802a0a8c040821f043a009c92d8379000a230c0a580d5126a0a4c14a886d22f2252206ac379044a0de495c83ab0f26070c06880d901aa1cdc0ce414b843e0874013925b11860054040837904361a8c2f285eb04de252449c82950baa0a5c49a826b0296028c3c9873710763b1484a842b1281001600a82a30a2e0204013868106f20e6c10f8211043609341139079201a0d84152829f034617942f4827104964ae43c981cf02aa22bc2ea90990ad217248d28813000a4da2125cb5d04364034013868104220a542ea885706b642620d1c21f0436089c83c829f01020d8c1b08379049a005415185170736092c1e082790ed20bec0e781a302aa0a5444e42fb8ed21d9c0e782fb0d690f0601385dd04360de404080db201a009c340821d04d642642b485c9101a204c3d2874f1afa08a484a843d2125092e10f821b044e41e4152808106c60d841bc824b049a005428b839b0dd24ae41d587930f16034406c8737100a192c1db9099043640342b48015054602040138681042246940ce8854876f177401343aba572478c13c435b8ad24692151c20103fe07d4462829310bd068e37086e51389005609d892901020de410f821d004e496c4a2824b03460d6c12688590d02007410d801504d2089483c900d21320a94151829f075638bc78843ab8ad20de411282110062466c3a387490df2200440780d900a617a432585c323921dac2bd435b86f2086c1128f868347009c10e80a3083904ee1e0813b12d2235410f81f3043a009c92d894502f2177413580a3018222040d187932a621b8c4de41a38e6e068a09dc21f043a009c92d813b06b6230c0bf850711a10d6e10f821d004e496c0bc817b0a0e25021a5c93502f223120cec21b201a087c83c80270d02084410e85dd04d6426405180c10b4615a40ce88530b92043401d880f0dfd04ee1e0821f043a009c92d834b118624d437485dd04d6028c09d434b8782087c10d8e23004e0de4136821d08b20a6c2ea826b01460d2c0fa81a30e6a1e3495c89610a0e25cc4b2914f12b10d2e92288c484e7009c10f83c505cd02061e0834b010225a412a8973052e087401385d506f221cc06886010a2e215c340839b043e084410d86e10756246c112864920de41ac83b900704e60d6c15285c70ad21d9c35a880d0bce17a440043ab8dc20a5c439821f0436388c4b08da1113902061a5821f043a009c92d837901020df446a86e904aa0a5c2aa80d111ba35041a1878f0f1620ac8f094c304ed02062a785570102165212ac255004d020610e80270d02180414b85d5217a171c40887a1043a407400e80150c123c7c04083cd07fa4edc85d434b843e0874013925b128a087c10e802724b60d2c49a837904da0a6c10f821d004e496c1bc886d01a2230c0fa85d504d6028c1d583ad8f261c7407c806f11310eae6a0894c8697009c14b82558bba0eaa113c22506f105be3c8881d0f261c741bc821d253e1974988414ba57254c444040a9809239aa013c459004e0f041bc826d043a0a6c1e185d7276a09ac05180a9118a238442f86dd01a207f41d687930e3a089a054c3790152222c068802712a20f044bc814b04da0a6c10e85d704d6028c0b780f90e2e1cd473c416f815217d444540a98782009c054887309ca0de443980d1126a052c136821d0536175c13580a301f21c5c39a868481530f040a5802706f209b414d83c3043a175c13580a3276a02a496d8b150f261c741a5886d01a203e430485a5011e4d8c8b782548153009c1e080a902de0edc28688c4876f0edc1e0850d27690ede1db83c106f209b4470845907860a6a1dbc4590dba0f041bc826d05360f0c42f80d103fa54c43c983b70e3a028c113c0f900de223a0b7c02702de089c27889c106fe2512278c22707824ed428483a906fe26d437482010cd64b943f287f325050ea644c83411c19089e1e093b5043a25e449a89690cd21b6c064826b0b7614244b292e50fca20e4343416f8152009c1e0816f118a24d44b483c112f21b6c334821d019209ac2dd935b10821e24972850912c905be054822711c22704064820106f208740b742278dba0ea43c68815044d116614b8b5c87530eb495c8e74844f1b740548027043a089c34585bb04d6491406488d4844f199c33489410a12230a054c027078206549da83a9015205e449a9245128902a61e08027032a)) (q (ReplayFast.packedGroup 6 0x2aa0f3c5530c4e4b8418e41d9a46207646f241e18a7e10920ecc4d90ad6078401c81d9246236f42928791278a214c26c83ff1d3107866ac81e110a613643c8852508824f140f38db31b620ffc22882ab276e1e643d28d7d04c6369a155c1e11b3d079e0da87910082511c00d8e2e83c313640ec81e109560d3c16541e18a4a1e449e283f509b200f442981e123fa1e6437d83d303ce31d474b8ea31c3238149cd885a83cf0f4c26c803d07ea07848fe87991d623b3c15581e687a7136401e83f503c247f43d18713083611041e98e2b1b36022c4538e7c87a711046ca84d9007a0fd40f091fd0f461c4c63a8e211b1e022c4538e6e83c3078442e83d318ea10fc76341e18f22078426b8ed88557043442985250f224f1474f845107ea076437d876d0f4a38642a08e110a420aaa0f0c5250f224f141fa885318ea3a5c22885eb0f321bec3d2854103c2148c72045418a86150442f45eb98ea0fd426c93b71bc1148e08685250f224f1474b83f510a6076437d876d1c320aac702852185e64a4a1e9c85d18ea3a8a0f0c7a50df614943c893c507ea214c2918521053a315c3b58e97087e1dd42f58e1903c20f4c70245eb90a6148c29087751afa17ac228879690bf109400383e083c30784710485d9dbe10fc758485b9db231d476143f589b2214c3c885230a4a0ff41ff83f524623a62429d2311d711366714844509b238a4223843910a6379226cce2909b21e4242cd27f006e4e4242bc297143d215670c84511b561ea2429c1d91da63aa46c98c251d7121165778b1f06fe2b823c8d2310f2120fe2c187788f231e4441f8e8b1d7237944228d9310a610e4754485383b230942228ed2908b1e4441f84471d1520fe6b78de5079210641ed823d1bd11e466f28d6f047a38243c88ed8905b10642c08594903309f413548138a961652402c34316e92006927831c8f371de42cd86cb8b021062362d2df059b0a3c92741eb8aa618ea0f0cd871c2507660f0856f03b20b349c192311c8d078616682c91bda393c73e82dd1b86045c4888d771bda39f416e8dc3059a393c0ec82c90d8a078411e81eb1c21147e02d8bbe8597147c29184db1bc907ae182921d1c9231320f3cd871c9d076616581eb03ce07640f092311cc10b3616582c9059a0b446f68dcf0ade0a740f386cb06a20d5418e8295249d0b369188e7285970b2c918879a85970b342b7831f0d8a079c0f086cb0596516c18c831b0c4a37242c1932b07810b361648801059a045c4888ded048235da166c2cd1c9d20066f682db1b850b2e18f91551c5a372c1658dd2859b0b346f647d98b020fea3cdcde505b636ea3cbcc571d2d1e462b792588efb160c2cb47798c2a486a310c0f70c41135e20b84d68eeb148c2908e3918ae3a8a3b5c5230a42392c62b8ec68dff1bfc5c7476186864e2a3a2c28f04651d0e20c92588d9f1b3c68345eb9c7238f42288e368757036c2f583aa8e7b11ec68347338c8e1b7c8bd47178db64bf237fd4a116f112e65fa8a8f06fe2a42104c8410f1220fc3ef84b8804b0d24104948106321adc01246cf88f211ec69446bd80824702358c49f188d1aae60182c68c1318240ae84cc8c171b9430546a1825a3bda032c06526251a360c8867d28b90536a2f82b1078a0532345c0eb00551a160e481728b83170412f8acf078119e606180b7078519b631193ff244919760bd928b27e24fd2325c483238918262658c470c9e0b0a2fbc28f1be917d67b0912b080a45122abc5570b061604034802a8bdb19c434e45e98cce20143f991ba8bcf02d408445cf80964dc22e4c64709224d2c2964017802e2eb22e1c0171d49170600b85ce8b0b005c355457b802e19e22b1c0171d25062e00b818a8ab7005c4dc4183802e060a2aac0172a45153e00b92ec8a77005c97944f1802e5432272c0172809127600b916888b3005c99b4453802e4c6a06ec01701b910d600b85f6883b005c8f240b3802e02ca1f8c0170bd90f3600b866c878b005c8b243c3802e459a015c01700550f0600b8562874f0d040fc83a68297052c22641df83be25ea1dfc5e521a90ede2b38966875b0e941df43a98da21b3a100c20109390de63158d3686c703ac1f8436184021ac21aec1170e8501260248db486b70124741434b809235aa194c0491c010bfe0248e5c85f701246ee42a78092362a152c0491d750a8e0248ea0853f0124759427980923af2139c0491d2909c60248eb681cb005c136837901c909be0f7944a84ab0cfca1e424d874a2d9a125c1ef2585089e1c6945684230d1ca1d41a383de53320cec37b170906060c094ae82df03aca5a414d8d820c720a5c509086d009e2b385c0800b001421a8026827707f438a871b23c21e4441b86a3075d036603780f881ab0a541a94005804e142c00240818092387200ac0491c75001610f821d004e496c1bc839b04360204002801501aa0a4c06c894511aa22041ae835903e208940688df3137a1cec45540d981aa0a4c00a837901b204ec2418225110e053442d40d98546145c06a829301b200540028081043e0874013925b06f20e6c4a4888506ba0d6406889c50e7622ba09dc0d5052608741bc85e5076e09ac0518ee51b02217a06ac0d5000a087c10e802724b625a406c896d06f2177413580a301823b942aa40d5843a009c20e821f043a009c92d80050ab6) (q (ReplayFast.packedGroup 6 0x270e0099232938314e4021807d0a76344c9e949bf83a606da310c4050c4126f61c686888ab700142ad49bb83f231924dcc3ff0b4922ae30788aa936f15a417c48f58dbe23d24dac6251ccd0bde31682f68853103c21444d78446135a4d9c1ef28c126c61989562935f0e348e649378b4624da39dc3990e7526ae36f92a093533ad462349a787064a524d2c347149d268e8ce822f2885268616e8fd6857b062415e43cb933e26842b383cb0f3a203c8d091a321852686859913f227245142d290c8933f42fc88f909f22361694891445788ae11324cec68304be510a48cd021123241724cdd04d201e412c82785a5203d23ee00288fa8ec31d846308331198d247e48f844c932f4f4c49e499586860d04588490d921a0d041a38cda932733241c68b7c8a77516c29d433f867e331a19bc339066e2c7245ec8bd064231a24c8c791099d22ee5d788ba857b001415e8376931f047c0f64977868212e44bb498d96c24ca48d1498b800a03724bbc34112ee2ba24c4c2b706e10af612f82bd06e905f60be8bfe833b067464649879bea0ae4920498186fa323a47dc3f111f525ee04d826092f30474429497786fa241a4b9c3f107a5237646e83d292df17cca84496d91be0b1a4b5c87b23a925a631182ee92cf16441e049658eea4cca4b1c33506861aa2482c6731209258633883d283cf53040f384a692bb04fc0a0802a921f055c48740bf840602fc084495992b2090411f900c92b33bfc11d8f1092ab3bbc7dc823d1f59252e09c894b047e08ec6ab49539e9633dc79249518ace54742e2494f90221e8440f894da76e3bf24a5c1391aba08f46e64949a3de3cba1a7d037069e43b232cc24104763c5a26bc13909ad10962a885590cb21092358c6b11c451e9e3d38aeb06862c124a3d1d5003222824a2c8c909bd250e0ed80a1078906360ed818d0c5a0c724a0c2ef127f129446342f786da047c163418f85ee136a0c6c18f031a19fa49ec3a1078a00ac0f6811f063924ee1779271058d24e61128ad6926b0fd40a24933844a398a498c7750c6924be01e8f66925b0cec4968335067a2be2496c92d0d51193e32788de925b0d1c1a18aba92570e7c0f64929808e1daa238c40508e1137e18d8ed7063902f605e84de924f0c2c1a9492587ea511a491c3c506a524862a385530c69247e27d843692370d1c1a08b829233405482a85a520b1245e82085a5207d1e9e1a38341195916962d2808f08a21e9c70c4915800a00aa489c3a10782232429f946492233d8412090648f5f41647be9055091311445af87af09112436a858af492170dac17449098afe1962483c4b915412416375869c92071dd429f82ee9203140c6c648ff91920c7247ec333067e2fda47dc5b9078123e631491d091ef20ac3f446618dbe198247ac6e10dae3522479d431151204cc55148f18ad6526483448ef8b02557246fc39f07a6109446f41e58d9a079426848ed8d8216e446448eb889a10c428948e98f22488a217c42f22f9239ea0f8ca116350fe603283f891cb21ec11848e391920f4a462d039118a3f52470c30d07a518268db860891bf19dc1e048dd9b32194c1e048db958e0ccc5fb489d913a336a445c88b20cd22ee63188bb19b5236633f83d291af07ec4ed48d59f423e7c2008ee891a7298423b8a6c91a312ac7d248cf8f22233608e922291972dfc22648c98caa19441e045b38b660f4a462c2d52199230e6cc9240844f2a1c53f822713f9230629f863e898b13140b248bf8c5a19fa45ecc5d064e32b245dc33315e922e600286eb09e21a7245bc58b25b122d611181390a7e0c4c2d383c088e3159c852881e83674bfc2388a42835b06cc0d681ec8343068461b48b3a9f60d52458c56f0c4a490215ec2bd078122be34a8774915b1d941a948aba8d6114a454c47f1829229e08b802a914b015ca0e48a3914622944ea813313a12296096813113e1228e4f08a23025627e22fdc5fb1bf522862bd8892913b0c9c631489b84be16e2195ccbb065631b244cc56920091c2e01b8b60828f19240a342179bf6085c3854897a9a228a2444c36904d516a629f82c288e7222444b84730b51225e4448c2b08fa30a2449c5b3086d2246a8c83ae911f3294520488d911a345c23a8a80911b11fca5b436f86de0982254c4512a9102d606e802b095202d40c584330141222e80182d521c122266118c1d08ee3082443c18d110b06240154147844a0cc40a3488388fe2132440cc03298121fe20291ee804b0ac401245ada48216b4226487d81ca0a2243dc06300be07b243bcbb904d521ce23b89e68c4300cc310486f80420522436c1a903d921ae021876a90d31b84a04918b1d7d218e04d81ec90c30d1c32f44c98cd20e14264485f840a49c20ecd52d0c6901960ec806490bb07648e046bd83b21af242dc1d92ab1169e0ec85a68d33076434c485383b236da349c1d90d2506f60ec81bc8fdb07643f6483d83b24aba3cbc1d92a6d024e0ec80928f230764aab477583b2553a2c4c1d90b111dae0ec91848da70764969462983b24e122f5c1d9241115060ec8bc68a7f0764314452583b24d0a08ec1d9023910760ec841c8a47076498e452183b248ea26cc1d91079135e0ec922a884b07648de43f583b245fa1e9c1d90da507b60ec81ec80ff05e4334807e85970d0c70642ab808238ba055c00b0006) (ReplayFast.packedGroup 6 0x3be2675c12d1de9329681b92f921d9325e23680eb25bd254678689511291323e31483c0991b1674a7548b58ae2493a2fecc9d106a0a26464831a81db17f40764219821a0862076c0ed051108be11788b4991703dc77e4c8581ee1222640c019032621ea63ac00f19e131bea32921c8d971b2c90d4c5d82360b1a5c4c49f08312b5e0259490950b01bc0fb928e94db0cc456b44d1a7ca134232cc45b01a64a622cec6590b39270679d899fa12240ea2c5c87b25bd13368ca9161099613342c593e482c329e4118849f04660584aae459d8b3a3c2a4cbcea720cd264e08d82c486470cec19e8322927b127423349279eea066c7d44917a9560ebca1f8d4692033174645838519c5079e0b181e70819224e0658993181d16ce2d98caf071a2de22d3c5a719d5027604e83a106a50b567e0902305aa42da39ec44d09f2224a04ec09d0c2f0214308c2970b3517566378a6d190a33222d9c389070e2e3a2d3ce0d194d156e248865c84b7142c6fe409d84b6027420783550ab6169c9b7826504c60b241fe858f0b22186430987752482267a2d3c2972311156e04e825b06aa0b841a98297000a156c135804100fa4f4c364856f088223b22adc5730baa184430b893088272404226425b813a096c1a983550b4e01e4170807b081e156c2d9841319e62dba209c40f04b6040c083807b06a602741aa82e10b4e0a3403c855b0e7a099420994d88e7b001459c809f23061b244cb45b38abe041408182c904ca0a349b7800507fa204c2b789cf1672267a2adc10702060c34493855b03d9169e12d810504d602742d9800506aa0b841a9825b00f6040c082828d082e4d4c2d386b9087e250c18e45b384b60414135840f04b6040c083807900f60d4c04e80050e7a0a342b985dd0dee16cc31a45a78ae601e42d3473da3061b24a7b93ab1279169ea7b92e10aa2154c2d386348797407448b900c84b7027420780050a72270c14d933f06aa0b841e591890e7a099412d936f06aa0b2440983fd133e397c21b473d800a14e44e1829b06aa0b841e5835304d615cc1e3c779249e513c1e3935487970d4c0208e3504c6248c542409d86aa027420783cb06a6462462343cb813a14e4002840f06a61cf420a84170b1e16444e080411c6a0f143b283c117120f2a637cc9714d92e265c492348797186430a860107fa098c1778309127e16bc1e54c659a662e7c8e38d269383027439e861518ca4b8c2c88417082a0d4c20783fd18de0ff41a982c9000a270413588c90b6e267a637c6150592267c13582ef056217da636c2b505dd3196147873c98ab315457a4919a9e6414a39ec2c9013a103c1fe831f082a105c603881318ca1cf471a82630592110448c473d85364cfc39e499f933e298239ec9c30a72052c91a922308ae231c39e8a6098cb105c20a840f07fa1de42c18ba584ca0b2421f891896e712941774a8581ca4c3a540d0c12242428c2d2911c933f267c97c905920ca41541db8f7c933f414488f8f9d184a44aa48cc99f25f22462533ca8514ce2a0423d8d1694cf11dc2418a66928305546374849a46a1b5602181b10356217204ec09d06a9156e0ed831d04fa46c4970409d8ab6001404e807b00f2041c0818c650056027c082936f0899156e082826b013b099403d8079000a041c0818105013a156c1fa802b030610fc050418da5f2417a04ec265000a01ec03c81070206103c1a9835518ca00ac04e8163081a2e9442494c105dd02762ee841700f601e40028103020e0d54632802b06a60514177830703da0274a7e82c9081e0ff40c684452222114e63692f92202440c84985a5217506361aa835300f6040c0838c65028a0bbc15894fd0b760a5c18f806b16e606348c386d50d76111414489412a1e325453688450bca07bc956918f197d0636081807b00f20014083835518ca0d4c0a282ef056a53f414b86f708a60632636d03f203a40f480689b9208131a67df8fb91fb616947ee4c6587ea046c177423985a608e2631c6e50db234b2630d0d119ee441262ecb751705316e5b3919a98af141c6c645a78d2a1a3c471418d860e046c18481ed0056169c0c683d292fb0fa44be4c5593b611e457649bf83b626fa626c5f704d530ae0c58500981321cc2418e4497ff1b244764ab995721aa25facd1509b52a165428d4908f2346a4c7d20707a5046e08d898e881b4654206878497df11b47604b89808206a40d7885c95730d1c55c4adba93a1894495c11f023624ac160432386462b6a5b0cafd183e04ac5c4496196c24eda377c6ef12c116cea3587748b5f16bc2d94bc7973a27e42418b9a894713cc2514a21a7d65594510847714512ede5118c2708f630da5d7c17103f649da5d6c34528cd21ce4f4887313bd2ae61988ab896cf00fc5b341e583ca2372471c3a111c52e96a518784970b15442a485590b592dfe8ce8de30f09198e29c866296fb31dc62d4b77965e0cbc63e4b6f902637f21fdc6550cae232421683fa925f00e44974b67806e00ec7b7497b830a25ea59ccb391be918c636486c30c6212725b0d1a71b5d2ce63948d8c9027154c4094b1587163202547c21d02461a0c12e802a94db2dbc5d0837f16f91cf67298a6d09061cf2536ca451c1a29b2530d12325f241724e7c49d08d92736323945293970ac41ba89c98d82137a4e3c8c90a7527168ca94c10d61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e145fa891f9806467a489c5d107da501c29f85c285ef08cc47282f709ad23b647682fc834302740d091f3082e2342399cbb3186230dc6f58bb70736179439948ed973e2e644fc8ba111bb1b5c6d048bda03236bc82b489d85ba3f047f88ff70b4a3eea2c3c0391ef5126e88c90e105a2419a0d0c1a10139103636086c90d9a2372161c92b058503b699f916101d906860d083fd252d0686468889d0342079e1a4809c83430274149889d1c2e270c14583b3076209a42ee85db0ba2079c9718639074226a4801840d14c20684463944f11d110364318239117a0bf40958bc710be3144409899283cf17442ed800504ca136c0f3840d1806126c27a919f0b86238c2c38e2291a34a5c04e489d813a227494b488191021a0a45ec93f04711d8e5cf8b9d16ca2d0c3b189f8913b027420b828b26be0d442078ba490ff53044b484a690c74444a64905e907b027c1b582608d430d0c54f464f932a32ec1a38d1a8b8b247c2e245018af614022d9cf7311a23e7a196cb8b08f22e1a190c3210d5230541968bf68b5b1b8432d4321913a0c8419c8c7c8a47160495844c1917a130204cc09910c513063548bf3065a302a22ac1171079104e58e8aef06722b021b1c01908ad014630a829506c620d432786f10c2601449f084dd0b2200142c7828f1226156435085ac86c7014429184dd275e1a8414a864f0a1a142c6fe84c1010e01340288535089a142c2868527000a180413584131bee027c2fb8363078600ac0c481ed08c252fc22a85b321d1130632786a10a46014426e850b275e37f430082c916ea4f84293826b05d21ebc1b585eb098252fc22a452380a21a84309858f0b22102c147864f0de2113413584131bea4904291846c8d43014414a86a1106a4f8426e85910c26001447646a180a2253c26e93e104c60a5432786010a1a031c4a894ff010e1a848a991b71a46344a350c87f010e2af45a78c1f133e1a824a8d3af04b516762ce92f91291253e327861301461bc4286894f010e02544b280a3012a014426a83fd04c6184c37886010a0634cc68689508d3312f434c4d13906a21fc4a84d0d9a463d7c11f9114915322a450e4caba446348a645cce714be11e467e4c5586d634325bac9991cb6357420292f91b9927061ff8f52928707fc8dd43338b463562126c24d16c62a441998b828c9f193c30a84e100a121fe4a48f1510fe0ffc79885811285223e4478caa92874ac479d491fa3320f3a475c1e31285230e9f084da904b1134412891f06ed193e46186150192163c2c886130c320a3c02884db089a09ac0028df50c9e4902461c2950c2a014426d93e1106a322c04385910b1e185430c861307fa18044e0844d18aa230c5ba8965249623aa4e0c6190c26028c04a89651381322e14a861500a2136c9f088350b22163c30c8613129e09ac2268c55118737dc461494f8c2a186430983fd0c02031ca7f894b129e1a0469349519e1a25442d18d128a4707742914c8583e2279a55cc1ff03ea27424c8c8270cb50c8e1918ab891d716440028c5511d62372450c033007e3bf23a1c5b7013e228446e459da05e406c819900b0b4a40c215bd4e906e60adc1bb802b03b607740344577851e127a1e6c005079a492a0ebc28f23a9014602886f10c26461c93181d70b3a021c2bb804b0a16349ca7f4577851e0a540288991106a1bc4931859d010e461c0e98613000a18043a185910aed1d0ea07874311da0c6c226857f248209aa22ac9491e1a3c5422a856725f2322c63c4743893e1d0a4c8c0510de2461c30981d70a16349c87f48ef91de0f042b189908b3b0144378918703aa074c9318613052a0a5c6428a6b08da167449688351a92503c21c850b04b60bac15889a51ac2246c0378cea9ac3346c25c8be08b3b321453586010b3935662b491ab233534de2ea90e6990b0a541478c851a6e127c20c91330f4d34de14a8051190a3524147883514f21bc48c381d3062a34dc49f4d49aa422bbc1a38cc69a6f014414a8c85125a20d4378918703a6503c12d4c85851e32342c1849f08323212699c7910941349e3ba8dfc934b349c1a089a49a4f276c1a189ea9a3726545764d1792020d1c25c4c85a35e16623d7c2e927320bc2268cc4709a101463d78619052a0a3c300805115ae15de6428577235d3216133859924b2160431491330f4e43b479b90fd21ee42348788567103e1e643ce86fb101e38646428dae80a301442b887af15d34964646459da9622ba2028c7af0c320a54147860100a215de3d39133093e1672028c26721da3cdc8d790fd21ee3f4c2b3859924b2101473885770b0218a484687990f3a43c402886fb101e0f8470c8c85a342113c87a90b904c6027c39e43f3aa520fca62ac58f0b220014278857b0a251ebe4838439190a1ebc7ac8911848241723d7c613120e101c2338295190a243414b87af08f2265465d834718a91ebe4838c85088e101c1fe860112221ebc1208f511dce12247aa4c85920e101c1fe860115d33cdc87e90f721e2111c21c8f93190a43d22d6c5ad04d523b6063826301721104476853a929f3c344a485c70ace253a483c28f0832127c64644b98972241c57d837d15d1344e80d906d047a3c725bac9991c2a399449b8d5c92032dd44804c8180363202686c5b50cfd265e4cb90fe9a0f15d49cb4cf38af6214a678cf050b4a) (ReplayFast.packedGroup 6 0x153a3cdc6e527651bbe1a289ba81d703ac823428780be0a1a2f4c5b71079176e1ce86ee8ba3087c45345c18dae196a2c2c5190bd1005e10e801688d7086c4a34215842a17021f6c0050b0908be5108d6a8143028411791f3073a11142ed828b01ba0fb417885950b02212420c43ed87fa265c652833b1ac508be22280a10bba099406e822f0a1a0fb4a7f82f100861e6a1f6c087125a224c874422f887e0a6c235844501ba176c050822f105a53fc178800f008610642ca83ed0fb108be21f829b08d6176c2e885dd088a02841fe8509045d20b6496882d05ae288487c422f8dee037414d8005132e29846528a21106a08bc17446cf9ca61b3c46946ab87d610ba21ac2d722ee454a206c2d72792454a0c7c8eb051102862ee80a10d56063c4d18c2305e248d420682e9053609942ed85d105920ff4002843f0a66140c117883523b6102c2ce422f87460ad411788c9062e10d446c49a39846480a355c50d014118b61a294e487d70fac63e45f9957214b220fc347083d10361eb94fe8143102c206826504d2176c2e8862d031e001435583d70876136ca7f80a106920ecc2fc8d0c8d57176c2ee840d0c5a063c06e82f105d2045c927881309b6144c69c86aa881b102c20640a183b6078c050440d8c5a063c00285dd0ba2176c61186f709b610344d18813289e1ebc8dc851293474f843c289a305351b3e24186ce8c5b308c0c7862d05e23b2c35c8265040a0e7406484db000a10fc2848b8b19ca078c20584d28c5b063c26d843f1846032417881b1000a099414d8b4307462e2a0c7c411031d0b6608984d2831f0b6448f82d901ba0ff4316828b031e358c19d8d6b1442021c06e8ecb0d721aec2ed859510262e8468d418f85b2021c06e91530c5a0a2c13282d91d960afc35b93411186127c0c7462d84ca0b6406e85db0bba001414d8d73010e1bdc14d892d07fa00146b7862d1ad603b45104d738bba1bdc13280dd0bb6454c0438d6f857e230c117c285045d0afe08b82be9ad740cc97c90ea8c5b467426d42bfa79218b415f42d981ba17741fe826505ae0b64901892d0a1a224c81592f921c90b6606e82d70bb60b641458d63067643e45108595289e10fc68d4d639592275456392f515450b6606e892d053643e416c8a209ac3031c0264ab983f62ae24d0c5530ca2519216cd54309b50b5e4d082d720920b647da49a1a1d2268481d4d5d84ae379a416d27b105928fe815933121c927fe12b896885af0b6c16b8fe4912705f444989691a451c1688c870520cd27cea6a89f3147e0df44ff45f9a946220417743e987d217e42334d1b87d2119a611c44501b923d663488f518452606235849f1301344e24e917c962f2c5c2654287850e08c20acc01302b1343620684d299e318ac2654c7d8d1611b2634cc69145611fc6254c69890211f45144c61873e0afa628c18b0a0110be015868b085d23e647c8a4c987307548c349c9856227241b94c01990247525f9c36b08a92f1e88e91b321452e861ec842b247123e65d08a4a80c3018407746958d1e1a5447c47978d1e1a543cb454f8a9e06da5dbcb5913e2120c5ad4227844e27aa5d9c4a1118d0ab677c8f051e120ab477d4ba7806600f47754ba5913a31d25a5c0b7018600aa3d9c3051bfd045602391510f6604541b84b159802302c1be8b4e930311a423380eb29f11bfe0378ab0836f07740ea81b686db0c1c184836d03be07b20cec6ff1302067458a43ad873a0e7c0be419d86ae0e1437f417d82fa2d2c1d6819c974311dc2418a4282fb0eb40be8b4a961b11ec65b487390e62c3423d8b2c96db0894508493b8bca20220c0c18112751a2e073868a96cb3d6c1bdc23d215906861bd8b6c81bb03740d089212435068606e86950d1e068413493a111f1287e149835492274d541a948f5943e120c6104733a94a444206ec73301ba0d42476c28b06a922760d881ab03d91cce2cd8733051603741aa47338e662d92437c01110dd1cce8ed83fd074203740d0800504ca0d5414983b30ada102c9a7921b289e232431486930cca10fc233891309aa14342818379010e2a04399886305fa23b40958c69113a0e3447a806f14e52a0688a8f5f047a2462489c3a109b6244c711491f8a1a021a41dce23123e1e1206ec59b03421b2c06e834905160ecc149839d03420014132856d08164874409921b289e15fc3148693087e24f441d48f59e0633c478d483b87fa0b242dd831f11ea140c903835705922e8454092f920b6408c41d845120ad23d633288f517430634827909d047a3d225c5c1ab028202840f64b87948a27e41be8a3c814302841e14b759936336c1be8ba689cf139c1a94b6583421b2a5a1c5550a9e0a6a1e3c0f71aad03760d0800504ca09a41a983c7009a0bbca7e82b3060e15b421f921b289e21f414d8bc301ba02842ab43c786a6099416f8b43053615b41e34b43834209a42b6921b249e32749aa4b1d8c52486a316c62d26810db60f6836d13252bf61e2831c8e671ccc35449a99352466a52ac791244d26a60cc8c60930326046574801919220024cacafd00de29524b4cc0329820dcc1b8862b27fd157e2af835285ef380c17b495180de30e24a7d0531e9e24fe11e90a292573d3484f823d20a123d65328a6711ea197c41488150d0d247e48f94c08ec72f1c3b1491389c2136c00282651226)) (q (ReplayFast.packedGroup 6 0x47e2022c05b11a20ff404e9029052648f403e8239008a4be486b44898c1e12247c892df0036465c177460f89123e4496f8665116a166c86b83fd0c1e03248c9460f8c1e40a2332c29506aa24b48674489a5c63cac24485830cca1de48714665859240a493f90dd0e9a1e8438890290ad24b8c7958031093e436496f801b001e086c20191fb1cf61dec85b90d721b622d42ee8b38891340a433284890482433a332c83f21c609b413e90b729be4372244c83f014609ac24f90d925be006c0078a1f107e438c10d8665053618042ee90dd167203dc201848921b5199696f805f0b062e842e590291c9a0ec41d9858b0136184c643859b116a435c1fe85252326183e11c92f88bbb184c63e45cd804646222d5c5d701b915762b384050b8914ee43d95528a4300f401c8f7289fb106c2264413811a4ef49949318867f21bc9264337882613f419b833e89fb1aa41a28c0e89f3133c0028679137d139634592c486c30d841d744cb8d72227a23bd3a90da9114e050859a886b1a5c34886290b2910ce34b86910eea323a218c28f25bd10760fe80f8875350545d943a7852a0d521b6c08500a10d3e25f81ec85f34e1c99482f88647050402642c386da0b0a18bc54b0a8e38ca081c6eb0ade1a3c2e6860f115e323a03cc079020503b612b80ec85cf05ec95142d5836a249214cc4f512f1071614b8084831f1b6c0b2871682fb1fe40e492b482cb072494e410786820eba081c4d507ce552c61c846c816b191c333849126a21f743ef87e7100e0714945407b8dca11dc95489aa80f30f9c35d86c909aa4fea015c73d089a475c1e940238046103c3084023852e0ea414c936f020e040c082829704ce0b9c011844d0ada00142cd8813180e476c3bc944f07fa01ec03c857f0d2603741498265031e20d401582f105ae0b0c6b58453109205f2015c56d289e1a4c6544023864600ac6c6831705aa0a5c409807b004601e46038437004202d4133810702063b040f6816505320d3c1d3856f0d221a5ca2788e2874f4dbc08388c7163e0ed46a490fe869f0c8c0158d8d062e0b5414b881300f6008c03c8c07086e008405a843f05ce0a649b781050a2637f48f99353118e02746a486b7104a34da011c55d004610da18bc297062d0b56191802b052e204c60384370042129c191802b052e301c760859b07fa2d746238d8d087e0b9c133829926de041458b84cb0d721b242b1856f118e144c3408293013a1d84178921910b60d3c87682d5118a1394a59402b84ce041c081936f020a140c28383a7083a113427d8521086210cc0028297086a1ca408d802b00f6166a21ac105051a4c9a20ec297052610721d3c5070a060b9c133829906464dbc0838103020a01ac14b86c10cca1adc361867509f213d427e867d089a132c0f685bb029e0a4c06e828d25c610d41d38c61271223321d3ca9b074e2dc44bb8e0c874f3f848839309222612ac1d34435a1ee42ac11d905c883b1bdc58e42e78526027417382970a2249d449690fe85cf027414c851105e20b9c2b78eda85330a64133829707510a66149829705320ea620b859a862f4f5c57f843685330ea41918297053210741fe859a853300140838105051a4b8c04e810307ea010c9b78297062e166c6038079053200ac0c78df5086609ac2b685dd11561de446486f7131d063ea6c856d04ca063a20ec09d07520b249b7883519490ea61d4804326de041c081800510de10741ce83a126ce26648ad84351b9a396c72b83ff25f10ea60838103000a21bc20e83a30d9a0ea220ec3f510d606ac20e43a9963e21bc971804306464dbc0838103020a24bc29d83a922b6536413287ed0272266472d8e151cae26e472c43a98a762b6c59c826b0b561ca41d4492f852e0ed493a43a9a2b6141c284817d1ca21daa191c103052e11b49d58611163e0ea419144e596ce24ba191d33f25c6040c23686c900f614ec083807909ca105c2be86d1052e2d7401583f505da0c8c7124b1f852602721d3c3a7163d1dfe3bf92da877f4af41df4435859210d20ecc56f03b13156a2c91ba97430c3411941df827e05040ef4b1597fe0c72014c2030051036e06d851d0e75233e7c58ee7047a3df2466c4db119e231a25fc4bf1199262e29f8c5507a51bb66c6837086df204c99941df931622720d0c6730dda1a72084cb1517420e1c0d0409b8136077c2da836e816702cc0844cc39a2a4672630cc61198523c647891ec99e31044a9c4ce58436019c0154cb998062cf42894c85a4b653d2635c5751db931866588477198907ae2a381ea91c30a144704c238ac6134a5d0d4a916f12e2e78782d11e552e269b991328b530d842d449bb86c226ec0fb8a4a96db07bc6424b4391be1152586d2e317112b4e30c85ae94ef2db451b4a619472089450a49bb86c216a457a49a3957236924a3c1f700de091c3aa81728c13311c30448f987ce24f2475c8f91972120c58648d994ee11e468748d783f207f44f045a983fe235a077cc610b51024604880ee91a748b454848a795a62bb20f2c56319e2079215ec021057a0982343c6d70d0d224e36b918e910b07f495d80f890930dc43b78884875b0d4c02842d987420eb48ad8e50829305249b882d88fb31f6420c483d897201bc4f940a18c2a177405089210ef120b623d8c6a8c5b0b5c6f39152865718b4195454f800a) (ReplayFast.packedGroup 6 0x95c1408454873f4df4135435d8c7e0d743098812870f29c469784831a550abe4be8d128443003c35c86c10d920ddc22a421785a2088206ec5f1267e325a055c3871fb215c40558e27070e3f642088fe081570e1c7ec8f6d01564dbc77740ab9fbe0e1c7ec80ab14d63f6a055c0f71f5a03747f180ab04823f24035895524fe00dc1c38fd90ae2085c7df82af09523f72157c583055e490210bc053077603dc06e8fe31f5a02ac1208fc924fe0b240358955006e168c90994df042e0d5c13687b31f890abe007858304fa48746fa868f060a19dc11c85eb23a102ae03580dd1fc63eb401b83871fb215c42b487470e9a1db43888fdf01ee1dec8fd80ab1fba3efc4aa839f0b0609f4920921d1bea186c179830506ae0abc7e243a38ace1d6a1c3cfe1070e173477742bd800a0f04130867705790e1e1c38fac8743003c4b24387870e3f821cfc2411f910e1e1cf8387081615dc2cd439f80d63f6c200824112aa3f242c192f905920d441aa8305052a474411c439d8ae216042038596870f08f47dc40dd9fbe03741348f6c81bb0e1c7ec86150ada03741328fc91f7e3eb4045856b0c423bbc01180a10efa08ec7dc43878c2a4dbc8ed89548657114423a41d9801e040c0ec42a1959a0e2c545426784ce0a845f8838b17f90a861c6838718cd099e5b18b4907122da20f4c5f107e6457a09cc39b127502560028263018e2122007c32b0f2e477c3cb832b012a003c13381e9274e04e46a88d710872359c1508c24827304e411e800e84cf003c09c8797047a35a20f4c26715ae02520b4c3bd011a36b2007cddb03d21b44007917d08720252007c32b012a15c4133813907420e8c9b791731af605a46ab800f07ee375c2018a07044a28ca195c0950ae2099c71342d98656229c58842a19aa60b746af4267812a104413341f383e6522446942178bf60a8410b4095812a0e7c1d182d9073a18541358df5089904360868134873b0e8c1ce80230535162e1fe8616878f168c2e24169878e376a04ac0a302d20252204c4090b15252e2c18c6e9283086c1f885f3134225ba497c05b124f008c91e44698d1611a242ec09d0762217248bc3990c923712472c06f1601238e29b851291a3055c4a048cd86f2231a462d2f5151123060fb81fb13f522be51e8c9119264bd45e0407d804601f21f1c3e310db12d49b2400781ee00b4384871300ee001c8d4430b86162392017c86d1f6200bc7834817902e21468f0877710a122ae1978225048913c600284f12495227e18289b48fbb15a48cd435d86ba230235dc0050d7516c62d887dc87d7159c8d1401d803a0faa077c6c901dd040602f8100831306244c44899937616a629385a8912f07d45b640bf804602fa42bc005044604e43758972856f001415b4743843a1d0a36dd281122d1a6634c88e88b8b159c2e245858db616121f5c00f07d50fce2c083f289d3199c27441c789da071c9a8447398423074239847910ad221e0fd91ba8d6b0e6436b86490d6905f60be92fa83e707bc0f881f313b521ee4ac950690f303fc8ff860a90db00c401d8ef2907f2c044ee848316051b364f98b7108fe06722ddc19b037911d66be91910d9906f623a8ef7037a3f5c1208fb4837b11d477b81bd1f7608f47da4359852a02720dec359051e06f21acc58304660c14022883f200a185413285bb06b23f0241fc83f0b0608cc182804505e64b7c00d849f1fe22e8410d84751dee36fc30986190bd63ff42018fb5047200c42b4919b0e8e1d343b687a119ee47f47ff8fed0ae233ca0decdbf050a09f47e085bb06ae06f41ac80448b7716ec8ed90048b7716ec41fcfb508ea3bdc018858304660c1424f8ff1249e15c47f6859b107e1e8c3a78fe505a608a22ddc5bb08ea3bdc136827d1f82168c7da8031113209443e6874723360b249278317047106f61828bbf167e006c0de886b8c32493a1acc3591fc9216e5698c06907f4b1c1fe841123fa3fb23d6c2c906a911d6011918920050f8644b847508fe30a20f0c7a50df6014c22881e107c11c8e1e18c228d8f1eb44ab46bf82324df20b4c16926de0b668c0894a82d31afc36382690e461a741ce80a302d2460417481b505b11c8e060883f0e46252a41fd23508ef008c23b8085014209ac0d781a90d7b1af43cbc5cd04cd11de1318797004611da3cbc297010a14e436a83a3073e0284288826b273a0982081c57302061e5a412c15929761384a23805900ae081c43647ed880643ca304c60909491f7e064814a8fbb0a042ff4779924e4032161c53f05851c5e16892f88d9b00dc6fd46bb910e4862347c6c10d72135c5d040ef8d720c24077442788fe109a33cc3970cf1179e0e981e30bcd19e6335851910f118360ab81ef05ce04b430644278dc201cc932864c815f49fc3a687110e8e1e9401b85a1011a109c96680af09c6362233ac1e7245d1996011840f262d01160228f2b0046462487044898046103c0424045808a421411e9028808b1224147859b0cca160c244828f051a183c87180451e5640a42b483fd103e22d486b46658b061224147828d0c1e438c0228f2b21a640a4018827d216e168c2b4826d0f321e8c3ce87cd0e9e203c128919b070626da307c0a129d90116244828d008a438c16dc0a101090116244828d00b609f485b826d008a433c03e90290082010c7c88fc705b6))) (q (q (ReplayFast.packedGroup 6 0xa5c2c8857106d90f7623c864e87a3055ca0c419780de07bc3c787930e561c740cb808c877b47c40e492b686b70d1c3248ebf02aa08949fb434b825a04cc55e432d9dea48a47ae4329825a04c45a7432180ae016446942ffa90e182a17dc00507e225b217cc57700a10bd621c905085c7064c0f642bb800a10ba153c9fd150e197453d41e58ab20792013c681004d0a960188ef08547449488e84031e9d0a7e061804c84f349f4289427389824c8423f8320813302640c9427187c211ca127d4c10cd9059624186e100de0d1c0b292fa842f0a4c17083548427008415d826083b30cb44fb41cf89ae475209cc00507e1000e0018138839b000c35a41bf8006245a0a1c0031b8902d600180b48253000c60c411180061cea087c0031b8d040e00188068153000c3a0408d8006073a040c0030e0d014e001873e809f000c40540498006202201ac06f15f100561618238801b15bc3ad83c0800709c4001840b0a4609e2001c27304e209e42b780030b9a0d2a001c01504f2000c14f800d06b600cc20080530df61e649cb81030069005620b83fd04f2000c14f800d06b60d2c01980530df64e5c3cc8015006b47f415240158ba609e2006c01504f215d4713800c802b0ff420a800d06961e7c224843d0f520a9402782a280070054001835a802b111c006400384e2000c255801502861f2437e808c802b01240068279002a0b8c718400380061e6437d87c7021e02a2001c2790a32146c040810f0286125c24a8003021614f430d83d1080204446aa80351ab50446024800d008209e423b8144815309c4046c3e5001a09e41ef84172736008c4128da281031f2437e805304e20d2c3e486fd07ca09e49cd8328801b09e40408049001a0054312803585c64cca006c2a7011a0a9413c800d0ace02a40858111053e364415180351b8102a6153808d054a09e40408049015200342b382fb042e1c5c3a380350f8e04a431b829e8253146428d956e811b06fc14f8081015209e4024824f002a003428c851b0222187424c87cf0e9e4dec17282ff0ffa0bea040c279011a0a7c153800d02520a942b38623007215bc9cb86810d221a5c314800501520f040cd82f9082602042db82a2825309e40468129053d06fe13c81298ae61a6c9cb408d801a12ac087870105e900361ad8439001a0ff4002808d04f20a9430a81d8811b0034153803585460bec28e8b5f0f4a20343da87130d6606fc0e686a50ad21c2c99691a2801b13dc153835b0926012401a82790a3a10e422282a3054a0ef404683dd0f6a1c4c3a7849d26ee0bec1a5821324fe4d34aa4812900da003224ec0490a3a145c272849d172a066c054449d887209e42ba87c107ce119caba80050c4612723e0c0490a36145c3e58d1e89cb146428d850309ca01e468e8ba3025a2c82272c51d0a322e4c682812d1615124e13c85750a3a146428d85170f8210e4284850d07ae26b46888d351aea139424988f889ef0a9c13c84f706b6101c63544f784e60d6c9b7834b0f3e1ea43d883dd09ed050e30e81110285013e3d8804e8f3f147428d8df885eb1e7c17a82fa89ef10e415143e58a3a146c1f2434f89ee0d3a474c76b11d248e425e84f507a50f7e1a580538a3a146c029840107bd18ceaad93af000a37f42b793330c6610ca4c5c27d1be926269e6905287430e8431c4979a4060a6a4bbc5db198525ce03881f70fee1fe4395871b02e607241b4496b8816104406e841700a125964b28bd717b22aac1a38aab12d62f5434a8a0b0a5e1fe440e87f71056120c5ec952f0d5e19824b5cbd912d61a545058973179a01e49608bd292e71a545058a8517b125ae9108bd712cb0a544b28bc48d2b1a541468965955607e4a938bd8898f2c642638b9a8d2b0a4c1468bc48ba7174c34a43a186de1bac1d04103800a040a4acc0050c26556c2194957825602aa185cb6b0899003e007830a90bb003c42e4955801e317249ac00f1269216e007885a904b003c4124103801e040a16ac00f05a9026600780988533003c14c4433801e10ca015c00f005510d600784348a77003c29d41df801e077a161c00f058524960078924897f003c25f4929801e24a249dc00f1315238600788e09263003c4b54903801e2d0a34ac00f0d2923be0078c0091d3003c52a48d3801e2e9244ec00f11391a66007869888ab003c22a48a7801e23ba447c00f1a65214e0078d26835b003c0d64743801e1d0a424c00f11d11ece00789928dab003c36a4797801e320208dc00f023516be00785ae8f23003c498477b801e240a1fcc00f07f1019600780648eeb003c4294693801e1a4a049c00f01251dae00787908eb7003c3ba4589801e1622388c00f0ed51b4e00786d28c53003c31445eb801e17aa29fc00f0a7d0476007811c89b3003c26c43f5801e0fd21e9c00f07a507b600781ec8da302841354677804649ea1a7c00f069d18fe00786eb0ce218a20d9c63f0366223a31fc88f08fe4bfa2fdcd251a6233148df8b9c8b2f4ebc6fe44a98a2611046154475801e51ac3c84463801e0264130436983ee4c121aec35500a10a0600782df022e03bc1dd835d060e09941318475050212a44098c071bce0dac1b483d303da513c2ff857108c61132254c00f0c262fcc2f5447585be287c30c83b31026357414d435d85be0d741d9834c87770ec41aa4281801e) (ReplayFast.packedGroup 6 0x8c5e18c9d040607b4070841108160ff4132829705260dbc204843f125a16748a9822106360afa349c619116a166c35c86930b060404205846d04d6315c22646b58b060a6c13e851a8d67045c99e42af855e273a23ac8db0d51047608e84748d4b1e5c0e7469b91e6259234bd2db27e2471a137c48304de072432541039056040a33dc83506a6001a2f3c9c70bce0a2230ecc07100103be16f811701de1872336c447083119765ff8afc8cab048492a852c8ca316ac135464d8d72474a2d7c559121216ba31fc0530ffd18de76086ec8c6319ec44d42bb8be20aea310c6df2395003e0ed800e85331adc14c425f8cf6097a239c6e708e50a9601f82a48b63184c2d844bf83c612fa00ec01b0039187e2888c848c3b087c481461b804a2722305c0251395063e23f818e8abb0e9436d42998d860a62019c0330ab9077e0ef93c08ba70ff45c4440d8592103225fc1d3097d0b6651682d91175171e496883505620c522e2c42b1301162e90184da8b0f25541774215a906541432a8651042915ceaaf956084974b6c1c59335049515ae0c282b1109515a602589348a7b0f6c22d8b128a4707f40fb8af68a3b19a4087451b84d61b449304519a62a09aa28bd1950fb111a62c7896684bf097c1b9400d8c2600321ffc3ff007e00dc7cc43ff8b0e413a1e3c28d041d0ede002846886970d2c3b98f01005a3de2134ccfd1c1a32ba01cc0391dc609a479c82631e3a3cbc2b380510b0618048d088110f42253479d83fd256100e602885831e5e001430086150c32184c2bb8f391e6a3cc41db83ff1e6600e42db800d1e7500e678e8039078e3ce227bc1fd08c911d623a84a6823b509408e44e588fe25cc32644d780261dd2232c6dd08ca2ea2260c5530a96475447f4499893e5424236443d85de0d52219c46708d2045c318434d852a0d32201c42d12790c86190807c88034ac42cb8e890c7e166a1f2c4bb08164dd400d93af24450c5e18b924e8747104495889210743142c27040a981521d9c13b438393e228bc2648a1a85f30a2c13086d085b733ec67f425186522d820f0c4e1000d04ae043916b0655022e31c81bc800f001c79b808b26de43b2045c08b21fa001c79b90f7025618040f0804104c6199481b90b921e200fc2d183ff0b8907867c990fd0ace0f24873903703c239ec65287170f3a43fc865880f07ca171a0f0d1af07fa0ffc94890f0825743dc0038f37235e53bc87883ff01160f240029037194a4edc3cc86fb02560a2c971908d1c3236bc87a844f08820b2413589970b6216dc219927482570f2404590f7000e3cdc8d794ef21e20ffc81b93b70f3a203c3cc87cd194a43f4011829b04da04ac13190b921ce168c4db838304a104ae0038f37235e53bc011829b267e09b41e4808b21ee43c41ff8ca5059243f47c983a3217216c41d089968117001c16d8f36800f001c03591af15d1001e1fe808b21ce40dc0038ca505920b4416e90cb1c620caa045c06b011d001e003808b09820282045c0070c2a01ac8d784d6800f01ac04790fd206e3e4c016806b21da323417c91fd194a1e8c164871321ee022c0038bb1217206540958bb923260caa047c08f235e1262047c2f908023e4c201861521fa40dc2b4840721e243dc3008f3704c642e4047843d21e9023e8d1808f03c22032201c40109ee3e4a200d0f70c2a43f421c90f51e6e00b430080f7131a15a481b42f99e6e0be487b840314d643c217cc3fd1e6e43b420084e505f243c227bd1af1c4d13968d784012a5643c226bc77d1919130601191af052e12669278c8c892f3024439423780c608dcaa942ed93c22c6c5778d7f161108de188815b02c6130424c8497046e018c2e592df116a204c1368cab0d2a0bb461b8ac1144630c496086a88983018c218449d8ae2187a24cc56f00c61b1224bc58300c64b7c5dc811303c6074c10d828d051e183c1358b4b124908de164806325be0a141d08583046e0c442e59152892b00fc5d34493807a00ec9e542a385464fa223bd41f010e02aa239c6e30dba3532224c1050d790056164801505ad10ee7ab84511ea5046e17882ef02360c1c163442f85ba06f2209cb311a7a4b046a543f187d2457c2ca43e183fe21e21cec38b26010cae7e883e11f960cac7b58cf11fa50cae1958eed07c24dbc7e5432b86563f3c1f084391f950cae1958fd51f5603dc01683e11f9615a44c695490c0211441ce8fcc86570f847e585710c2a3eac20982651f7a0f847e58fab01ee101c7e6832b07e1104e3be823d1f6d0fc621d8fce87c30f847ea82db1dda09941348fbd085e3daa1f0c3e10c020fc477684051f564be411e82d71f6e15bc92743f18b163eac1f08601276e4be43cc82c90df60fc47db84131f7a0b5c2b794ef1f9a36bc22785b10741104e7d593b70f3a203c16483e10c020b5c4db868124e90fc67d592f90b06474416b43e187c23ef41f882631ed50f867d5803f07e23dac1348fd50b460ccc2e283e105ad0fc61f88eed08263ef4217cfab0117022c2b5862088270fc477680f7080a3eac11e93b71f6e1e8c7e485830e261c5c3858fc3037a22c47e743f18c2e105c7e943e5859215bc3408d8487c30ff41ff85231f990b6e01182da87bf17ac4094303844a20dc3578302869700e4019803f1dc10ca6194834b15250a8e151840513810b6623c82d886db)) (q (ReplayFast.packedGroup 6 0x556c002800d0b02053ea9c9132823b0ff40e240f387fa03cc2b7895881e7185437583fd0d3a24140798c4d089903cea488011051e146205fc535026d01c605f8c3705b603cc0388b9d163604d423b838119260dbc59e40f380e22e7405f8c371a620e3423b8b1a817f2c6c05f8a6f00de34bc0798331023a34c436b8071173a07c4a0140f3823a34c46978071173a02fc5378c73163603cc6628349004a324c1c281790cd22374690919d053a0d943c087fb0346480c694411d9a5e02fc5378b1b01e601bc662811d18e6142c694835b0516259208ec349065901c658d8329023a33b40388d291636053c05f8a6f24060a2c18f896501a20da438c882b0cbe34ba038cd2f040e34c408e8ced017e29bc58d8071068e063a103c11d19da053c05f8a6f0a1e34a469786e1040e3314973831f09ca2c6a103cd2f074a213418f876106720cb461b411d963602fc20083b51a5202fc53781f7029e480c145806f063e259406880ff0e321cac0b9811d02aa210c639411d817e29bc0fb83b51a521bd4037814f0516259406880ff0e321cac901831f040e05c496e81251a42141426a80791cfe047427c440181e6331216dc2db19890ed605f8a6f03ee053c16d8cc50a2234c498687f90e360a2c4b2819781a24a6a0a7c0bf029e065c662414f817e29bc0a78ced08fe1434694414f8a2234c405f8a6f029e34a42108b1b1a422374697414f8a2234c405f85270d9e14246928b1b017e29bc03781ff12861fdc3f9872b0fca34bc1a38ebf02e64b74639814f0382348432b94cb091e4a2a194ccc5017e03ca16dc0bf032d041e04388e7065502fe1498b1b198a07e405f8d310a1634a43748511173a494c3ff8795020d02fe16d8d250cce331436e8b1b03f20ca41d7878d102a0ed405f8b9d07161a2205fc0050aaa02fa1daccc50dba0ca458d81f9075e1e3440a82db1a4a30dc1c48ba885b7331416d85090a0e140c6444265826a09aa0cbcb1b01e729bc0798d29254e0d0453780f304ca07f40378d2925021e4c38e8401074a108a079c50d173a065c1a083a501e61b741c593f50f1a205428192d71a49065e5378197032a0e9428583b4832f01bc1a08d290dd222140e492a681e729bc0378cc5068234c40fe83950a1634a413292810f261c74200884d01e6065c211c1571a42550c14d440194de342436791c2876b140c2fd40d981a20362196c401065a0ed4662432d874a2c6c2888215173a324c1be832d0f1e1e2c41591e1198a259414d895b1a5e0d04371859b0846048469044239b724f849c78d08876b10044b28b1b0a222e740f7829324060ed45378d2903a603440378d2f068e1b8421380071c0e33b42c58d090cae4674a65850729811006200828b1989100610a8c9316360d04136869514de14445ce8b1b05920df40378f2d010a4dbc1fe8a3e865b2c6c0fc92aa8653331416dc34116350996694888319d9093616f845484630ca40de421f928a0d4a10dc8c9127623fa09bc3b1041d04d630a82c108a5043634c84ff1c7d022e340808a801b1864006410b871a255a082c8971181017e04388a3065500f64ca807500e62782013c23100be1262005c2db14b90026392803d021a0024013874f0015009e2e68725026e00f40868009008a12ac082810b043616742b7858324b2180430a83fd21be47f43ce886b0c26003440787910b3e009a085cf27210208f481241058e9e00f4392810d026a042c00480450c464e7c00584bd0b3a37f420084d900ef0014234400b8452409a004c00b0012189401e8725026a042c082939f1d1212f427a80770b3a37f42b7885680ef002403b821e820b01dc004803d0e4a04d4085813709561d3c08289b5043e08a431290350b3a37f490e85110522093210fc3c9043d04161e48105043f16742b7938300a1041631283130b3a37f434885ea801701dc004803d0e4a04d40858137095604941e4800b065a4184120823d000e227c857400b80ee002401e8725026a042c005874f0e26087c74484e31b2208a4785905922ea0f242b395670f4a1e649f1881e80ef002401e8725026a042c005874f0e2601dc2e68105043f08a498c8f7c820b4e7c020821f0ade199462381051102194c4ce4105820a010433140778e4a04dc255874f0452173483040098e9e01dc004423f89ea17aa03bc5cd0c2100263a78725026e184401e81350012002c25587130e120f241148f0f20c6378c25294c120b612ec25e84e309ea262403b80f104ca40ec11f90190b0617ac30785ab20d109966f1905b0792129425d898920ae530427184b504ca40648d987a920be1ec4228842284cb0c14440826304ca17f483446118452419a2fed4c109c60f2498c8ee911aa378c7d185ab8d8e559a1a2c6a115210c0e455875123c21ddc18142c387620b0a094c1550251092e0bd824a84d30d1452f829304d10d162d58269995e0d1413445ab99fa0a540b28d008b3b15bc21a8b6e8897127c06e40a181c20282222c44508fe1204596444593d211f44f3443f952a2dec5cb86ef17210b060708610857f1ebc1604221859218b2070c0e1088a16aa070c2bf26f60afc14980050182111421f840b01c20b5c110443f80460a5c36542bf857e0a5c01184450d950afe222800505260b242058221852e15b421f802307fa099460391db089617f42ce40e1810e) (q (ReplayFast.packedGroup 6 0x4b8c28f867500aa222c02d88b7007d015602d8583116e4a4c97184d1119a1864470403f90264cfc8a383a90a06288201dc35b047a00fc09a8055118e45340028f4d037a00ec1e1805d074602143d587dc80bb008c207805d02b2164c18540858046021488e88c704460ff45e38daf096a0de490f43c3918e180430986190ed6185c20784690b3e231c1d181bd007604d46ac914c87470b243048cc086f3008c4e184a280ab088c2e6894e807f0d6c11e8223007e0ff402a86171ec501562e68a8107ca0a8a01fc37906b604d411e822300aa0e8c2e6859b1502204c205803e80ab184c30c805507471c1497c4055826a08f411185cd15021dac1f2803f807e3d4c7b2857900aa47f44b0879908761bec1f1437986b608f48a383698b9a3d6a1adc91920ce1734787835b07fa414c82f85cd092a04d483491fd0f321bec1f2836920ae386482d4369a0ae13cc2bc9379096a12841bc862707bd0d6e82990670b9a3c3c09a8919092a41a41f2898920ae4ebc82f91fd0af21e6437d8e1926f221b482d423f90921dd425e823e865b08ec78d402f852e166c06083b500460e8c01780e107fa03c418c8369079e1e8c389835b1ef63ec4196800086b70c641d183fd06b64be21d1c3a30592072c1da831907fa06321d1c023051a0a4c64e8bc307864b7c1d143c38da6464a1dac3c905210e8e1aa8f14874309440554381911207b21bec087065602ce05984c686e724ec177434f869e129a1b4c1cb11e10516a7f808682270514a51811329e10b362b8859885230b3418c83730b0600142218369001a15c409a837d05be111c56b8407116a0a441a9830d188e0e0422c86190bd6237c362828f04d6006498a43818232488c31585ea86fb04d47058087019221da1b9c2cd0632110c9b7908a86d34dbc2218f59088624449b7808e859b0c649b782cc86b7072c431432d8336410a166c32d06320b341478d4f21150b362b882cc865b0c64196835b06e60da4208908a86d3072c1b4837d07660ec434785710812493c309809a86fb22cc1b4437386e60044a48437386d215c40e585992ab6166c1308295087a15fc1b585ea86df15c492c436983960d9682f8f5b048243e21adc72106310bde18283b107660bda196d36f0633072c89242e596fa243423e87a685c7509c44342ddaa02267a12fc135050209aa12dc22b037a0b7478741cb800a0b8c0e5832c842f096443e407d8032004403e42158832166a0e5c6190c260a5c002875b0c6611a40e5856f040e18542c7800d120e096c0d682150b6e146a10ac2070c32184c3ad863304b6072c006800508d215bc30a858f120e11040d6c297138614e40028613089a0aac02c8057035a098c14a863111f6083c2bd81930891072e319800d0396085c0068295051e1864309875b052e00144a5921d0d824ccc171825b0a0e144410a820f0d49085e319828f000a1864309875b08d215bc10b921d0626136431a42178c6600340e5c415040e32320e2c5e501a2120c1f040b3a90a04b40988b58806b184ca27400d816600d4319858f000a00342ac825a8167081c01a91f3000a15bc409835506a60b8430e81d3039500d6002856f006a0a5c0118217249e16542c0829306a61874a4781d303c6056c0594035840e0c7c09a83190c6607ac170859d0b1e0014006859f0c020b94164829504be0a3c04e83530d6200d488b90451e7e00c46ac403595360d94283803516ea197c1c881c51062292c666872f00de4b7201ace0d06b62e0c57c8a4f006a33ac64a436592022dc41adc65f24aa17e2196c56f08690a461a4829124390ca62ac842d11f107ae2b7836f03d618ec99d856100190c66002851105c715bc490939d001a165216dc81d13550b1606985e323b24b52126c4931f5d081e2ce86330b1e001410385590019081e31983a3040e001423482631709081e2ce86330c2618644298207000a163c00686150cde16e422086d0846f125c1a38a64845f00141e14207852e16720e2c65f072220c45778adf15e6211c57841a183ee03620c7c18f0746001a0c7c0390b3902662c1859900c7063c03182070131063e031856d0ae2063c0d080c70a2253fa0d0c26b1316113204cc0630b0604042b6818f0a22172c59f82ef0342141c285820f03da0fd404c826b0172187a031c2370a96063c2b694b90996018c2c181010a22071416287b300364b7c28583c6838b063c2a5862d0ada52e426580630ae2252c147828d0b360ff40e2916122b64cfc285822e846f15b42a5818f2972132c1aa80638b06144414585db25be4874477801b00c60ec461642078516076e1a4921c8343172c0d041c5863224b411b41a18b06040414688d325bd063e2b6854b0b0602c459e818f2972166c0e28263040e102c90c81db099606849ff94f0840f02c42b68b3d0b06152c0c794b90ce60714131921906e6047c2cd91590ae2031c35d8ce500b610620e2c59b0ae21ad4349828d1619063e33983ec81270ff40498583051e127c97092590ae20e84899411d80321cf2079caef15c20df454b409387fa0e84309818f023a03cc30a83fd088e44cc26586eb088e01449d782970a820f4c3388511052a0d4c1aa80930a1604da049c581088e014404981dd03c60fe418e84cf1d22093443f4093924a0bbc08d82b301260b8a0d1c3490b0d063e08e80f307fa) (ReplayFast.packedGroup 6 0x159e00289c68ac3001449145558046228a0a6c0050299154e002857a831700140c54183800a060a2a5c023297915260118a2c864b008c19245478046385a29cc02314c914d601192488a3f008c91f43c5800a0f1214dc02305351466011886689ff008c432420f8046083a27cc02313c113d601189e889cb008c43a44d9804621c2268c0231445133e0118a2e898f008c50e44b580462862253c023144912660118a288927008c4ea4489804628ea242c02313b10f0600283c088ef008c5074469804627ba22cc023140511560118a0088a7008c50b445180462812224c023142110ee0118a62886f008c50444358046277a213c0231485108e01189ec882b008c53f4401804629021ffc02314bd0fe601189dc87db008c52c43eb8046281a1f1c02314e90f860118a5687bf008c4fc43cf804629ca1e3c02314690f0e0118a708757008c52243a9804628f21d1c02314d10e860118a7c872b008c526437d804628aa1bdc023146d0cfe0118a0c865b008c4e9432b80462852172c02313e10b7601189e68583008c4f142af8046275a14bc02313d50a4e0118a86851b008c5184287804627d2134c02313a1099e01189f684bb008c51c421f80462a0a10ec0231425082e01189da8407008c52341df8046292a095c023149d041e0118a5081c7008c51340e180462792060c02314f500be52480238182008c149802f06a9019e02381448053455c765402383be0a4c01183fd03c20a4c01183fd03be0b92011c0c100460b04105402380460a3410f8269041603840ef8297043a0924496802901c60a1c54d925d010e04ac08383d707aa0caca5582af0d361e2c2ac85e523c209d411182250bce099ca8340298416087c49680e103be019c014825d0255019e1468297167253646a780068053008c1018029067e1acc03342c181c209aa144c005055d0a1e0118aca84d309a410f892c84d3144410f812b0a22077c12ece0d06f9087e060802e80c7072c031420b8f4e07840efc0c1051a077c1058023178610220efc02302fb072c0be8f3b065a3c3a0bed09105b9054631783b88253072c7a1400f84fa1a3c14d834907620ecc1439509001d03c632b8976814f01bc053409983960a5428585d71172111c04c80f10c2e0142078c5d71172144404c84470996001406380b901e213841a9803f29c62bf2078c0930f4e169a053c17d27a102360468a5e814b0a3c4e2408d811a140c078408d83fa0e943d383af0f261fec6818cf9011a14b467e408d8a1a2e3c0bd82290a4e07f41d287a7075e1e2c8f087930e3a0e541478bcb01a202344c289830bae180458381a102a2054c05180a7014a1be43de8485224e360a078cd0304d22c1a06fc087074102261cc8128805f008c5e1828d01be04d4135802f1c1e022407885470a92040411991d5060a006413083750d8611b439e4089805e0224078c297249d022601780df00460a341498c9d1786077c2a3857523aa31d4459402f81be00bc044402184c2008474e8ca2811304d40118293193a2f0c1a9860b051a09ac6fa82970b2a15c4a6c402f8aa2037c09a826b051a087c6fa82610112160409a8023005e0a5c164844d1a9e166c1fe950301e2415482c901510aa3df2078c02301e22164467421f804632742a885470526001410f40df85820dec0e583a30a8e15440028023193a160c14487af0afa16048c180df05d20bc4149829704d6242c12e86290ba2012c22b94d9086e141c37b43a386f600142e1837b00460a3464e8bc303be00141d1932f07820ea411991d518ea4ee21d4c2930046327414b82c90b8e15c40e5859b12920ff497c903a87470e8c011828d04d615241308011193a2f0c0ef81cb29fd0e8e14b859486f7008c5e182b90ab2154c1468293193a0dec09a826b04c200648ea88ac86f7154c14b837b04d60384a76437b80460a345e182b90ab232740ef826100220084a62862529fd0b96017829705c90d96822820720910d6e65e8a5108f233721a2c50d05460a5414b9235125a072c17842a38b9a001a11dc8c71a9108a6151823b0bae072c14885cd06b243ec1a282290e92203c1ad9144868b0a8c190c5cd20b90a8e151832106f60d9404343218396175c8a482910396218c1a282290e92203c30083eb03960c821bdc1cb20be0dec0e58b6486f70a3c96f83650396160c1198c7529f90de61478b0d24b10a8e14881cb05450d9614881cb01920a8e151905e86b718041f58321888244ea151c1cb079208ec1478f5b06420a8c24f837a86430c8497c835b06c908ee14b8e8504760d149b792f9063108ee9b783190bae072c8f583ff079e1e74407823b0c0245248d090c506b7218c14087328477072c87c8345051e4b8c0e5823b21590d160e5905e8643175c30091491eb624dc862430d92360d1204dc0430641003e007809b03d908c631c8230853319a490b40a9873602a211ac0dd0b35085e52d8a530756281a10acf5f01ee16ca0acc445107d052e26d8006810b22346454067970a052a02ec9f71482297c34b8a58804f4cfc013405b8042004410b40338b4600ca024c6490091015635c84bd109100fe01f803b216a015402d921d051e085202dc30d188e23342f5821480ab458402a94fd07660d5202ac58d020208d403388b722c2231c1e9829929fa0eea01fc03b0b9a008c24490b50b06))))) (q (q (q (ReplayFast.packedGroup 6 0x14c07a816c877b24b435483bd15763054263832302ca305a1decc0d0d520ef455d8323182e131c03c92c118210ef63548323182e131c6058abb074f1b7c1d38823106635921d3c71f0e620ef2191c3230a1a142c043916b0116306a191cc150646302c11484c708f2120c606801d182d0c8e2c982288157021c05543158dc2195217dc6ff08910a661c282988187030c19142e382620b8a16cc7290c6d07a600e81e8857b08a414d40558d9201520c7c00d031d0aee09a925c8237074c08d42b9826a232a03fc38500fd0a962ac84c085130d044a840b58dae02d2024c399009109e65fc8325090611d2055c555015508ee2638481182d079665084810aa9075e36f8604835b0fcc8994199894a489c1774027a2c2009a0c1c3d71ac1058615c932f0781047ea7e921c8213021c073c555011503767688318812f072c2e69146811f163c0478411082e01443a2840b0b22163c661865705f5023e1478a79011e47cc33d408f851e29e400e8229011e0a5416c408f812e0a3c0b0808f00a1025e30c840f0b22184c0f28077003a4dbc1a2858f0bae06b43a184410a35007607385f1003a060c006829506aa0d4c084809705de0acc31940978306037408f829506a6544c0cc810903ae027420c85910b1e175c28982790aa64b242e281e32af2025c2528e7683af14dc0ea844126d904260c1829506aa0d4c00680e7021231b403b41098bae15640844199801a13c206ec5d703060a541a98a6b088e47d406e81e30eca04220c1c18314d610e48af41838be2007408f85910306103c8af81cb0c3215bc07381d7052a06620ebd3ad03ca2daa0ccc8490476001a0c1c6c500a1047e2eb80df12d5039e30c80e681df175c0eb40e781ce175c2f8801d0b221b1414a81d7124e241c535804b0331039e14785910b1e047c0778a6b088e47d48af85dd0c62039c2db82bc81df047c2eb82950be216442c780ef051e075c1a9801d124e1b1420c818303c6118430e82630511060e1aa85d726da0a940648183130e09aa152d36d06a63a741fd861e823f175c14a8355059217c42c8858f01de0a3c0eb83530d62007449381cb11720ff4009804700960504424811e8513175c230844c833347d42ee81e3022e0c5433d411f85e6072c114860103324972084c59100ee100c2168a6b0899025e2f8801d25be17c406f80970132164400e829504c6031c06482bb0ac2047c08488ad00ed04262168108823f16442c785f10a7e047c091807708060a242c681d50a02238a06fc2070b22163c0eb80df074e0a9426d84bd05de530417dc5530bd50a961d380df040e075c26a8b7281bf0e9c147840b040e104417d81d70c261dec06f85cd02520bbc45c8f5f079613541528353056214342ea42a586920ec415243cb9e32035206fc61301bd0bee37886f3211d037e06f80d4854b01dc17785910b1e24242d7842505f60fc431d81a281bf075c15286190ef601dc2cf820705de026420882c908160ff42e6822906923c64a7e830905620f4c42d85b501be180428685fd1e8235641e542a58c2603540eb840b040e3c6437882ef0ef60c2403b83d30b6a18c20ebc2070452180422185cd04660ff42c8840b052a075c1aa835305920b7c17982a50c32184c4748f190333149c1a588f1033210c407b8c79091a1f143a7919b20a510c64788f7f25f2466c7c78cf51f3506661a588f11e1e4be48cd819912a50a961aa82df06a603240238c751d3a0a3c96f82630882194a0ebc6190466163c2c885cd0886014415281d70862102c4748494854b0a9409c44958f0a1d12218c50d09b5075e11985cd088601442c78c7503ad08ce14a823306aa0b7c1a984dd09ce058c2c18101113a08cc1aa82df09ce31d42184311960e01bc1ff42a592de17cc4a08311281e382c8ea42338b9a110c028820709ba138448f8233008e06d40a242338b06556c147851b04664754a11948a849b0cf4a9786af27b1042630e835281bf1254152824c8047042406f400f8046003a046c02301190d6e011835a80bb008c02e41d9804607620acc02302b1085e01182168653008c46c408580460212005c023001500160028328846f008c11b4061804601822b9c0230ae5041601181048437001410d40bf804602fa09bc023026d017e011805e8ca7001432e42d980460b62222c0230889146e011851a886700142194403800a100a260c00509810be601182f88c77008ca124635804625e21c1c02307050bb601182ec854f008c15341e5800a0792048c023012118ce0028b4a8c63008c3684271804609c2139c02304e500f6011803c870f008c1c344a9800a12a20f9c02303e518b6002895c8367008c0d9462b804622ba313c02310b9189601186cc8c470014391461f800a2bf22eec0050bb90d8601183608c3b001458a46158046235a308c023113116a601185a88c1f008c44b46098046268a2fec023107917ee0118a768bf3008c53045e7804623aa2edc0050d5517460118bb68b8f008c47a42278046089a2e1c02318d116e60028c508b67001434544978046125a2d5c0230ec5158e00285628b4f008c5c3459d80462ae22ccc005114d164e01188a88b1b00144be4501800a14022c5c0051279161e01186d48b03008c4d2457b804627ca2bcc02314cd0fee00283fa8aeb008c510456f8046270a2b6c0230d9d) (ReplayFast.packedGroup 6 0x17c00c801b0326154c2f5830905dd017e01b818b0a2500f601b801106a6163c2c8830f0bd6154c2894039807a021404785d7002200cc2268591006e08a400e8345007203bc02f808d81ee0f02042c5d7002200cc01e844d0b2208a400e892d07ba0d14077403d802200f420884070a1610e4003892d006e163c2c8853703a2058468b801d17c2193a01ec011082208a400e8136806f0044114801d0a1a00dc14a83dd011d00de008850d007a1044203829506a6311c00683550a2218449b7831f032a08a400e83fd0c0200dc04280f700021c343df848d011a383462a83ca811b14340088229003a0ca41ad82930dde108a042c0331f4d00f600885d70066113400e85091b1a09aa011c0f7237d00460118011007a0782011c2950f4e00f40a5822880230354006828f0bae00cc008844d004600f41358b850bee027c158868d01620b64a0d85130282112c0a64011a922004401183490096003421e4011804600cc2eb82b104d60a3ca4880112ab6098201bc2f3059200cc2eb860102723b9c7858f61010a00dc19982b10bee3c8a042c0330bae180409c8ee71e163d84794927f006e356419987470a863c8c3b682a906ae17da02ec0330bae0a3c59c826a8047008c2bb802314d60a5430b835c80470234166857f0bde017414a80930a821444011405d852a08a430c81cb011a0b342f7857106de4dbc9d7955b00ba00f40528271036602141c4822a814b00cc2eb858b08da10ac0f1821b04d5023602e803d011a185c05e9132811b00f414a87a706aa078202ec229069a00f49d781cb081a0a5413980518c2e15cc0c7403d852a0434028810d00ba185c378808d0a0617c46a4803d111e063c0528352821b017430b808d021a04ec6a4803d03d2063c21c83551e9a1c0c785410d8466017430b850b1a9200f40a7818e80bb185c046955b039608a4019805d023a043411984dd033a0852086c11d0c2e1bc404681cb0a1a461c09d81d503d247d421c810d26e5047602e8617039608a401980511ec603dc7d3405d8c2e1bc404693af2ab6072c28185f1089e08a4286850b0a4e00cc2eb860109161f143a7811d034648e4a60877500260574a48844d0836017402885990bea3d8c2b284711ee20bd46f7919a80a31bc404685030be21dd400994912982185c1f2823509ce01420d1c11d011a160430b955b0396142c09d8233033a053c691419d8be2127453581a308bd04ee9d68a6b027504762c08617011a4ebc0e585030a1a142c0f484dd0942067421c85d3021b31d446340c187c604ac0608491054d023614a810d011a185c11486f10cf60474360857f0cae16241669324823b1bc48c381d30a0619ec0468617275e556c114850b0bd6047433f932506de137a086c4dd03b206b464c810c83b3556c01985d70afe195c0d182cd06c6554a0d6c4dd0a16165c0468617045217ac086811d02c60d4c3f6818e8347195c2b1835306d90436309955b0de200cc2eb85eb023a134c086844d0a06135ca48411d8066175c535811d07ed0236286850b052a02343d381a3160a32b45c693ef19dd068e3d386d70346329c575840116f201bca1541a38f4e07cc1c8408d9a0632bc371808c833b100413383ff07da156c1f0413ba32a13341d641398066175c3008f611dce3d5478585a1271903fe5c5812881df072c14780510b06487423585eb06f20c4c07782ea819f033c07f411f872600ce0198617003a00cc08f8345082e08a414a813787ba001a08fc359006502663bd81a280ef0c2449d4033852a032408f8137088e00742eb80df06a600cc02394a318ea145a019c1370b22047c1aa8353001a0bbc15a813900ee0acc15883091166175c06f80c9088e163c11480990c0218642f585530b6a1dd411d85d5025200cc7a04137823e04dc077809902760a540a7d55b275e00341aa835305de0ac418485eb0a0619fa09dc4e1026f06b409b828f093e053a09bc28f052a047c18f81ad0446112c09d8229014606740d9861101921b741b0813703b222443c9840907161cdc0bb82171d0223920cec1ad023e098c30c921d060a003404c918724c607441b8819c827708a404c80a3010a339c1ff8bcb23e6034c1888caf027610720d6c295035900ce019823d06c900ce8378033212506b608f835506a600340d694a705620bbc02382630ac2186a0d6c1ad045202640648625212d06b608f800d01321bc48c39263088e07440e9955b06a60d543058613047e388c22081ad033b067488c423f861217ac28188be823f08fc14a828f0396111c028857707e21e9c08f913287e32c3408fc0ef023e24b211fc23f19e2001a11fc28f00a20fcc309861903964b7c1f8801b1a4608fc00343f381de001a1f8c18f05ae40ec8779331080a08a21eec58107ba24320a5c90d08fe1602047c1e1011e052a1e8cacd00de133a1e5ccdb1a3204aa1e0c1cb1f29063e0c78f3a877b0f9c69c834906472dfc4c0423b801a231a104c8f70cb5071e36b864707a21f6c4c840f58e56107a029cabb00a60c8c60b84c7150a1aa2029c323182e131c60683bd090608ec60a8c0b00f2140c6088c130d521b7c32380530a1e2aec60d8c0f0cce02d4104952480a7303c5a68c0d06460ef411d8c0b182e131c2418c1500f230442818c1309221aa40bd81f10c8e2aec8d6815707a2071c3f186ad0e62)) (q (ReplayFast.packedGroup 6 0x2240b286a8819f022400086a90046502c3fc881d0c4101b603680ce81671924198866081131aa40c9802302ba022410782eb27fa03d43fb408980461aa40c981ff0112144462a80ee81130cec0ae40058922001203fc0870635008e563833b09320534000802300a62b1c373806f03f1008e0a6849900022b1c1458bb501a24adc38e88210c421aa2008c361031d0026151818e80031aa40118009094e000428584cf09a2124c0e3850301c5002601180010a16133c268800909aa143400880870115002601180010a16133c268850d23e60b94029947b092500163ed87e508dd0006011849905361b7c268807f01c600041e483d707aa00242678005094e191c24884ad0fae20c42d6400584ce0a6c1f380052756188c2478333095a1f4c44340098792134424c8511054e4ff40bd81f50fea1cd4059800902f6497c249400983ea066c2594001804602240008511099d0006000802309a2126403f80e304ce0a6c19981c7110e18f425387f7096a0f9c3ea93ed0f090006073841b01120654011807f01c612642688295026a146427f86df0206144431c84cf0cce067c30185bf0b7a00247478f9f021e4c0c0004009824a148425591fd09d21e8c3f280090fe6221a0cfc667225e1a1c25588410f1213a2081c0c90111039e04481351129022601184d1093201fc07181350dbe0a9c9fe817b03ea1fcc3fa87e50e6a022420d844d014602ce2aa819e811305ec24c82670536213c27584a7091e0f9c3c2833304f2518c25a407f804612642688267026a10ac03f844d0a12141c26783831cd21afc073407f8536099c21580eb07d212641e483d707aa14242dc82a7091e4ff43fb87d50959008e36f848300460a6c133808908560fa4075807f07ae0f5428485b90a0e173c0598c4e80ff04d4133842b089a028c2848507054e313c0f8807f180a39a435f80b38166022a044c0230906099c14d824b2a862ed42f2839b188a1b7c56380890a22313c333824511fa2fdc324810327b1091601184830536092c563826707ce544c32b816319862fd418f831d044601bc430875904890226011848304962b1c133829b2a862ed406883e7188a0a9c0f8817b01660224a89865702c6330c5fa831f063a088c037841f0eaa0912044c8fd01122fda125c0230906311461f8c350922191c36f865b10621f849a8833280470db4286850306ca142c011824b066d0dbe41585c0866f2b141508a8b1586443c566424b8dde2d54621824b1879008e28681fd074a140c1b2850b0dbe30ec19b8ac118622d4c6198023121d0db6281836500a61434043836d15de4b04618436d8a160db41b78c4916ae04b4045436f8a160dbc9608c4286df022c09681c716a90db6285823115990d96285847b06c654d4617842100a614345a88c2728f62afa1b1c079043508c6043808b0aaa1a0436f920305160c7c34d839b0bca375411884210a060d8c54592c116a90d8e0968ac3139a2b1218dc2eb011603ba128c1e302020c6a008c01104a10086421920304d60084145835286c3105c003435d82720abc0e28aa486b70d1c536432f81260cbc0e84359852e0cbc12e42bda67e0af21a6c4f326ca128c2ac8e3e868b20b40d9419d80de0672199cac70926120c0ae432981d200da18bc3cf00e233246bf8d0a862709b401b41f983f20ebc3c7872b0d0a551a188c48108fa10520f2d33f006d004600881e484f3004413c400f8022003a0acc01102b1002e008800a846f004411b4071802201c2187c01108890c16008852285eb004423942ed802218d2175c01111cd0b6600882ec85a300441c342cd802218aa15ac0110bfd00ae008802a855300442f342a78022174214dc0110b8d0a5600885c28527004424b428f802216aa139c0110ab909c6008857884cf00442ba42618022204a11fc0110ad908ee0088c76846b00446034233802250fa114c0110a71087e008924e843b00442ca421b8022166a10bc01109e9083e0088b5a83d3004457241e18022327a0ecc0111565074e0088b0e83a3004459941b3802231ea0d6c0111659068e0088bda833b00441d0419980220e520c9c01106f9062e0088b8082bb0044564414f8022337a0a6c0111895052e0088cd882770044592413980222b6209bc0111539047e0088cd4823b00445f441118022087a086c011043903be0088c5281bf004469f40d580222f9205ec011165502c60088bbc814b00446a2409f8022351a049c01118fd023e0088af6810b0044667407780222eaa02fc011166901760088ce0807b00445f540398022353201bc011053500ce06881f7022100b60088316803b00445be401b876e0464219401985a20112008c2950022163c2c8803906aa175c06f80190a6e07440b0800d06a60a3c28186f1079a0b2404e80370c02184c00d811f00ee0bbc74e8c7504c24b7c2cf8139003a00b41b28d591e8100b601b85fc803b00cc018802d1ef9006e00880390bae037c00c858f0b220d5429b81d102c200cc2fb8630803300442c78591007200341aa83cd0bae037c1a98033007a00640ee810102c222b462680110b1e16441e680370066175c2268513080e14046238198803300e4008858f0b2200341aa83cd007a00dc107801d0066175c0f6801905be15a402e844c803300e4008858f0b2200341aa83cd013a0d4c01b81832836) (ReplayFast.packedGroup 6 0x480c421828b063e0abc19683990c9217940a140838156038427c80530846199c10b86d900a209a40bd859d135e000404184850516009419682af0736179404482968107014c21180ab01c2199c02882690b3a0e146204053815603840288269042e142c16e860f052e008c9fe80010fee1fe4415881d01660abc1a480250106121403d83f9229e10d402982c0815701441348507084602ec000838d015502ee05d832d042e03140658843052e0abc42888270165032e09a80cb0a0e108c02882690526056421580eb07d2033c1c284850322300c34687291cd2058454783d507dd033e16e805104d2141c211860f052e46ec62087f70d4e0dba062c5070846014413480bb04164b6c3c591e1018a1214601868d0492033a062c50708460144134820b25b6031414b40cb842e141c21180bb065a014413480cb05ba03a400080ed041607cc1c583be81db085c14b88430c42205c15740e981760cb410b82970c420cf440d40cb842e141c211805104d24eec3fb87f9105620740658001049a0a5a065c0bb0a0e108c10b805104d2032c242867d03220ddc12493bb0fe6478434680cf855e085c19685e5044a09d2065d3bb0fea20543348385241d02ee05d8507084502ee05d850305b903163c6881500a20a6413440bb8a4e02ec964829281770144134839d0516082a028c0510002143416e8297004613e2041c21705161e6c196405180a2144421140518a1a01442888423042e0a5c36f850905160384196866707361794041884324060abc18f81be8107085c36f82dd021e0bfc32486470526056415782c10692014e1f38cc280a30144105924505b9014610b850d05ba18440288293086a178c959405184160dfc2428389000200dc2b580ec805303a4319854e80471b84028802303fe4a0a011c0230582014401486e1067a048441887e10b92142407040518052008c3fb882b00a6014416086470a2217042114053804604ec19e8e6c80a300a4293802309b60b2424185110c72451a014c02300a609a42ce81371532120c19e93c28047014c293802900a209a409b852f0fee1fcc41587b700462a3432b81630f0a46541ed84e108b6532c54a40518a220142014c0510a2201440148053059209a409b852f01761fdc8b5882b00462a34041919f01964672041c135167a4bd412793490d35014601480530592020c06287ff0f2a0144550813726ba45ac14588c480a3014406785092981033e04180c50fee20ac164863900520114167865e81970c7c32f408380a20b2431c8029024a108c04187f5102a032c029850904d1032e10b94c101c20b4c9a240838846014c134821700a2123c1648639005204948dd81b90a12530407082d325164b3c9a240518052049402986e10a4e020c0288327015a20c43fd80c5084609a428a93db0a521214308829302b2217c1f384412ae903160ff852f2376017a028c2af027202ec0288ad081071e148ca840b09c100a604180290b5214b43fb87f30ffe1f5441587b70f2a12bc011848f018a032c211935d0415032e29380cb26ba2b44047865702c61e148ca83db09c2116ca658aec8197017c0658adc818b00a404180c5019e017c05d8afa819f020c01480c50a4e136c16486390b5214b43ff879526ba023c2419146818b0b24211820b0a9650b2014c2c9010618e40de80870a4e033c01484db058214240708c59034d00a604180cf08460b2431c81bd010e1b8406282af064a145432480ad27b6121441381bb0eee0c0414e8351005103161648087040a21bc2938163018a14a44d387f7090a1f5429284af091e46543c2828b09c20f9c03040c582c6195c70580870a4e04d414981592a860f9ca6581490b9e031422683b902a20a92067c1ff0a5a1fdc415802301de04e404187d5095e123c1648639037a21bc0438527019e0a2c07a40cf81de07fc067813a81eb465432b81630f0a138444e94cb00c1014697a805081df03bc24181ff0a5a1fdc3fc881d10560932077c1ff0a5a1fdc3ea84af091e20ac01187f30f6e020c2938add01962c9c067c33d0629032e8ca865702c61e1427094cb0a7902ee19c82008107014c28881372a7e09a203fc511010d014e16481950266021c0e581bc80a30a2c5524023864e02b2000c0510046142c000850d00fd014608180230a16020c03f802300a2014c35482310046142c028805323e618e41e8836881072b0404186a9019e307c0388347074d020e067802300a2014c354842118624b04038405181de00041da80230a1618e40a68083175a1aa402880f50f1e1cac07780010206032c37780bb228e13545aa40cb8046142c06780ef000203d409a8793020630ec5a980cb0a06473c61980a309fa1a5a0a6c103010e020c35480ef0002033c5d681c9041a059c0ab80510046142c7fd84d50116310a07ac0ef123a020a077c0230206083c28580ef010603d435440838d5205740a68051019e07f4011850b0002066c6218079010630ba0cdc0230a16040c06782a109ee140c562414d8c8e040c011850b029a03bc107896328dd064e32393d8829b033c4b1854d000235b2041c5e30105040e286802281eb51ec03840e7891e4652028c96300a20e941aa40cf8046142c267850d0211022632485848047008c067805301120004496884c81c7049c38740cf8516033c22a8aa30046))) (q (q (ReplayFast.packedGroup 6 0xc6203ac21b00fe01d404380a70816072c22184db00ce31d4aa994f70f0a03c415c40a78b0604040d881ab113a136c0b1853a810f086c03a80370142072c05993b1103101d604d817c80c3247c03a808700c2227426184da80c3138404381b510de04d403a949f00c2023e13f826a80eb021c03a88ed00ea0d4428680c9006e21bc1d9821b014209ac70584db02c61e140478e23054a073c91c867d2629023e03a80c904bd01d610d807500ff0114176407580fe021c0008075006e081431c915304c2379c20681850812230a03ac00100fe0a2c0018075039643ea03ac001267e0cd40e58271071243a2039c07300ea0142042c3fd04350116205933f0822028402284d50a160a2c00182f5010a01c46a4861529560c5c3c7879310561e2422685030a1a106c0658c650d2e048468e40858516102c99f82350822081c05080450006135420b850b089a115c281850d069a07cc74e80dd042a16041c880c0808b081c064828b03e6135420b850b018e02e4131800305ea02140928087288e05140c4831f075e1e3c4158045014e04a4047853505b2048414483a2814f000c2bd82890971023e14580c70172098c0428045046a09840a28353010e511c0c494e3024a000c281828b03e6142c17a831f075e1e4c39b80a309aa19fc29981a511c210fc30f864127ba030456a8076810b105c02988b306aa0d4c2b082ef0566039448a840b00d101b606480ea80c7000c19a8001106a018c09f814100da06a405b81af0c660f1419481ec80db000c19a800100c620d401b8141027e039444e83c504b218c2031c003066a000441a831f005e503c2888dfd00a5013ea208290808b102c0f2402f82b6057c31989be8007000c0228af50006011466d81df009e00bc10d92c100c603b46664045809e00bc372808503f650343fb87f91056207402283471ac90116017804f010a07eca0687f90e361fdc395897112ea04ac663806d00de4adc07d81c9019a09bc022816c810b013c57c953f00a1018e0ef8af5150a32da02ec063043d013e001814f029600bc0cc81ff0476029c047402f805e013c0c58003029e08cc0a5819900ba023c03791b500e10176017801c809f000c017814f0552086c00e8003029606640ff851100ba46ec3fb882b0326013c042402f819e02d4241812b00060aa410d861100a231540838507005e36a429686a70c8e19243f9851104060a343f2828707ce1e142478bfa819f02d42418580816b000c0ef8cdb0552086c57a92c1199a013eaa180368093390c01b4045825e038a001c21b00060664047806f060a140c285807100ba047c333810309aa19ec28691950316123c09687d0800b191c084899080070114001850300f2113c0778005025603bc001844f00f2140c022800515f201240778003089e01e42818045000a01bc66b804501de000c22780790a060014333804e809303bc001844f00f2140c0228cd1000b1b64024800512be2bc466581f700de0d1c430866702ea20c4414812f024e1cbc38e8789102a05ccaa681c90382054c07c816909dd001636c86472582196c5798005104d0126101802f038e0142022c3ab198e2bbc001807901e9000e00183ab1962331c5428aee8007000c26a80ef008a01246598cd1150a2bc2024c0490a06335c57c866700de013e306850d1705012636c92c10c8e2bb432d847b019d011600184d501de1b642138203025601442c085e30c8e055c05a89b3005e1414143400380060114659842719764b045764045808a000c28680ef08f60a1c1d5812b04061b64323865b10621e249528503005d011614883c90006011404b8418808b49bc214908a800704d428680ef0db20ff4001850319ae04ac65d8b830cce07c423d80d302f60a443dc83c90836113466380a3135e196497c83db06421062001c0ef0db2000c281802f01fa32d2001c50d01de000c5bd804518be32c4a3a8aec808b000c077850d16f605ec8ca848f25161f9441c84e3138a0a644ff8c828007178c077866709c604d428686d90a1603f4272828709b2039c0eb85bf0b7a043c3f487eb0fde1f943c487e70faa1eec39c8783107201241468c47232a0f6c00186430c8a151440187710eba0114027841b1b1a117497480d704a60d9c4b48488809f0a1c0bd844d01460eaca708050808b123c33384e30792341c1d594c1053226f425882190089000e2f1804f00060e5c22889ff0911043e286828701de199c36c94d7091e46541468549037d039e3338821103a1e240e694d701ce0a3207ec1350a1a11ec069829113560b141e488210836113438e80a303e603f2084c4910fb61f9425b884f07b6106c23340ef8a16338c2858afb01de01e408441038332053c1828102807f00fc029410980ba041c5428cbc8207066400e808f00ba0214037889281eb4b0465f40ef95f6041c9608cd281db0f9c15e40eb903200da074c3b30585022e00080870266022a070c1f103de0142067c2db105d032e5cf8a9707be01c49608b98818b123caba40bb86b62dda059c2e922a60002055c311013e11fc0884099a40206ca044c05307660ec400a80990001020e177800080a70b5c178800080a3014c02884230a160b7414b80530596082a028c05104d2082c1c580ab01c207cc232405381560384028821709f2014c21186d90cce020c16e82970212) (ReplayFast.packedGroup 6 0x2b409c405b9cc624cc1118d390271012e02486e10a621fdc415813b0c8e196a00ec01500be01fc293830f05260224002801d0096016c011807080b700041a48036809704e41a88027044a0b2480a92f9213d007602f807f00a2149c1498159011201c4003801d0056012ca898025027607a48a7805b017a142409b405f80fe149c187829302b202243708005002a017c03884db004601940158139243a26c411292f92111017e03f8089006e0c7c02480710046000462a834900be04e428886490c11022600285e500924acc241805100ff1b840248861106201ee3fd928280f30324009885e80e7092412b92010009013e1458004807b0d240004035807a00d4046818e806b00f41458005009600d401280d1046e07c402780730bca01e4597851f1936019409481791a760e140ab84130152141c1af8d430c1a0b4203cc0730bca00941cd86df068e2b8c0328b230c8e01e4283851d166101e636f85e5165219e458c4073813e0d1c0d6404f806a009411b8483009e0d1c0f4805b00cb4f841f3832280b7120c09d84c900be141c05e914f05f9013e01a8025046e07440f0806f02520e1401c8507077a029416880df0cd6183201ec13506c201f411b8035007a012e000833b067a07442418b2e807b0a2c135802505f237d4a4a855122fa07543268250806b00ac24180ba800b00f40028ab500de00d45f380050a162fb401b8085179214342818b470096259201ac005156a00f40278bed0a222d1c0378005006a0472027c135007a001408e8483156a01bc2978e1f0c961fcc05181c3179e1f94027841b08564b445f1404b97c61084333860d17b900f61958005806e0014039803d05f6142c02d804b00de0fac281896508ee10840e3833e8097001401e82fb0a16016c01b80650dbe01cc55385030a1a259455784210096199c556864704120b9a01ec005007a54fc032403d800a00f4024806500fe014201ec0050436012403286df0a22012c01e8051068e01ec21b850708ee494c0bd8da90fe61a9c32387e50fe20cfc276841b07ce031201ec681000a0194241807300924acc30385e1030e0a42002c21b00f21b7c0028037007a2ac41a3801101120d24000821112c902260448ab0807b01e4a9f80790dbe00dc028834710d2004401e8458810f0d6c1a3833106b901e60ec821b000a03543708347002200dc43480b1007b0d24000825512c9001601b850b011e0014000833d007a04340ec81f7231e068c210821a807b086c002803d0a1a021c544846925822a145a280791681021e0458964807b142c01e40058a16001401ec03d08a62adc9608a8517be0d8c5e84005806e480c1a4850d063e142c047808703b201445528a8907321924070928f155202142818aa708422abc4b28aad0cce050c2ef8004810f00dc90183490a1a0c7c285808f12ca05d40968086811f1b7c36b803c810f2cec0438468811311245dd808783ee500203fc34702ca315422940618002265c030805280cb043403781d880b7114c0378ab6809711a40378a88809307fc0fd8050806b09bc4b240178092098c01a8049026a08d400a804b002e0a2c0318006802f050401b897b1d96081435b8065002e1132025c0150b0e1062024c135036a09aa01ac00103d6265a00dcaf9153e2cdc3bf8ae6802b01240258571046a00d410f801504361044003801b23e600dc02d85671069006e10d8411002a001c1e4801b046e0a4200dc5710092086c20381cb009610e400d40498396014c00ac00d0436104409a857100fe021c02483b1076609ac01a821d046a15fc00a915d167a46e4382808e802b022400a8b3d2372023e1b9800080930d54047821b006e021c006857126de087c01a821d04c20d4c02d804905de046c15981830aad023e01b807f026a023a043c00d0436104409a807f010e09ac048800f05924dbc21c950320ce3e9c05791408123021c03f821b082204d4135800f05be012c2b891f3006e096410e85611225021e03f813504d60a04000821b0822003424d407f8436101c208936f0cd901d60388d2d25ea0f3a015c32f068e0cc409c402192ca34ac4d88c708027086c04d80610886028403a82df002605040da850d089a136c053855f051609ac6fa876f167218b4117816e8027086c0098045006e01d413084d5244e026c2218c7525be149c74e823500c20b7c20580a103960ff416480870696008422b8357089e024403f88f1059200ac47882c920a6466c3a687c3090e03dc7c78f9b0ebe3e5a048c34b11e204a40488f011e4a1d7c7a54091a5f23c3a043c0610026086c022807504c21354913809b088631d496f80bf05be102c05081cb07fa0b24131844105aa0244227807f010e04a405a92f9055902d67a28f131e4216947a34087810e24fc4cd408791e200ae97c881f0f321bec45e401380ea31d474e80bf046a098403082df0436102c050844309b6021c2af80b50056004c1fa81130c461b0456784a9016d00ae221821b014201d4130806105be102c26d80870abe0ecc05a8e2318ea3a7405f9197005615fc2be862907b21cf2015c0a1089a136c11a840b043a02dc06084c5019a0a2c01540cd88da176415d40c189a607b436484fb17dd02de0ee81e309a61b041ba82f8816b0464a63830a810f31d405f82610b9622dc2c184d3020204641a7407f831a)) (q (ReplayFast.packedGroup 6 0xbf403880230842318c0034023819623440528093044a0f1a00dc6d9028d003e000800d007a09841d8800f0023032403f400f802a00040278019063e00340128083007a003c13191f305fa220400d823f0021006e4bf801111a20b4402f80930046023a007c0150002013c00c800d004a00f48f98009173631c411280a480030274189800f002a0004064865100ae08d405080eb0f5a0d4c02a80ab078a05bc3ef400f8f5a0c4c000800d00ca003c04a80450abd003e001831f044601740f9801b2a2e0102000c015004e0a7c00680a106260004205806d0f5a0d4c0418067005e00a40348633005a2452000c7ad001a009c00a803f00060c4c0508511063e01b41a9800100e21854a55878f0ea6012c007884500de0f3c1bf83a8805b015c13540278f5a000c006831f002a0c4c0138045081601dc54d82730f1e1d4c020804b007608fc01a4027802a0034001831f007e07cc1a9808500e252ac3c787530096003c2d3806f01e5007e164802c800b0b240134001800a007c000401984da0064000402184da00ca003c26d000e0082022c045000900261368008801709b4005402384da008a00ec2c9003900a60008029000902c640c8004815f09b410940ad84da118a055c62d000102a69398000814f09b416640a5800e1de204fc2c91075026e13682b4812b001c8334093800e251a048c26d1619023e13685fa811b0b2433b408b84da17a2044c26d051d021e15b8000810b506c0004081a9fe000203fc181000101ee1368ce880f30b246f34077a67e0012033c2b30001019616f800080c3001c80c405f800e405202dc0072059015e12c800480ab05040004051800e40aa025c007048d01260039038808f001c80d4041800e090a01cc007207500de12b8004806b213428f8d6d033a06b2018c335000500960038024805b0e043d9402785ee0a0c14280e8804b00ec80c401f8562095c00f861a8023001c82e400fa08a001e09a8007004a0c7c00780c7019202e410d83fd000e005400882c925f2003417788f10096088c02e80190516000c17a835303e60bcc1168891012a245401885fd023226a200cc1db006d004600780c9000e0044000800d003203fc11c823d0776426c2c181011251003e003802504360ff401382c925f209ac00a800f002200344a740278002001c008826b001a08d400c80ff047208f41dd909b0b0620645dc893112f6464a012c1cb0165006600c8007802a001a00dc2f5075d005e1a083430035001e00380010396009410d8261004e09f4016804100a6005c11081150c61009e003802511da00e2003c1cb000e0b2416f8025010a009c14588b2804f004497c894e800f009402381cb05e2001c10d801704c20afc12b8034800f009400880470516072c17882b10436005c003805d1919001e0018011004e090400340478396004c1784027825220140c74025804e009409a8047022e0a041cf4047804a00dc17b8027000200440e5842f0455009e01282e105be0b240088037010a0d2417b8049008e030c0259331004e2a02025c011129d012601282c905c20b7c042803705ee004401f93311255011e012813505c20b7c01b834905ee086c1d98011008e2a04091887f1102129434180550bda46e41318421057616c2023c02505920b84042803705ee0044998894e804f220431784a5097e12ec1318a8f036e01a2012c025004e004c00b821a8083081c030402583960184012921d007300440be4025806e009c0128039008e538a01cc037043608d474e82f8806b019c31840278396014a008c015013600d42e69107002204d401382c9006a072c178809d074a079c47882ef0ade316c3a5878704c20b1c1ab838f0b763e7a01ac0270592185c1fe92f8804f151c00ec5cd0002072c382401183960aac02b802700d6185c008809d0762105c02080c9003a00043888704803b009c035861700220274064828b0556015c1d883fd05924be4492801c80670974011837a803b01ac00881e7013a105c8f980050082189c0bb82ab05de0a742208291114a08a4149801d020a00d40198344806b0dec06d843a805700ac1458005010e2ddc0e28358804f0c7c0e58617082e014c00b80668013008c01b800500124bd40138527026a11341328df5063e04d40068b3d0bf20d2400080350936097c382403580f2089a013c2650092001400485e50dca092413a807b0ed1002e004805109064c8c0024009804607440118111000a034401b800900460e6c02480df02ae086c005831f067600ac01281e1004e01dc28880390a120294443817f0c7d009e068839b0092149c0bc80810e2a065c0d080a30069002e004802301be055c00280d100de04d402481730e4e1cb439591e10e361fdc0d080a304d64a0c12486a304ed0026004804b004600140248111032e1c6c3fc852a8013012c01180050a4e08a40558111001601bc00495130056024c0aa83028013012c01185270156002c11480050012016c01b4009882e0444037802b0126009c004822502aa0d4400a82c9128e4be4789405b8a4e02ac0058071022201bc11483e7077a1e14000833b091e04c41718baf02e200e434f87270a0e14443f280a517f601da025c1d10047001402486e10112007429887f70fe61ffc41591e10f2a086c03f8d410006012c03880230002016c0e983bd0056) (q (ReplayFast.packedGroup 4 0x72c00080a100ba000c18980b301620a740648039106a02a400b40098396001e0008052800b00040e580b3002a02841fe800300620984189804900a2016c03c8389114200dc8b185a3008d000600282350002105c8f9806b001a0c7c00a80a1000e0494497804f0b0e01f4046804b007a1d5c3a8800b0e5e1c748f0810502d6055401080d9014609ac00482f900e606ca003c005003a00141308001082e47cc035800d063e028401e8083009615bc14e8751058e47843bb800704c6032465c400780020014027841723e60c7c00a80a104d60024124827b01320082002c0050026001a005c00b12720182003c00d012900160008261046a0ec41d9804f001a001c11c813d060e0c2400780c90022102c0038001001a08e4002813d009e0ecc1d8823504c20c1c184800f04c6027c12d8015004a0bf426d80cb00de142c08583ce8023001c0068704801f0054050826b009a007c05780ad0b660dac04d83d2800f000413083b1001a00f400880151ac2003c2058001009e006418f800d004a020c01e80a10046028c13180b905fa2204038801b09b6022411784d30d82132c043807518c6029c00381791da9006e038850b09aa234404983cf07860f1c00d83a280470054000804f00320c7c0068025010600f41d980a104d61134004808b0d3a) (ReplayFast.packedGroup 2 0x86c0008003000a01ac1b0841723e6013c015856f0396014c021892700b201ec2ed8237012d00160e580070026000c0278001002a024464640038396000400183610062018c00280430101001620b8015007e3522001c003000a0022001c00b0396000401c800300c620d4186834110f60d0c05492468017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31122 : (runProg 6 (evenMask 217) (s31122,get4 s31122 0) p31122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h58 h76 h82 h84 h86 h88 h94 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7165 u44 44),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4799,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1822,Z5522,Z1822,Z1822⟩,⟨Z2859,(R Z6267 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z190 u84 84),Z4034,Z7326,(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),Z4900,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2049,Z5653,Z2049,Z2049⟩,⟨Z3177,Z6538,Z3177,Z3177⟩⟩,⟨⟨(R Z379 u24 24),(R Z4364 u124 124),(R Z7688 u94 94),(R Z379 u24 24)⟩,⟨Z1364,(R Z5017 u76 76),Z1364,Z1364⟩,⟨Z2347,Z5787,Z2347,Z2347⟩,⟨Z3324,(R Z6754 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),(R Z4584 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,Z5145,Z1506,Z1506⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6050,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3595,Z6917,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R (R Z7197 u44 44) u82 82),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),Z4818,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1892 u38 38),Z5547,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),Z6328,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,(R Z4092 u76 76),Z7360,Z244⟩,⟨Z1241,(R Z4920 u76 76),Z1241,Z1241⟩,⟨(R Z2130 u106 106),Z5706,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3233 63),(R Z6603 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4444 u106 106),(R Z7747 u58 58),(R u65 Z450 65)⟩,⟨Z1395,(R Z5042 u76 76),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,Z6783,Z3417,Z3417⟩⟩,⟨⟨(R Z694 u46 46),(R Z4672 u106 106),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6106,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7008 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R (R Z7240 u82 82) u94 94),(R u65 Z62 65)⟩,⟨(R u20 Z984 20),Z4849,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5575 u124 124),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4140,(R Z7452 u58 58),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1283,(R (R Z4972 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2223,(R Z5733 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3253 127),(R Z6655 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z502,Z4494,(R (R Z7811 u44 44) u58 58),Z502⟩,⟨(R u20 Z1411 20),Z5094,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2515 49),Z5863,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z6837 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z731 15),Z4718,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6167 u58 58),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3691,(R Z7081 u58 58),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R (R Z7278 u44 44) u82 82),(R u65 Z127 65)⟩,⟨Z1075,(R Z4876 u106 106),Z1075,Z1075⟩,⟨Z2016,(R Z5601 u106 106),Z2016,Z2016⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6474 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4186,(R (R Z7626 u44 44) u58 58),(R u79 Z334 79)⟩,⟨Z1318,(R (R Z4995 u76 76) u106 106),Z1318,Z1318⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5751,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3270 63),(R Z6714 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4530,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,Z5115,Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z5990,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,(R Z6876 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4744 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,Z5499,Z1788,Z1788⟩,⟨(R u63 Z2808 63),(R Z6212 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3722,(R (R Z7123 u44 44) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R Z7175 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),Z4805,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1848,Z5531,Z1848,Z1848⟩,⟨(R Z2883 u24 24),(R Z6276 u44 44),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z194,(R Z4044 u124 124),Z7333,Z194⟩,⟨Z1181,(R Z4906 u76 76),Z1181,Z1181⟩,⟨(R Z2053 u38 38),Z5660,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3200 u46 46) u58 58),(R Z6551 u44 44),(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩⟩,⟨⟨(R Z401 u104 104),Z4400,(R (R Z7696 u58 58) u94 94),(R Z401 u104 104)⟩,⟨Z1371,(R (R Z5029 u76 76) u106 106),Z1371,Z1371⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5820 u106 106),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3359,(R Z6758 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5150 u106 106),Z1513,Z1513⟩,⟨(R u113 Z2634 113),Z6070,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,Z6924,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R (R Z7226 u58 58) u82 82),(R u65 Z32 65)⟩,⟨Z934,Z4822,Z934,Z934⟩,⟨Z1897,Z5562,Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z6346 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4104 u76 76),Z7375,(R Z268 u22 22)⟩,⟨Z1257,(R Z4958 u76 76),Z1257,Z1257⟩,⟨Z2135,Z5712,Z2135,Z2135⟩,⟨(R u63 Z3238 63),(R Z6612 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z465,Z4454,(R Z7758 u58 58),Z465⟩,⟨(R u20 Z1399 20),(R Z5047 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z5847 u106 106),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3433,(R Z6813 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z702,(R Z4688 u124 124),Z702,Z702⟩,⟨(R Z1628 u24 24),Z5189,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2731 113),Z6118,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3645,(R Z7037 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R (R (R Z7247 u58 58) u82 82) u94 94),(R u65 Z68 65)⟩,⟨Z1023,Z4854,Z1023,Z1023⟩,⟨(R u102 Z1969 102),Z5580,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3025 63),Z6442,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4158,(R Z7481 u44 44),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1288,(R Z4976 u76 76),Z1288,Z1288⟩,⟨Z2230,(R Z5737 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R Z6669 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4502,(R (R Z7832 u58 58) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1421,Z5102,Z1421,Z1421⟩,⟨(R u113 Z2526 113),Z5870,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R Z6841 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),Z4726,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5471 u124 124),Z1712,Z1712⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6182 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3699,(R Z7107 u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z139,Z3998,(R (R Z7292 u58 58) u82 82),Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4883 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5615 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3128 63),(R Z6495 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4322,(R (R Z7642 u58 58) u94 94),(R u79 Z343 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5001 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2316 u46 46),(R Z5769 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3274 63),(R Z6730 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z579,Z4538,Z579,Z579⟩,⟨Z1490,Z5126,Z1490,Z1490⟩,⟨(R u49 Z2548 49),(R Z6002 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,Z6885,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z754 79),(R Z4748 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,(R Z5506 u124 124),Z1797,Z1797⟩,⟨(R u63 Z2824 63),(R (R Z6230 u58 58) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3737,(R Z7130 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z7180 u82 82),(R u65 Z20 65)⟩,⟨Z811,Z4809,Z811,Z811⟩,⟨(R u116 Z1858 116),Z5536,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u88 Z2889 88),(R Z6292 u58 58),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4052 u76 76),(R Z7342 u58 58),(R u65 Z221 65)⟩,⟨(R u88 Z1217 88),(R Z4910 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2084,(R Z5689 u106 106),Z2084,Z2084⟩,⟨(R u110 Z3209 110),(R Z6566 u58 58),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4416 u124 124),(R (R (R Z7717 u58 58) u94 94) u104 104),(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5034 u76 76) u124 124),Z1381,Z1381⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5828,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3378,(R Z6768 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),(R Z4644 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u22 22),Z5166,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 Z2685 116),(R Z6082 u44 44),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3617,(R Z6970 u58 58),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7230 u82 82),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4827,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1905 102),(R Z5566 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2961,(R Z6406 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4116 u76 76) u124 124),(R Z7387 u58 58),(R (R Z273 u22 22) u38 38)⟩,⟨Z1262,(R Z4962 u76 76),Z1262,Z1262⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5725 u106 106),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u63 Z3242 63),(R Z6628 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z475,Z4466,(R Z7775 u58 58),Z475⟩,⟨(R u20 Z1403 20),(R Z5053 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2479 u44 44),(R Z5851 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3439,Z6820,Z3439,Z3439⟩⟩,⟨⟨(R u110 Z710 110),Z4700,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u88 Z1649 88),Z5419,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),Z6136,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R (R Z7046 u82 82) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R (R Z7252 u44 44) u82 82),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),Z4858,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1978,(R Z5584 u124 124),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z6450 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,(R Z7578 u94 94),(R u15 Z308 15)⟩,⟨Z1293,(R Z4980 u76 76),Z1293,Z1293⟩,⟨Z2240,(R Z5741 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3261 127),(R Z6682 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4510,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5107,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2530 113),Z5954,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3508,(R Z6851 u44 44),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z742 79),(R Z4733 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,Z5487,Z1736,Z1736⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6190 u82 82) u94 94),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3707,(R Z7111 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z159,Z4005,Z7297,Z159⟩,⟨Z1145,(R (R Z4887 u106 106) u124 124),Z1145,Z1145⟩,⟨Z2035,(R Z5634 u106 106),Z2035,Z2035⟩,⟨(R u127 Z3153 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,(R Z4344 u106 106),(R Z7655 u44 44),Z353⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5006 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2321,Z5774,Z2321,Z2321⟩,⟨(R u127 Z3298 127),Z6738,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4545 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1494 u94 94),Z5134,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6022,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3559,(R Z6896 u44 44),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z760 15),Z4754,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5510,Z1809,Z1809⟩,⟨(R u127 Z2840 127),Z6242,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,(R Z7144 u58 58),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R (R Z7187 u58 58) u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4813,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5540 u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6310,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4074 u76 76),(R Z7351 u94 94),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),(R Z4915 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2109,Z5694,Z2109,Z2109⟩,⟨(R u110 Z3217 110),(R Z6584 u44 44),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u65 Z441 65),Z4424,(R (R (R Z7726 u44 44) u58 58) u94 94),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5038 u76 76) u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,Z6777,Z3394,Z3394⟩⟩,⟨⟨Z683,(R Z4658 u106 106),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6099 u58 58),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3632,(R Z6994 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7236 u82 82),(R u1 Z42 1)⟩,⟨Z969,(R Z4836 u124 124),Z969,Z969⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5570 u106 106) u124 124),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6420,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4132,(R Z7429 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1268,(R Z4966 u76 76),Z1268,Z1268⟩,⟨(R Z2212 u44 44),Z5729,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z483,Z4482,(R Z7789 u44 44),Z483⟩,⟨Z1407,Z5088,Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z5856,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z6827,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),Z4710,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5431,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6151 u44 44),Z2750,Z2750⟩,⟨Z3682,(R Z7057 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R (R Z7267 u44 44) u82 82),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),Z4863,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2001,(R Z5596 u124 124),Z2001,Z2001⟩,⟨(R Z3068 u124 124),Z6462,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z317 15),Z4178,(R Z7604 u58 58),(R u15 Z317 15)⟩,⟨Z1300,(R Z4988 u76 76),Z1300,Z1300⟩,⟨(R (R Z2290 u76 76) u106 106),Z5747,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3266 63),(R (R Z6688 u44 44) u58 58),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4526 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z5111,Z1452,Z1452⟩,⟨(R u113 Z2534 113),Z5966,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3515,(R (R Z6864 u44 44) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z746 79),(R Z4739 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1762 u106 106),(R (R Z5492 u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2797 86),(R Z6202 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3715,(R Z7118 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z174,Z4020,(R Z7321 u94 94),Z174⟩,⟨(R Z1154 u24 24),Z4894,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2039,Z5643,Z2039,Z2039⟩,⟨(R u127 Z3164 127),(R (R Z6530 u58 58) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4354,(R (R Z7672 u58 58) u104 104),(R Z374 u24 24)⟩,⟨Z1356,(R (R Z5010 u76 76) u124 124),Z1356,Z1356⟩,⟨(R u110 Z2329 110),Z5782,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3317,(R Z6749 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5138,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6030,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z6907 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z764 15),(R Z4761 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,Z5518,Z1815,Z1815⟩,⟨(R u127 Z2849 127),Z6254,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R Z7152 u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R (R Z7166 u44 44) u58 58),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4800,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1825,(R Z5525 u106 106),Z1825,Z1825⟩,⟨Z2862,Z6270,Z2862,Z2862⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4036,Z7330,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),(R Z4901 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2050,Z5655,Z2050,Z2050⟩,⟨Z3186,(R Z6543 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u88 Z385 88),Z4366,(R Z7689 u94 94),(R u88 Z385 88)⟩,⟨Z1366,(R Z5018 u76 76),Z1366,Z1366⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z5788 u124 124),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3325,(R Z6755 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z646 79),Z4585,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,(R Z5146 u124 124),Z1507,Z1507⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6054,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3596,Z6919,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R (R Z7201 u58 58) u82 82),(R u65 Z29 65)⟩,⟨Z917,(R Z4819 u106 106),Z917,Z917⟩,⟨(R Z1893 u38 38),Z5548,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6330 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R (R Z4096 u76 76) u106 106),(R Z7361 u58 58),Z247⟩,⟨Z1247,(R Z4952 u76 76),Z1247,Z1247⟩,⟨(R Z2131 u106 106),(R Z5707 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3234 63),Z6608,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4448,(R (R Z7749 u44 44) u104 104),(R u65 Z452 65)⟩,⟨(R u20 Z1396 20),(R Z5043 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R Z6788 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R Z695 u46 46),Z4676,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5178,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6107,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7015 u58 58),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z4851,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R u102 Z1960 102),Z5576,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3019 63),(R Z6430 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4142,(R Z7463 u44 44),(R u86 Z290 86)⟩,⟨Z1285,(R Z4973 u76 76),Z1285,Z1285⟩,⟨Z2224,(R Z5734 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3254 127),(R Z6656 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4496,(R (R Z7822 u58 58) u104 104),(R Z506 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5095 u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2518 49),(R Z5864 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z6838 u58 58) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),Z4720,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5452 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6168 u58 58),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3694,Z7095,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R (R Z7282 u58 58) u82 82),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4879,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2019,Z5604,Z2019,Z2019⟩,⟨(R (R (R Z3097 u44 44) u52 52) u58 58),(R Z6476 u44 44),(R (R (R Z3097 u44 44) u52 52) u58 58),(R (R (R Z3097 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u79 Z335 79),Z4188,(R Z7632 u58 58),(R u79 Z335 79)⟩,⟨Z1324,(R Z4998 u76 76),Z1324,Z1324⟩,⟨Z2295,(R Z5752 u124 124),Z2295,Z2295⟩,⟨(R u63 Z3271 63),Z6719,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4532,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,Z5116,Z1465,Z1465⟩,⟨(R u113 Z2540 113),Z5991,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R (R Z6877 u44 44) u58 58),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R Z4745 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z5501 u124 124),Z1789,Z1789⟩,⟨(R u63 Z2814 63),(R (R Z6214 u44 44) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3724,(R Z7126 u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R Z7176 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R Z4806 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 Z1852 116),Z5532,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6286,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z200 1),Z4046,(R Z7336 u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4907 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2054 u38 38),(R Z5661 u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3201 u46 46),(R Z6552 u44 44),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z406,Z4406,(R (R Z7700 u44 44) u94 94),Z406⟩,⟨Z1375,(R Z5031 u76 76),Z1375,Z1375⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z5822 u106 106),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3372,(R (R Z6759 u44 44) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z657 79),Z4632,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z5153,Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R Z6075 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,(R Z6927 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R (R Z7227 u82 82) u94 94),(R u65 Z34 65)⟩,⟨Z935,Z4823,Z935,Z935⟩,⟨(R u102 Z1899 102),Z5563,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2955 113),(R Z6348 u58 58),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4106 u76 76),(R (R Z7378 u44 44) u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1259,(R (R Z4959 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2145,Z5713,Z2145,Z2145⟩,⟨(R u63 Z3239 63),(R Z6625 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z471,Z4456,(R Z7761 u44 44),Z471⟩,⟨Z1400,(R Z5048 u76 76),Z1400,Z1400⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z5848 u106 106) u124 124),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3434,(R Z6817 u58 58),Z3434,Z3434⟩⟩,⟨⟨(R u110 Z704 110),Z4692,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1629,(R Z5190 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2732 113),Z6122,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,(R Z7041 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R Z7248 u82 82),(R u65 Z70 65)⟩,⟨Z1037,Z4855,Z1037,Z1037⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5581,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z3036 63),Z6444,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z300,Z4160,(R Z7573 u44 44),Z300⟩,⟨Z1289,(R (R Z4977 u76 76) u124 124),Z1289,Z1289⟩,⟨Z2236,Z5738,Z2236,Z2236⟩,⟨(R u127 Z3258 127),(R Z6670 u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4504,(R (R Z7836 u44 44) u58 58),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5103,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),(R Z5871 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,Z6842,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z737 15),Z4728,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1733 u38 38),Z5472,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6184 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3701,Z7108,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z4000,Z7294,Z141⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4884 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2027 u104 104),Z5628,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3140 63),(R (R Z6507 u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4326,(R Z7645 u104 104),(R u79 Z344 79)⟩,⟨(R Z1337 u94 94),(R Z5002 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2317 u46 46),(R Z5770 u106 106),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3292 127),(R Z6731 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z586,Z4540,Z586,Z586⟩,⟨Z1491,Z5127,Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z6003 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3543,Z6889,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4749 u76 76) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1798,Z5507,Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R (R Z6231 u58 58) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,(R Z7132 u44 44),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R (R Z7181 u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4810,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1859,Z5537,Z1859,Z1859⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6300,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4062 u76 76),(R Z7343 u94 94),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4911 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2102,(R Z5690 u106 106),Z2102,Z2102⟩,⟨(R u110 Z3211 110),(R Z6567 u58 58),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u65 Z434 65),Z4418,(R (R Z7718 u44 44) u94 94),(R u65 Z434 65)⟩,⟨Z1382,(R Z5035 u76 76),Z1382,Z1382⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z5830 u124 124),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3380,Z6769,Z3380,Z3380⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6084 u44 44),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3618,(R Z6977 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R (R Z7231 u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4828,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1906 102),(R Z5567 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3009,(R Z6408 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u86 Z276 86),(R Z4118 u76 76),(R Z7390 u44 44),(R u86 Z276 86)⟩,⟨Z1264,(R Z4963 u76 76),Z1264,Z1264⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5726,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u63 Z3244 63),(R Z6631 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z478,Z4468,(R (R Z7777 u44 44) u104 104),Z478⟩,⟨Z1404,(R (R Z5054 u76 76) u124 124),Z1404,Z1404⟩,⟨(R u110 Z2492 110),(R (R Z5852 u106 106) u124 124),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3451,Z6821,Z3451,Z3451⟩⟩,⟨⟨(R u110 Z712 110),(R Z4704 u124 124),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u88 Z1650 88),(R Z5424 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,(R (R Z7048 u44 44) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R (R Z7256 u58 58) u82 82),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),Z4860,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1980,Z5585,Z1980,Z1980⟩,⟨(R u127 Z3061 127),(R Z6452 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4172,(R (R Z7587 u58 58) u94 94),(R u15 Z309 15)⟩,⟨Z1294,(R Z4983 u76 76),Z1294,Z1294⟩,⟨Z2241,Z5742,Z2241,Z2241⟩,⟨(R u127 Z3263 127),(R Z6684 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4512,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5108 u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2531 113),Z5958,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,(R Z6855 u58 58),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z743 79),(R Z4736 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z5488 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z6192 u82 82) u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3708,(R Z7113 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4006,Z7299,(R u20 Z160 20)⟩,⟨(R Z1150 u24 24),(R Z4888 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2036,(R Z5635 u106 106),Z2036,Z2036⟩,⟨(R u127 Z3154 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z357,Z4348,(R Z7659 u58 58),Z357⟩,⟨Z1341,(R Z5007 u76 76),Z1341,Z1341⟩,⟨(R u110 Z2326 110),Z5775,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3299 127),(R Z6741 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4546 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1495 u94 94),Z5135,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6026 u58 58),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3560,(R Z6900 u58 58),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z761 15),Z4756,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,Z5511,Z1812,Z1812⟩,⟨(R u127 Z2841 127),Z6243,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,Z7146,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7190 u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4814,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨Z2912,Z6318,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),(R Z4076 u76 76),(R (R Z7352 u58 58) u94 94),(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4917 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,(R Z5703 u124 124),Z2121,Z2121⟩,⟨(R u110 Z3220 110),(R Z6597 u58 58),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R Z7736 u44 44),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5039 u76 76) u106 106),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5836,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z6778 u58 58),Z3395,Z3395⟩⟩,⟨⟨Z688,(R Z4660 u106 106),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6100 u58 58),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3633,Z6995,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R (R Z7237 u58 58) u82 82),(R u1 Z43 1)⟩,⟨(R u20 Z972 20),Z4838,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1956 102),(R Z5571 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6423 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z285 86),Z4134,(R Z7434 u94 94),(R u86 Z285 86)⟩,⟨Z1273,(R Z4968 u76 76),Z1273,Z1273⟩,⟨Z2217,(R Z5730 u124 124),Z2217,Z2217⟩,⟨(R u127 Z3250 127),(R Z6647 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z484,Z4484,(R (R Z7802 u58 58) u104 104),Z484⟩,⟨(R u20 Z1408 20),Z5089,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2510 49),(R Z5858 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R Z6828 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),Z4712,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6152 u44 44),Z2753,Z2753⟩,⟨Z3684,(R Z7067 u58 58),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u76 76),(R (R Z7271 u58 58) u82 82),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),Z4864,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2002,Z5597,Z2002,Z2002⟩,⟨(R (R (R Z3092 u44 44) u52 52) u58 58),(R Z6466 u104 104),(R (R (R Z3092 u44 44) u52 52) u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u15 Z320 15),Z4180,(R Z7611 u58 58),(R u15 Z320 15)⟩,⟨Z1302,(R (R Z4989 u76 76) u124 124),Z1302,Z1302⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5748 u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3267 63),(R Z6710 u58 58),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4527 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,Z5112,Z1454,Z1454⟩,⟨(R u113 Z2535 113),Z5979,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R (R Z6868 u58 58) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R Z4740 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z6206 u82 82) u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3716,(R Z7119 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z180,(R Z4024 u106 106),Z7322,Z180⟩,⟨Z1155,(R Z4896 u124 124),Z1155,Z1155⟩,⟨Z2040,Z5647,Z2040,Z2040⟩,⟨(R u127 Z3165 127),(R (R Z6531 u58 58) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4356,(R Z7677 u58 58),(R Z376 u24 24)⟩,⟨Z1357,(R Z5011 u76 76),Z1357,Z1357⟩,⟨(R u110 Z2330 110),(R Z5784 u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3318,(R Z6751 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),Z4552,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,Z5140,Z1501,Z1501⟩,⟨(R Z2619 u52 52),(R Z6034 u82 82),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3578,(R (R Z6910 u82 82) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z765 15),Z4764,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z5519 u124 124),Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6258,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R (R Z7153 u44 44) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3771,(R Z7172 u58 58),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z4802,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1831,Z5528,Z1831,Z1831⟩,⟨(R (R Z2881 u24 24) u52 52),Z6272,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4038,(R Z7331 u58 58),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),Z4902,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2051 u38 38),(R Z5656 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3192,Z6546,Z3192,Z3192⟩⟩,⟨⟨(R u88 Z391 88),Z4368,(R Z7691 u94 94),(R u88 Z391 88)⟩,⟨Z1369,(R (R Z5019 u76 76) u124 124),Z1369,Z1369⟩,⟨(R u110 Z2378 110),(R Z5818 u106 106),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3326,(R Z6756 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z647 79),Z4587,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5147,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z6058 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3598,Z6920,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7221 u82 82),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),Z4820,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1894 u38 38),(R Z5549 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6331 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R Z4098 u76 76),(R Z7365 u44 44),Z249⟩,⟨Z1248,(R Z4953 u76 76),Z1248,Z1248⟩,⟨(R Z2133 u106 106),Z5709,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3235 63),(R Z6610 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,Z4450,(R (R Z7753 u58 58) u104 104),Z459⟩,⟨Z1397,(R Z5044 u76 76),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,Z6808,Z3420,Z3420⟩⟩,⟨⟨(R Z696 u46 46),Z4680,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1606,Z5179,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6110,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7026 u58 58),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R (R (R Z7243 u44 44) u82 82) u94 94),(R u65 Z65 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4852 u106 106),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5577,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z3023 63),(R Z6431 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4146,(R (R Z7473 u58 58) u104 104),(R u102 Z291 102)⟩,⟨Z1286,(R Z4974 u76 76),Z1286,Z1286⟩,⟨Z2225,(R Z5735 u106 106),Z2225,Z2225⟩,⟨(R u127 Z3255 127),Z6666,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4498,(R (R Z7825 u44 44) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z5866 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z6839,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z733 15),(R Z4722 u124 124),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6170 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3696,(R Z7096 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R (R Z7285 u44 44) u82 82),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4881 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2022,(R Z5606 u124 124),Z2022,Z2022⟩,⟨Z3124,Z6486,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),Z4314,(R Z7633 u94 94),(R u79 Z340 79)⟩,⟨Z1330,(R Z4999 u76 76),Z1330,Z1330⟩,⟨Z2312,Z5763,Z2312,Z2312⟩,⟨(R u63 Z3272 63),Z6721,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4534,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R Z5120 u106 106),Z1470,Z1470⟩,⟨Z2541,Z5995,Z2541,Z2541⟩,⟨Z3539,(R Z6883 u58 58),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z752 79),(R Z4746 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,Z5503,Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R (R Z6216 u44 44) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R (R Z7127 u58 58) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R (R Z7177 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4807,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1853,Z5534,Z1853,Z1853⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6290 u58 58),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z201 1),Z4048,(R Z7338 u44 44),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4908 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2056 u38 38),Z5662,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z3203 u46 46) u58 58),Z6562,(R (R Z3203 u46 46) u58 58),(R (R Z3203 u46 46) u58 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4408,(R (R Z7707 u44 44) u94 94),(R u1 Z414 1)⟩,⟨Z1376,(R Z5032 u76 76),Z1376,Z1376⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5823,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3373,(R Z6762 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5155 u124 124),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z6078,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,(R Z6931 u58 58),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7228 u82 82),(R u1 Z36 1)⟩,⟨Z960,(R Z4824 u124 124),Z960,Z960⟩,⟨(R u102 Z1900 102),(R Z5564 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2956 113),Z6402,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4108 u76 76),(R (R Z7382 u58 58) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1260,(R Z4960 u76 76),Z1260,Z1260⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5715 u124 124),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u63 Z3240 63),(R Z6626 u58 58),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z472,Z4458,(R (R Z7762 u44 44) u58 58),Z472⟩,⟨Z1401,(R Z5051 u76 76),Z1401,Z1401⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5849 u106 106),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3436,(R Z6818 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u110 Z706 110),Z4694,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1630 u24 24),Z5191,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),(R Z6126 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,(R (R Z7042 u82 82) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3884,(R Z7249 u82 82),(R Z87 u82 82)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5582 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z3037 63),(R Z6446 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4164 u106 106),Z7576,(R u15 Z302 15)⟩,⟨Z1290,(R Z4978 u76 76),Z1290,Z1290⟩,⟨Z2237,Z5739,Z2237,Z2237⟩,⟨(R u127 Z3259 127),(R Z6671 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4506 u124 124),(R (R Z7848 u44 44) u58 58),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5104,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2528 113),(R Z5872 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R Z6843 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z739 15),(R Z4730 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1734 u38 38),(R Z5481 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2781,(R Z6186 u82 82),Z2781,Z2781⟩,⟨Z3703,Z7109,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4002,Z7295,(R u20 Z147 20)⟩,⟨Z1129,(R Z4885 u106 106),Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5630 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3151 127),(R Z6510 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4328,(R Z7647 u44 44),(R u79 Z346 79)⟩,⟨(R Z1338 u82 82),(R Z5004 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2318 u46 46),(R Z5771 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3293 127),Z6736,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4542,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1492,Z5128,Z1492,Z1492⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6011 u44 44),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3553,(R Z6890 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z757 79),(R Z4750 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R Z5508 u124 124),Z1799,Z1799⟩,⟨(R u127 Z2834 127),(R (R Z6232 u58 58) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R Z7136 u58 58),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7183 u44 44) u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4811 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1860 116),Z5538,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6302,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4064 u76 76),(R Z7345 u94 94),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4913 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2104,(R (R Z5691 u106 106) u124 124),Z2104,Z2104⟩,⟨Z3214,(R Z6575 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),Z4420,(R (R Z7722 u58 58) u94 94),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5036 u76 76) u106 106),Z1388,Z1388⟩,⟨Z2401,(R Z5833 u124 124),Z2401,Z2401⟩,⟨Z3392,(R Z6772 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z6094,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3619,(R Z6981 u58 58),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7232 u82 82),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z4831 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R Z5568 u106 106),Z1911,Z1911⟩,⟨(R (R Z3012 u106 106) u124 124),Z6410,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4120 u76 76),(R (R Z7391 u44 44) u58 58),(R u102 Z277 102)⟩,⟨Z1265,(R (R Z4964 u76 76) u124 124),Z1265,Z1265⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨(R u63 Z3247 63),(R (R Z6634 u44 44) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z480,Z4470,(R (R Z7781 u58 58) u104 104),Z480⟩,⟨(R u20 Z1405 20),(R Z5055 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u110 Z2493 110),Z5853,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3452,(R Z6822 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u110 Z715 110),Z4706,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1655 u94 94),Z5427,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2744 113),(R Z6143 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,(R (R Z7052 u58 58) u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3903,(R (R Z7260 u44 44) u82 82),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R Z4861 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1983,(R Z5586 u124 124),Z1983,Z1983⟩,⟨(R u127 Z3062 127),Z6454,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4174,(R Z7592 u44 44),(R u15 Z314 15)⟩,⟨Z1296,(R (R Z4984 u76 76) u106 106),Z1296,Z1296⟩,⟨Z2273,Z5744,Z2273,Z2273⟩,⟨Z3264,(R (R Z6686 u44 44) u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z518 15),Z4522,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5109,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2532 113),Z5959,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3512,(R Z6858 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z744 79),(R Z4737 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1750 102),(R Z5490 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u86 Z2794 86),(R Z6194 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3710,Z7116,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4007,Z7301,(R u20 Z161 20)⟩,⟨(R Z1151 u24 24),(R Z4892 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2037,(R (R Z5636 u106 106) u124 124),Z2037,Z2037⟩,⟨(R u127 Z3162 127),(R Z6526 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z360,Z4350,(R Z7662 u44 44),Z360⟩,⟨Z1343,(R Z5008 u76 76),Z1343,Z1343⟩,⟨(R u110 Z2327 110),Z5779,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3300 127),(R Z6743 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4547 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1496 u94 94),(R Z5136 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6027 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R Z6901 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z762 15),Z4757,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z5514 u106 106),Z1813,Z1813⟩,⟨(R u127 Z2846 127),Z6246,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7147 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7191 u82 82) u94 94),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4815,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5543,Z1885,Z1885⟩,⟨(R u49 Z2932 49),(R Z6323 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4078 u76 76),(R Z7355 u104 104),(R u65 Z238 65)⟩,⟨Z1235,(R Z4918 u76 76),Z1235,Z1235⟩,⟨Z2122,Z5704,Z2122,Z2122⟩,⟨(R Z3225 u94 94),(R Z6599 u58 58),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4428,(R Z7740 u58 58),(R u65 Z447 65)⟩,⟨Z1393,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,Z6781,Z3397,Z3397⟩⟩,⟨⟨Z692,(R Z4664 u106 106),Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R Z6102 u82 82),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3635,(R Z6996 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R (R Z7238 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R Z4842 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1957 102),Z5572,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3016 u106 106),(R Z6424 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u86 Z287 86),Z4136,(R Z7442 u94 94),(R u86 Z287 86)⟩,⟨Z1280,(R Z4969 u76 76),Z1280,Z1280⟩,⟨Z2218,Z5731,Z2218,Z2218⟩,⟨(R u127 Z3251 127),(R (R Z6651 u58 58) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z485,(R Z4488 u106 106),(R Z7807 u58 58),Z485⟩,⟨(R u20 Z1409 20),Z5090,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2511 49),Z5859,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,(R Z6831 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z728 15),(R Z4714 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,Z6162,Z2755,Z2755⟩,⟨Z3689,Z7070,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u76 76),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R Z4866 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2003,Z5598,Z2003,Z2003⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6467 u104 104),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4182 u124 124),(R (R Z7617 u58 58) u104 104),(R u79 Z328 79)⟩,⟨Z1305,(R Z4990 u76 76),Z1305,Z1305⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5749,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3268 63),(R Z6711 u58 58),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4528 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,(R Z5113 u124 124),Z1455,Z1455⟩,⟨(R u113 Z2536 113),Z5982,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,(R Z6869 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z748 79),(R Z4741 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R Z5497 u124 124),Z1786,Z1786⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6207 u82 82) u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3718,(R Z7120 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4028,Z7324,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),Z4898,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2047,(R Z5648 u124 124),Z2047,Z2047⟩,⟨(R u127 Z3166 127),(R (R Z6532 u58 58) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4358,(R Z7680 u44 44),(R Z377 u24 24)⟩,⟨Z1362,(R (R Z5014 u76 76) u106 106),Z1362,Z1362⟩,⟨(R u110 Z2331 110),Z5785,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3320,(R Z6752 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z631 15),Z4570,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1503,(R Z5141 u106 106),Z1503,Z1503⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6038,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3589,(R (R Z6912 u44 44) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z766 15),(R Z4766 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,Z5520,Z1818,Z1818⟩,⟨(R u127 Z2852 127),Z6262,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,(R (R Z7157 u58 58) u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R Z7173 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z4803,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 Z1847 116),(R Z5530 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6274 u44 44),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4042 u124 124),(R Z7332 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,(R Z4903 u124 124),Z1167,Z1167⟩,⟨(R Z2052 u38 38),Z5659,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3198 u46 46) u58 58),(R Z6550 u44 44),(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4396 u106 106),(R (R Z7692 u44 44) u94 94),(R u88 Z396 88)⟩,⟨Z1370,(R Z5020 u76 76),Z1370,Z1370⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z5819 u106 106),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3327,(R (R Z6757 u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,Z5149,Z1512,Z1512⟩,⟨(R u113 Z2633 113),Z6062,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,(R Z6921 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R (R Z7222 u44 44) u82 82),(R u65 Z31 65)⟩,⟨(R u20 Z923 20),Z4821,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1896 u38 38),(R Z5559 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z6342,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,(R Z4100 u76 76),Z7371,Z258⟩,⟨Z1256,(R Z4956 u76 76),Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R Z5710 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3237 63),(R Z6611 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z463,Z4452,(R Z7754 u44 44),Z463⟩,⟨Z1398,(R Z5046 u76 76),Z1398,Z1398⟩,⟨Z2454,(R (R Z5845 u106 106) u124 124),Z2454,Z2454⟩,⟨Z3432,Z6812,Z3432,Z3432⟩⟩,⟨⟨(R Z697 u46 46),Z4684,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1627 u24 24),(R Z5188 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2727 113),Z6112,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3644,(R (R Z7030 u44 44) u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R (R Z7246 u82 82) u94 94),(R u65 Z66 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z4853,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5579 u124 124),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z3024 63),(R Z6432 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4148,(R Z7478 u58 58),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1287,(R Z4975 u76 76),Z1287,Z1287⟩,⟨Z2229,(R (R Z5736 u106 106) u124 124),Z2229,Z2229⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4500,(R (R (R Z7826 u44 44) u58 58) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5100 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2525 113),(R Z5869 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,Z6840,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z734 15),(R Z4724 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6174 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3697,(R Z7106 u58 58),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R (R (R Z7286 u44 44) u58 58) u82 82),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),Z4882,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2024 u104 104),Z5607,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3127 63),(R Z6494 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4320,(R (R Z7638 u44 44) u94 94),(R u79 Z341 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5000 u76 76) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2313,Z5767,Z2313,Z2313⟩,⟨(R u63 Z3273 63),(R Z6726 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z567,Z4536,Z567,Z567⟩,⟨Z1471,(R Z5125 u124 124),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R Z6884 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z753 79),(R Z4747 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5504 u124 124),Z1796,Z1796⟩,⟨(R u63 Z2821 63),(R Z6226 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3735,Z7129,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7178 u82 82),(R u65 Z19 65)⟩,⟨(R Z810 u76 76),Z4808,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 Z1854 116),(R Z5535 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2886 116),(R Z6291 u58 58),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4050 u76 76),Z7341,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4909 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨Z3208,(R Z6565 u58 58),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z415 1),(R Z4414 u124 124),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1377,(R Z5033 u76 76),Z1377,Z1377⟩,⟨(R u110 Z2390 110),Z5827,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3375,(R (R Z6763 u58 58) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1521 u22 22),Z5156,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u116 Z2679 116),Z6080,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3616,Z6961,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7229 u82 82),(R u1 Z37 1)⟩,⟨Z961,Z4825,Z961,Z961⟩,⟨(R u102 Z1901 102),Z5565,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2958 113),Z6404,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4110 u76 76),(R Z7383 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨Z1261,(R Z4961 u76 76),Z1261,Z1261⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5716,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u63 Z3241 63),(R Z6627 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z474,Z4460,(R Z7768 u58 58),Z474⟩,⟨(R u20 Z1402 20),(R (R Z5052 u76 76) u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2478 u46 46),(R (R Z5850 u106 106) u124 124),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3437,Z6819,Z3437,Z3437⟩⟩,⟨⟨Z708,Z4696,Z708,Z708⟩,⟨(R Z1631 u24 24),(R Z5192 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),Z6130,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,(R Z7043 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R Z7250 u82 82) u104 104),Z88⟩,⟨(R Z1044 u22 22),(R Z4857 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R Z6448 u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4168,(R Z7577 u58 58),(R u15 Z305 15)⟩,⟨Z1291,(R Z4979 u76 76),Z1291,Z1291⟩,⟨Z2238,Z5740,Z2238,Z2238⟩,⟨(R u127 Z3260 127),(R Z6672 u58 58),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,(R Z4508 u124 124),Z512,Z512⟩,⟨(R (R Z1443 u76 76) u124 124),Z5105,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2529 113),Z5891,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z6847 u58 58),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z741 15),(R Z4732 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),(R Z5486 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u86 Z2788 86),(R Z6188 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3706,Z7110,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4004,(R Z7296 u94 94),(R u20 Z158 20)⟩,⟨Z1142,(R Z4886 u106 106),Z1142,Z1142⟩,⟨Z2029,(R Z5632 u106 106),Z2029,Z2029⟩,⟨(R u127 Z3152 127),(R Z6512 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z349,Z4340,(R Z7651 u58 58),Z349⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5005 u76 76) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2319 u46 46),(R (R Z5772 u106 106) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3294 127),(R Z6737 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4544,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1493,(R Z5131 u106 106),Z1493,Z1493⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6012 u44 44),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3557,Z6891,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z759 15),Z4753,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,Z5509,Z1808,Z1808⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3741,Z7139,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7186 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4812,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 Z1864 116),Z5539,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u88 Z2900 88),(R Z6306 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4072 u76 76),(R (R Z7348 u44 44) u94 94),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4914 u76 76) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2105,(R Z5692 u106 106),Z2105,Z2105⟩,⟨(R u110 Z3215 110),Z6580,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R (R Z7725 u44 44) u94 94),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5037 u76 76) u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5834,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R Z6774 u44 44),Z3393,Z3393⟩⟩,⟨⟨Z676,(R Z4656 u106 106),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5170 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6098 u58 58),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3620,(R Z6982 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R (R Z7233 u44 44) u82 82),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4834,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z5569 u106 106),Z1923,Z1923⟩,⟨(R Z3013 u124 124),Z6416,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u86 Z281 86),Z4130,(R Z7422 u58 58),(R u86 Z281 86)⟩,⟨Z1267,(R Z4965 u76 76),Z1267,Z1267⟩,⟨(R Z2210 u44 44),Z5728,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z482,Z4472,(R Z7786 u58 58),Z482⟩,⟨Z1406,(R (R Z5056 u76 76) u124 124),Z1406,Z1406⟩,⟨(R Z2505 u104 104),(R Z5855 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3456,(R Z6824 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R Z718 u94 94),Z4708,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1659,(R Z5429 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2745 113),(R Z6150 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7056,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R (R Z7264 u58 58) u82 82),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),Z4862,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1989,Z5587,Z1989,Z1989⟩,⟨(R u127 Z3063 127),Z6458,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4176,(R Z7596 u58 58),(R u15 Z315 15)⟩,⟨Z1299,(R Z4987 u76 76),Z1299,Z1299⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5745 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3265 63),(R (R Z6687 u44 44) u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4524,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5110,Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z5962 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3514,(R Z6862 u58 58),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z745 79),(R Z4738 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1751 102),(R Z5491 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6198 u82 82),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3713,(R Z7117 u58 58),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,Z4008,Z7305,Z163⟩,⟨(R Z1153 u24 24),Z4893,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2038,Z5638,Z2038,Z2038⟩,⟨(R u127 Z3163 127),(R (R Z6529 u58 58) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z366,Z4352,(R (R Z7668 u44 44) u104 104),Z366⟩,⟨Z1345,(R Z5009 u76 76),Z1345,Z1345⟩,⟨(R u110 Z2328 110),(R Z5781 u124 124),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3316 u124 124),(R Z6747 u58 58),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z618,(R Z4548 u124 124),Z618,Z618⟩,⟨(R Z1497 u94 94),Z5137,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,(R Z6028 u58 58),Z2594,Z2594⟩,⟨Z3572,(R Z6905 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z763 15),Z4758,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z5517,Z1814,Z1814⟩,⟨(R u127 Z2847 127),(R Z6250 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R Z7151 u58 58),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7192 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4816,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5544 u106 106),Z1886,Z1886⟩,⟨(R u113 Z2940 113),Z6326,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4080 u76 76),(R Z7357 u44 44),(R u65 Z239 65)⟩,⟨Z1236,(R (R Z4919 u76 76) u124 124),Z1236,Z1236⟩,⟨Z2125,(R Z5705 u124 124),Z2125,Z2125⟩,⟨(R u63 Z3232 63),(R Z6600 u58 58),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4440,(R Z7743 u44 44),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5041 u76 76) u106 106),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R Z6782 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4668 u106 106) u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5176 u106 106) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z6104 u82 82),Z2700,Z2700⟩,⟨Z3637,(R Z7000 u58 58),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R (R Z7239 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R u20 Z978 20),Z4848,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5573,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6426,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4138,(R Z7448 u44 44),(R u102 Z288 102)⟩,⟨Z1282,(R Z4971 u76 76),Z1282,Z1282⟩,⟨Z2219,(R Z5732 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3252 127),(R Z6654 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z491,Z4492,(R Z7810 u44 44),Z491⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨(R u49 Z2514 49),(R Z5860 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,(R (R Z6834 u44 44) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z730 15),(R Z4716 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,(R Z6166 u58 58),Z2764,Z2764⟩,⟨Z3690,(R Z7071 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R (R (R Z7277 u58 58) u82 82) u104 104),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),Z4867,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2015,Z5600,Z2015,Z2015⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6470,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4184 u124 124),Z7621,(R u79 Z331 79)⟩,⟨Z1317,(R Z4991 u76 76),Z1317,Z1317⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5750 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3269 63),(R Z6712 u58 58),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4529,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,Z5114,Z1456,Z1456⟩,⟨(R u113 Z2537 113),(R Z5986 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3522,(R Z6873 u58 58),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z749 79),(R Z4743 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1787,Z5498,Z1787,Z1787⟩,⟨Z2806,(R Z6210 u82 82),Z2806,Z2806⟩,⟨Z3719,(R (R Z7121 u94 94) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4032,(R Z7325 u104 104),(R Z189 u76 76)⟩,⟨(R u88 Z1158 88),(R Z4899 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2048,(R Z5650 u124 124),Z2048,Z2048⟩,⟨Z3175,Z6535,Z3175,Z3175⟩⟩,⟨⟨(R Z378 u24 24),Z4360,(R (R Z7681 u44 44) u58 58),(R Z378 u24 24)⟩,⟨Z1363,(R Z5016 u76 76),Z1363,Z1363⟩,⟨Z2338,(R Z5786 u124 124),Z2338,Z2338⟩,⟨Z3321,(R (R Z6753 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z634 15),Z4574,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z5144,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6042,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3591,(R (R Z6916 u58 58) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z767 15),Z4767,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨Z2855,(R Z6266 u104 104),Z2855,Z2855⟩,⟨Z3764,(R Z7162 u58 58),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31122 ok31122)
