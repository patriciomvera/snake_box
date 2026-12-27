import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34641 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 12617351228) (lf 90117)) (node (lf 1564815) (lf 1135017068199903304) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 963882476215304244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803273) (lf 90169349013516) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 58827831894059) (lf 918813493921480720) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1135043453861691456) (lf 7449731147) (lf 7449731147)) (node (lf 68727329300533) (lf 7748434233061047418900) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956873) (lf 918823944650850332) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 8855274910680699322396) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 1099000914557960212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 8117414159328276348964) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 119859854393396) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 136347495432232) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 6567779555349635563528) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 9002812842170206535722) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3293515) (lf 13288276038) (lf 1335431)) (node (lf 352291) (lf 1080977173353726030) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 837769590544482358) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498567338) (lf 8560090967907697573900) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 1400973) (lf 981863889644290064) (lf 1400973) (lf 1400973)) (node (lf 647241) (lf 8855419050058031251528) (lf 647241) (lf 647241)) (node (lf 8121147479) (lf 9932832788) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 100066497314856) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 9298059818845317169180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696388745191309338) (lf 12819251250) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067245789) (lf 8560280132286187012132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 981884785264377910) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311925) (lf 981897974504865832) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 747672312182259720) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 7305739413381651562546) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 16375513176) (lf 10000343173)) (node (lf 30239724216359) (lf 1135039058432458864) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 918836583665762362) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 9396125708) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 89619861864464) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 8043708236831480463376) (lf 16040452263) (lf 16040452263)) (node (lf 12470512451469747699730) (lf 9150566957436944203852) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 91270471270436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 138549404860456) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 9298239962830412316700) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 14093533247) (lf 8389369947) (lf 8389369947)) (node (lf 14093889000144529899582) (lf 8117369124431514189862) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 88521223348365) (lf 1116994973108994106) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222010401) (lf 7527172397661583638574) (lf 35738222010401) (lf 35738222010401)) (node (lf 7449927751) (lf 8560117987306438590472) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 134152364916786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174565) (lf 79169132494864) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625469003) (lf 1135017065582231616) (lf 59929625469003) (lf 59929625469003)) (node (lf 7718199347) (lf 6567788569145960087572) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 927827290380107804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16376283284) (lf 1044940126038065160) (lf 16376283284) (lf 16376283284)) (node (lf 9445854497302812360888) (lf 7305712384087305895972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659209) (lf 1116988376039227438) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023593) (lf 900819985864507432) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053652125) (lf 6051162634893771505672) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445859000902036996286) (lf 9002857875967457067046) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516129) (lf 136350381572160) (lf 516129) (lf 516129)) (node (lf 56630687899719) (lf 1135009369000722484) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 9002956938666584981512) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 12348751928) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3408193) (lf 8117459208518689669180) (lf 90119)) (node (lf 2214830097) (lf 963882481382768716) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1135019264605519924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 6567788564747913576460) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 1080943082922737680) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43435743043599) (lf 8855355999663247949896) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 9002812830075578630164) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 720655664502898824) (lf 963877533110681628) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286613) (lf 918820090991345692) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401673) (lf 14966620196) (lf 5973401673) (lf 5973401673)) (node (lf 16846119099) (lf 108862657576996) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 138549404860468) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 963880277192015912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 738665111585325064) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 103365502009386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3162451) (lf 115462277578826) (lf 1597579)) (node (lf 1400995) (lf 1135020368882270286) (lf 1400995) (lf 1400995)) (node (lf 127556839325832) (lf 1116992771199598646) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429788193594314408012) (lf 828739304498331660) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1155085) (lf 100066497421366) (lf 1155085) (lf 1155085)) (node (lf 103365502861452) (lf 7527172381168909221904) (lf 103365502861452) (lf 103365502861452)) (node (lf 630857) (lf 9298239987019668127816) (lf 630857) (lf 630857)) (node (lf 16712130803) (lf 134150351650836) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 109964249595944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 8855355975473992138780) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 1099000916571226162) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 1098968476817391652) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537050976269) (lf 1135007172595253302) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 1080981565829988392) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 8560054936911655288840) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 103366038880306) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 134155988795496) (lf 11074183301)) (node (lf 56628540153895) (lf 702640709391581200) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439435) (lf 7527172404258653405242) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 1098955282677858316) (lf 1974385) (lf 1974385))) (node (node (lf 13758505101) (lf 918823943845543952) (lf 13758505101) (lf 13758505101)) (node (lf 1974447) (lf 8043744265628499492880) (lf 1974447) (lf 1974447)) (node (lf 14430134419) (lf 9298276018015710412876) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943320) (lf 747687705345048612) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 100059182432296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 14765514844) (lf 8389369933) (lf 8389369933)) (node (lf 2105567) (lf 6936804525309719674918) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 109962102112320) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 837769590141796404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 846751502642413576) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 1098976173398622258) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 963849490866176016) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241755149) (lf 1080976068271767616) (lf 6241755149) (lf 6241755149)) (node (lf 16443662515) (lf 8560036929110215540756) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 6862972507520915324956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 14966423564) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410180968632) (lf 801730900873592868) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416458901) (lf 100060054863924) (lf 12416458901) (lf 12416458901)) (node (lf 33539064487979) (lf 1116992771199516712) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 76974940848136) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 120957419880486) (lf 1056893) (lf 1056893))) (node (node (lf 1319067) (lf 918844286085726280) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 117653516058676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 1044909887589253128) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 134152767569976) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1044938474623008828) (lf 77978150488493595035746308)) (node (lf 270353) (lf 981896882039767116) (lf 270353) (lf 270353)) (node (lf 4899528713) (lf 1135020364117164084) (lf 4899528713) (lf 4899528713)) (node (lf 7315742795) (lf 747674509863337996) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 7527091316375616405520) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 8043708267617806041160) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549875) (lf 9002839851673342902292) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422740499) (lf 1080971123422527516) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 1116978477548437532) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 120957285662756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 100066497396790) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 1135017065582231592) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 9002749773083725561864) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 111062083518506) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3178841) (lf 13556875338) (lf 1089541)) (node (lf 55528894308389) (lf 1117010366271782998) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081278475) (lf 9298059833138968330294) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 846753703007846412) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474236461066) (lf 878287698908119056) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 61026049810447) (lf 9150485859658302554128) (lf 61026049810447) (lf 61026049810447)) (node (lf 925769) (lf 8855365009061525962828) (lf 925769) (lf 925769)) (node (lf 16577880279) (lf 81371108933652) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243008891726479364) (lf 113262784528424) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730989123407855638) (lf 8855364982673246896156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 1099000916973879352) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 93469628776486) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280084) (lf 900822190994817082) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 7748434226463977652232) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 846774593728774194) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1099005860212703320) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7379400270195359711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 9150503897146556252218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194345) (lf 6789140490831622602772) (lf 16175194345) (lf 16175194345))) (node (node (lf 13758603405) (lf 963859940119330832) (lf 13758603405) (lf 13758603405)) (node (lf 1466419) (lf 9150666003643397701648) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 9150666042126304673878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554793) (lf 6936741473815424745508) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237127) (lf 900815593925050414) (lf 1237127) (lf 1237127)) (node (lf 31339772813353) (lf 112155286732840) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 1564780) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 828753598149492774) (lf 2056415) (lf 2056415))) (node (node (lf 6936696433977169445004) (lf 113260637044800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 1080963973643681844) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 9002857859474782650376) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 846777890921480248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541129293829) (lf 3178869) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727112224777) (lf 1134986279256391696) (lf 57727112224777) (lf 57727112224777)) (node (lf 14765629642) (lf 1080977167783411776) (lf 14765629642) (lf 14765629642)) (node (lf 16846315699) (lf 93468420816916) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 819744752848519196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 918820090991247388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 1004393986301149204) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 828752497295687716) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970997764232) (lf 109962102112308) (lf 87970997764232) (lf 87970997764232)) (node (lf 94905178124558541550665770) (lf 963872580610506792) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1056861) (lf 6051198663690790535176) (lf 1056861) (lf 1056861)) (node (lf 8658034753) (lf 1044926379995103270) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 963880282359513160) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 918844280247222324) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487591464) (lf 6124985642184786214924) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 9003056044246666379320) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1044938474891575356) (lf 1335429)) (node (lf 1319057) (lf 1135019267223158860) (lf 1319057) (lf 1319057)) (node (lf 7047159881) (lf 1117012562409111604) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 93467883945996) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 129205167022219) (lf 900799095143661584) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998018190) (lf 8043744296414825070664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 9002857866071852417044) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 7896107269240841109532) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072694859) (lf 1099000915765919782) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 990882084149723172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 918834390481076278) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504349) (lf 1080976068271767592) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 11409391658) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 134154512400466) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 1080983770423492698) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 9298077847537477845046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 115458116829196) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 89619861766160) (lf 9731940491) (lf 9731940491)) (node (lf 11745452199) (lf 8043699229632225706000) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 6272640672762163413028) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243022086335799300) (lf 131952334995496) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 135802102669491) (lf 8855401011470265925660) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 13289119814) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 6789203551122010554406) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 927843788759089210) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 819750793317351470) (lf 516143) (lf 516143)) (node (lf 134155989721252) (lf 801715507710803976) (lf 134155989721252) (lf 134155989721252)) (node (lf 3359007) (lf 115460666966066) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652258) (lf 8855139796094808195088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 927851479636181056) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 8560027921910960783380) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 1080953530431176720) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 837755296490520604) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482261) (lf 1004392885984198664) (lf 16443482261) (lf 16443482261)) (node (lf 141303956283577) (lf 9002776810074652622884) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 963865988708352046) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 131948911951912) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 1099000917913403462) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 846767995316830246) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 119857706909760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 918836583665713204) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 9002857885863061717048) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3342709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940896786378440712) (lf 819734300642934800) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027404) (lf 1117010363385823296) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727329415221) (lf 6789203541226405904404) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2214731789) (lf 89620667170844) (lf 2214731789) (lf 2214731789)) (node (lf 64325255864371) (lf 1134992876326256668) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419007622332438) (lf 12819005460) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599027) (lf 9002839860469435924516) (lf 16980599027) (lf 16980599027))) (node (node (lf 101165808386184) (lf 113260637044788) (lf 101165808386184) (lf 101165808386184)) (node (lf 103916399648923) (lf 109955995140136) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337443753328672) (lf 8559955857719852957704) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249050873) (lf 1044926380263669798) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 1080973872671359048) (lf 1826971) (lf 1826971)) (node (lf 118210990497927) (lf 1080973869248479284) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 6125057699778824273932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522871) (lf 115461338054716) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 134153036005436) (lf 155653)) (node (lf 1826959) (lf 1135017070347386952) (lf 1826959) (lf 1826959)) (node (lf 7896134315035445444742) (lf 981896874993221684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 738667310608580620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004103) (lf 3506553) (lf 13490004103) (lf 13490004103)) (node (lf 10994520702000933650442) (lf 927820693310439440) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214671) (lf 7600977402648716738632) (lf 5302214671) (lf 5302214671)) (node (lf 13724936103172250681444) (lf 801722103438393364) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 918841536836894748) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412517) (lf 9150422815860589019164) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 1004400584444756004) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 8560136017098110894116) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 131954482479156) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 138546787123240) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 6789140484234552836104) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 101166478721066) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3408207) (lf 127556637229126) (lf 1597575)) (node (lf 417827) (lf 1117005968225271886) (lf 417827) (lf 417827)) (node (lf 15570903238) (lf 900819985864589366) (lf 15570903238) (lf 15570903238)) (node (lf 68727060930637) (lf 801717706734059532) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 89619861889040) (lf 13624369291) (lf 13624369291)) (node (lf 1548453) (lf 1080943082922835984) (lf 1548453) (lf 1548453)) (node (lf 925775) (lf 9150566955237920948296) (lf 925775) (lf 925775)) (node (lf 8121147447) (lf 120956211920916) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 102265520603176) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7600977378459460927516) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 14966734898) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139105067245757) (lf 9003001990056021557284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537051025421) (lf 981891933365026870) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 1080977167783411752) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 9002758780282980319240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 7748461271151486107698) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 127558113624156) (lf 11074084997)) (node (lf 25841275035655) (lf 1135039060579942512) (lf 25841275035655) (lf 25841275035655)) (node (lf 120410282221707) (lf 927843783054721082) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940485) (lf 107212047908880) (lf 9731940485) (lf 9731940485)) (node (lf 16040452239) (lf 8855364976076177129488) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668770955282) (lf 9298140910026889052236) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 747687704002871332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286293) (lf 138551552344104) (lf 1286293) (lf 1286293)) (node (lf 7010591510958326464662) (lf 9298275991627431346204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 14094426194) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 8560090982201348735014) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 1116999922454822970) (lf 103914654638229) (lf 103914654638229)) (node (lf 70922862567481) (lf 7896107279136445759534) (lf 70922862567481) (lf 70922862567481)) (node (lf 7986798663) (lf 828737105475076104) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 9002902918560800620594) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 900799095143464976) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 927853678659469376) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 6789149498030877360148) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 1080949679992406044) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184259220) (lf 1004392886252634124) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315284664) (lf 7748434241857140441124) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416376981) (lf 1116999921649516590) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 918834384642424872) (lf 16711622839) (lf 16711622839)) (node (lf 1135028616763637916) (lf 6124949611188743929864) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105473) (lf 108862791794726) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 136352529055808) (lf 221207) (lf 221207)) (node (lf 47833655336967) (lf 109955995140148) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642313) (lf 1044909887320686600) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 120958627840056) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 7748542341442337062972) (lf 155659)) (node (lf 4362346525) (lf 963882483530252364) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 963883575726948404) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 6789149493632830849036) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900799099506311300) (lf 3375485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791339) (lf 1116971880478572560) (lf 12550791339) (lf 12550791339)) (node (lf 12322920480632667160590) (lf 9150503904843137646664) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13724936103172250566708) (lf 6936804515414115024916) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1204243) (lf 981874339434151964) (lf 1204243) (lf 1204243)) (node (lf 64325524332597) (lf 927827290380304412) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901719) (lf 1004411579561197604) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 111061680865316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 138551552344116) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 981894675969933352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 8117306057544056471560) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7453331375972059414570) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3277139) (lf 13556711498) (lf 1335443)) (node (lf 1466531) (lf 981902377450422358) (lf 1466531) (lf 1466531)) (node (lf 15570903176) (lf 7527172402059630149686) (lf 15570903176) (lf 15570903176)) (node (lf 13429788191944845590604) (lf 103363488743436) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 15944059559947) (lf 102265520676922) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 7600959357463881646096) (lf 1433647) (lf 1433647)) (node (lf 925773) (lf 9298276015816687157320) (lf 925773) (lf 925773)) (node (lf 16712130791) (lf 909808494495481876) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 112161125400616) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 9150503880653881835548) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139083) (lf 12819300408) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 6567806593440074252326) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 1135014320695902262) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 1117010363385823272) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 9002776794681489833992) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 846774592386596914) (lf 3277077) (lf 3277077)))) (node (node (node (lf 738671712145571973) (lf 3539297) (lf 16375513196) (lf 738671712145571973)) (node (lf 30239724199943) (lf 702640710196887568) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 8855337977568157040698) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 6125057704176870785044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246853) (lf 918841536031588368) (lf 10537246853) (lf 10537246853)) (node (lf 16174669969) (lf 8855419019271705673744) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 9150566958536455831630) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943288) (lf 9002758795676143108132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 837765199141748782) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 102258474123304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 14967079004) (lf 6241755165) (lf 6241755165)) (node (lf 2105535) (lf 101166210285606) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 109964249595968) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 100059853537332) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 8117414143935113560072) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 1044932977333436466) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 981863889644093456) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315496973) (lf 1117004865827602496) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 747678909252026388) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 89620667072540) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322978) (lf 837755296490618908) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254355) (lf 122604942622732) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 9002812838871671652388) (lf 2056315) (lf 2056315))) (node (node (lf 12416360585) (lf 102265520603188) (lf 12416360585) (lf 12416360585)) (node (lf 32439015923739) (lf 1135007169977434152) (lf 32439015923739) (lf 32439015923739)) (node (lf 761945) (lf 630578720528236552) (lf 761945) (lf 761945)) (node (lf 8658067521) (lf 127554489745446) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 918844288233209928) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 131948912050228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 9003056017858387312648) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375413) (lf 1044936275599753272) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1098981670956761148) (lf 1106053)) (node (lf 532513) (lf 1080976073842098252) (lf 532513) (lf 532513)) (node (lf 57730333745223) (lf 1080981565829988404) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 8117315066942334484492) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 9150404794865009737744) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998051014) (lf 8855365006862502707272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028069) (lf 103364025614356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422773267) (lf 1116982328255512604) (lf 3422773267) (lf 3422773267)) (node (lf 33538661720085) (lf 1134992876326354972) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 12819152934) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 127554355527716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 107214598045750) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 927853678659469352) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 6272640657369000624136) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 115460130095146) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3293529) (lf 134153975529546) (lf 872488965)) (node (lf 10773132748219717271556) (lf 1117010368419266646) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 58829979607051) (lf 7600977392753112088630) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449731119) (lf 9002857861673805905932) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474035109892) (lf 89619861667856) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11142112669538808283150) (lf 9298059812248247402512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 598033) (lf 9150512914241415659596) (lf 598033) (lf 598033)) (node (lf 16577880247) (lf 1098959680724205588) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243022086335799314) (lf 117660831105064) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 93696104730989123407757334) (lf 9150512887853136592924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 765703202024013862) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280076) (lf 900827140340645946) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 1117024657037197352) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 801715506368626696) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 9002857882564526833714) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 134148204101720) (lf 2617319431)) (node (lf 100617059360903) (lf 7526974222785304559632) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 9298077849736501100602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952553) (lf 6936714443421567451156) (lf 17248952553) (lf 17248952553))) (node (node (lf 7526974222789667537028) (lf 963877532305375248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32439284441139) (lf 9298239956233342550032) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 9298239996915272777818) (lf 16443482323) (lf 16443482323)) (node (lf 136905775554745) (lf 93469494558756) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1499287) (lf 918829992434565166) (lf 1499287) (lf 1499287)) (node (lf 66524279136309) (lf 113254932578344) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 1826924) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 9002839861568947552294) (lf 2056383) (lf 2056383))) (node (node (lf 8117288054694580748428) (lf 113262784528448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 1135007169977434164) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 108860778528776) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 8117414170323392626744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3195253) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999369) (lf 783705504295010320) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960038027404) (lf 1117005965339246656) (lf 120960038027404) (lf 120960038027404)) (node (lf 16309182643) (lf 765693306419363860) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 878301993364799516) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 963856087936040988) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254295) (lf 1004400583371014164) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615675) (lf 8117396144929766834212) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165808402580) (lf 109964249595956) (lf 101165808402580) (lf 101165808402580)) (node (lf 94905178124558541550665754) (lf 1080966172666970152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761889) (lf 6124985639985762959368) (lf 761889) (lf 761889)) (node (lf 1056881) (lf 91266713583654) (lf 1056881) (lf 1056881))) (node (node (lf 1269911) (lf 963880284506996808) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 927851479636181044) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205353373736) (lf 81373255860236) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408183) (lf 1098979471933669432) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 9003056046445689634876) (lf 1597573)) (node (lf 1335331) (lf 1135019269370642508) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 1117024657037197364) (lf 5973286921) (lf 5973286921)) (node (lf 16846250187) (lf 765688908372852748) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 918813493921579024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 8855401035659521736776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 108861583835156) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 95668450738216) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 8043681221830785957916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12765696388745191374922) (lf 12819185706) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 114852675792889672658288700) (lf 1044925280483475492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 918841538581725238) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1117004865827602472) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 747672310840082440) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 134151828045866) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 14764703832) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 1117012567442522202) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 9395961868) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 107212047810576) (lf 10537246859) (lf 10537246859)) (node (lf 11745452175) (lf 8855355968876922372112) (lf 11745452175) (lf 11745452175)) (node (lf 63228026216531) (lf 9150548943038434689100) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 6567788577942053109796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 131954482479144) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 9150566931048665137180) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 14966898758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 6936777503711955402790) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186389) (lf 963877535123947578) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 837765192095268910) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 9002812823478508863496) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 11946098738) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 9297861653864642740240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755211) (lf 963880277192015936) (lf 6241755211) (lf 6241755211)) (node (lf 7852679219) (lf 738671709997269012) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 1080971122617221136) (lf 3154239499) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 85766202261532) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16376365266) (lf 1004393985495842824) (lf 16376365266) (lf 16376365266)) (node (lf 136905641238713) (lf 6789203550022498926628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 981880387217866798) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 138546787024936) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353229) (lf 122609103372362) (lf 16980353229) (lf 16980353229)) (node (lf 1958111) (lf 8117414160427787976742) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 119859854393408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 963872580610506804) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 9127690248) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 108863999754296) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152082650513412) (lf 3252619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920940896786378424328) (lf 837748699420852240) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14765629580) (lf 1080983764853276736) (lf 14765629580) (lf 14765629580)) (node (lf 68727597867109) (lf 6936777493816350752788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 107212853215260) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 837755296893321244) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 14966489108) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 103365099356196) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 113262784528436) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 112155286831144) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 9002677715489687502856) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 9003056034351061729318) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 1080973874818842696) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1117002666804314164) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 6567779557548658819084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 12617187388) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7453376421863937851452) (lf 286725)) (node (lf 8191210140627507527822) (lf 927853684363739212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 1080976068271767604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 8560027917512914272268) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 963849490866274320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 7896125307828606435400) (lf 7449731143) (lf 7449731143)) (node (lf 112434676557187077582389300) (lf 8560090972305744085012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731940489) (lf 927831143905607708) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412501) (lf 9297996768450533867548) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 1004406082002976804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 846766897147379748) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644179) (lf 136350381572148) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 918844280247222312) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 6936714436824497684488) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7453313361573549899818) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3244369) (lf 13288439878) (lf 1204363)) (node (lf 1351843) (lf 1117005970372755534) (lf 1351843) (lf 1351843)) (node (lf 13490503816) (lf 918834384642506806) (lf 13490503816) (lf 13490503816)) (node (lf 13429788193594314408036) (lf 101164465455116) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 89620667195420) (lf 13624500363) (lf 13624500363)) (node (lf 1351821) (lf 1116971880478670864) (lf 1351821) (lf 1351821)) (node (lf 647185) (lf 9298140907827865796680) (lf 647185) (lf 647185)) (node (lf 7986896951) (lf 127553281785876) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 10939269160) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 7896125283639350624284) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1004418177570586674) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 1044925280752042020) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237069837) (lf 1080963977066709046) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 1117005965339246632) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 6789167505832317108232) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 8560118010396182773810) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 14764834908) (lf 10000375941)) (node (lf 56628003282983) (lf 1135043453861691459) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206375243915) (lf 1116994970222854202) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040714415) (lf 909804096448970764) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 900809545336029200) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 9150512881256066826256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 9150666036628746534988) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 8117315080136474017828) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220741) (lf 95668450787374) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 837765192095219752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 14966997074) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 801732000385220646) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 1135009371618508858) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 9298059828740921819182) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 9002839845076273135624) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 9002956961756329164850) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 918813493921382416) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 963882476215304256) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 91269397528596) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 89620666974236) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 1116978477548240924) (lf 133603213631667) (lf 133603213631667)) (node (lf 16376365204) (lf 1004400582834143244) (lf 16376365204) (lf 16376365204)) (node (lf 1121531563521933496) (lf 801730899531415588) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376969) (lf 1135002774548742190) (lf 12416376969) (lf 12416376969)) (node (lf 16644513974) (lf 963870381587218472) (lf 16644513974) (lf 16644513974)) (node (lf 1827035) (lf 6567671468958578475016) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 111061815083046) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 138549404860480) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 112155286831156) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 1098953083654438920) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 127555697705016) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 909830484728037436) (lf 548875)) (node (lf 270365) (lf 981896879892283468) (lf 270365) (lf 270365)) (node (lf 5973286983) (lf 1080977167783411764) (lf 5973286983) (lf 5973286983)) (node (lf 1117024664621449416) (lf 6936723446222775697420) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 1134986279256490000) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 9298077857433082495048) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 101165002326036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 981870486714056732) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 1004418176631062564) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 115459727441956) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 1080973869248479272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 8560027915313891016712) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 8117414162626811232298) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3342675) (lf 120959835799626) (lf 1597587)) (node (lf 1351717) (lf 981902379597906006) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 7896107283534492270646) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358860) (lf 7305757406889440149516) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143965709) (lf 112161125400643) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 8043681215233716191248) (lf 25841409253391) (lf 25841409253391)) (node (lf 630801) (lf 7896134317226884448332) (lf 630801) (lf 630801)) (node (lf 16712130775) (lf 990873288056700948) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004465157) (lf 112163272884264) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 9298077833243826683932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 14966784056) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 6789167522324991524902) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85835946946058649289785356) (lf 102265520652346) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 1135024762163740712) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 6789203534629336137736) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 8117414167024857743410) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3162467) (lf 120953527566424) (lf 1105927)) (node (lf 56628540203047) (lf 6862891436130552741904) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768011) (lf 9298059835337991585850) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211053) (lf 6272631656766815633428) (lf 7584211053) (lf 7584211053))) (node (node (lf 112710479093893) (lf 927831143100301328) (lf 112710479093893) (lf 112710479093893)) (node (lf 1974417) (lf 9150566924451595370512) (lf 1974417) (lf 1974417)) (node (lf 14698569875) (lf 9150666037728258162766) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950812216) (lf 6567806592340562624548) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 95668450885678) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 4295393320) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 15570821224) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 8117396146029278461990) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 112161125400640) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705568800) (lf 900819985864507444) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 8560136001704948105224) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 1098976173398786098) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 1080943082922639376) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468941) (lf 1135019264605519936) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 85766403686428) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 85766202359836) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587159) (lf 1099000914021089292) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615731) (lf 6936804524210208047140) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416458889) (lf 107214866432052) (lf 12416458889) (lf 12416458889)) (node (lf 67623924949035) (lf 102258876825640) (lf 67623924949035) (lf 67623924949035)) (node (lf 8657805401) (lf 8559919828922833928200) (lf 8657805401) (lf 8657805401)) (node (lf 8658034801) (lf 11140956198) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 927851485340483656) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 136347495432244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1098953083654602760) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 9003002001051137835064) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8560280145480326545468) (lf 1138821)) (node (lf 1319069) (lf 1117004868713644108) (lf 1319069) (lf 1319069)) (node (lf 48933166964745) (lf 1117010363385823284) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 8560036924712169029644) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 15771984011) (lf 837748699823554576) (lf 15771984011) (lf 15771984011)) (node (lf 999912930287337614) (lf 9150512912042392404040) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 846758099712180244) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299813) (lf 7527172387765978988572) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626206978123) (lf 14966636582) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 11006738468) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 900819991971561526) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 963882476215304232) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 6789149491433807593480) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 11409227818) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 14093582418) (lf 1409359877)) (node (lf 10773348927599102173218) (lf 1135024764781297750) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99740291179273090748661770) (lf 8043699250522946633782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 108861046964236) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474236461060) (lf 783715955024183312) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11142328850567594852366) (lf 7600977371862391160848) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925713) (lf 9298086866831360507980) (lf 925713) (lf 925713)) (node (lf 16577781975) (lf 1044916484659019796) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243022085866012676) (lf 119857706909736) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101717107957927) (lf 9298086840443081441308) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 14966816828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 8560054953404329705510) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663780156267462668) (lf 918836589504331834) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 1135039055815114792) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 8117369107938839773192) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 108863597101106) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 1099005860212736104) (lf 4764803079)) (node (lf 127005875364007) (lf 7600761199080276983824) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 9298276008120105762874) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140753663541480) (lf 90169885884436) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 981874338628845584) (lf 1171471) (lf 1171471)) (node (lf 30240126951443) (lf 9298275985030361579536) (lf 30240126951443) (lf 30240126951443)) (node (lf 14832787605) (lf 9298276037806919712880) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456441) (lf 765702102512386084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1761431) (lf 927837191689322542) (lf 1761431) (lf 1761431)) (node (lf 35737953558569) (lf 117653515960360) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766861) (lf 16376127604) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023663) (lf 103365233573926) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 117658683621440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 102258876825652) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 111059801817096) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 8560136028093227171896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061023700435124228) (lf 3277173) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920724715757726105608) (lf 7527055287578597376016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758972044) (lf 1135020364117164096) (lf 13758972044) (lf 13758972044)) (node (lf 9224480056519836713138) (lf 8560054943508725055508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973581) (lf 837759151358033948) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 1080949679992504348) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788998) (lf 1004403881905946644) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255332411) (lf 8560118002699601379364) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165137297544) (lf 112161125400628) (lf 101165137297544) (lf 101165137297544)) (node (lf 94905178124558541550600218) (lf 1116994970222805032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1056857) (lf 6567707497755597504520) (lf 1056857) (lf 1056857)) (node (lf 8657969217) (lf 8560280133385698639910) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 981894680869027912) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 963880277192015924) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 666609716570521612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 108864268189756) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 111063962566726) (lf 1138823)) (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 7047028745) (lf 1135039055815114804) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 6936777489418304241676) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 1400997) (lf 927820693310537744) (lf 1400997) (lf 1400997)) (node (lf 647245) (lf 9150548940839411433544) (lf 647245) (lf 647245)) (node (lf 2023543) (lf 111060607123476) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 10939170856) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8855337961075482624028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765561280206010400794) (lf 14966669354) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 114852675792889672121417788) (lf 90167201955876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 927841589735833654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1135019264605519912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 8117315064743311228936) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 6936804531906789441586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 15570108504) (lf 2483200005)) (node (lf 125355399856260) (lf 1135026963804553306) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 9150666024534118629430) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 120955675049996) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093899) (lf 819744752043212816) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452267) (lf 9150503874056812068880) (lf 16040452267) (lf 16040452267)) (node (lf 50033618214931) (lf 9298122895628379537484) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 6789149506826970382372) (lf 2039929) (lf 2039929))) (node (node (lf 1220755) (lf 136350381572136) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 9298140883638609985564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 13557555274) (lf 1810525) (lf 1810525)) (node (lf 1007679) (lf 97867675353126) (lf 1007679) (lf 1007679))) (node (node (lf 121506572230797) (lf 981886984287633466) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 6863008546213539004462) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 6936804508817045258248) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 127555295051826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 79168327188496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315497035) (lf 1080973869248479296) (lf 7315497035) (lf 7315497035)) (node (lf 7986896947) (lf 9002749779680795328532) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239495) (lf 1116982327450206224) (lf 3154239495) (lf 3154239495)) (node (lf 92487031319406406334308386) (lf 900805692213231644) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14765670548) (lf 12818907144) (lf 14765670548) (lf 14765670548)) (node (lf 141303956185273) (lf 6936777502612443775012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023605) (lf 837769590141796392) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 1099000918718709842) (lf 14832738461) (lf 14832738461)) (node (lf 1958079) (lf 8560136018197622521894) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 131952334995520) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 134149546344456) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 111063023042616) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152083120300036) (lf 3375481) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1400875) (lf 79169132593168) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1117024657037197376) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 97866467393556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 900809546141335580) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834773) (lf 7379535384781250838556) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1004411578487455764) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 7453331372673524531236) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 117660831105076) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 113254932676648) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 6125057697579801018376) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 1098969576329019430) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 1117002669690388552) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 1135017065582231604) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 6789140486433576091660) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391803) (lf 120958896275516) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 7748524327043827548220) (lf 548869)) (node (lf 1318945) (lf 927853686511222860) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 1117004865827602484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 9002749775282748817420) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 10994736881380117200906) (lf 981863889644191760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 8043699260418551283784) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316468) (lf 801722104780570644) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 963859940924637212) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 900805692213428252) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 12819136548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 9002857874867945439268) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 136352529055796) (lf 3959644171) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 927851479636181032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 8560118005998136262698) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3342673) (lf 134153707094086) (lf 1335435)) (node (lf 1368227) (lf 1135020366734786638) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 1080963973643763766) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429734148749317144652) (lf 8560117989505461846028) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7453250302387237781643) (lf 10939293736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548429) (lf 1134986279256588304) (lf 1548429) (lf 1548429)) (node (lf 7583948817) (lf 9150666034429723279432) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 9932996628) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 109962102112296) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 122607492595762) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 9003056033251550101540) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 1116992774085738550) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 1135020364117164072) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 93467615510536) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 9002839868166017318962) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 15570141288) (lf 11074117765)) (node (lf 30239321546759) (lf 1135043458626453624) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314800843) (lf 1135009369000771642) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 76973062422540) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479126669) (lf 900827137522073616) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433745) (lf 9298086833846011674640) (lf 1433745) (lf 1433745)) (node (lf 16309215443) (lf 9298239989218691383372) (lf 16309215443) (lf 16309215443)) (node (lf 66527500640313) (lf 8560036937906308562980) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312389) (lf 107214061076526) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 900815587817930792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 1826904) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 9002812839971183280166) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 1135014320964337722) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705601592) (lf 7600977388355065577518) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 103363220307976) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 990889780731117618) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 927820693310341136) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315628109) (lf 981896874993221696) (lf 7315628109) (lf 7315628109)) (node (lf 16443662547) (lf 747678907909849108) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 107212853018652) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 1134992876326158364) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 12818939916) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 8560090981101837107236) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805747849) (lf 100066497314868) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 1080963973643681832) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 6789032397843495747592) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 11140792358) (lf 8658067569) (lf 8658067569))) (node (node (lf 10551816850932691550222) (lf 138551552344128) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 56630151012359) (lf 113254932676660) (lf 56630151012359) (lf 56630151012359)) (node (lf 62129453998121) (lf 8560280116893024223240) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 12348915768) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 8117477222917199183932) (lf 548883)) (node (lf 4362346513) (lf 981896874993221699) (lf 4362346513) (lf 4362346513)) (node (lf 7047028807) (lf 1117005965339246644) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 91268860657676) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 819734301314039824) (lf 15772016811) (lf 15772016811)) (node (lf 113813078204559) (lf 7896134315027861192776) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114419) (lf 8560117993903508357140) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 1080949679992602652) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549304248486510664) (lf 1099000915631702052) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727732084797) (lf 11006574628) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 878304194132918326) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 1117002666804314152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 738665112927502344) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 127556905664586) (lf 7158066364012550996100)) (node (lf 29139809902597) (lf 1080981571400237142) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979639883) (lf 9150485880549023481910) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 8117414146134136815628) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 734172510832263184) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61026049810471) (lf 8855337954478412857360) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583932433) (lf 8043708269816829296716) (lf 7583932433) (lf 7583932433)) (node (lf 16712130743) (lf 1044916484390453268) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 113260637044776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 7896134290838605381660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 1004418177973239864) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 6936741474914936373286) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127537679366701088780) (lf 107214866481210) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138551150198940) (lf 1080983764853276712) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693605) (lf 97865662087176) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 8560136024794692288562) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 127550597431384) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 702640711002193936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456770) (lf 8043699252721969889338) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194665) (lf 6567779561946705330196) (lf 7584194665) (lf 7584194665))) (node (node (lf 13758472325) (lf 927848735286345744) (lf 13758472325) (lf 13758472325)) (node (lf 16107552912) (lf 9298140877041540218896) (lf 16107552912) (lf 16107552912)) (node (lf 16309182611) (lf 9298239990318203011150) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445145505848) (lf 6789167521225479897124) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237139) (lf 107214061174830) (lf 1237139) (lf 1237139)) (node (lf 35737953558581) (lf 109955995041832) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853197) (lf 15571083368) (lf 14832853197) (lf 14832853197)) (node (lf 2056431) (lf 8560118003799113007142) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 112163272884288) (lf 121508719730829) (lf 121508719730829)) (node (lf 1597507) (lf 963870381587218484) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 846751503984590856) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 103366441533496) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999397) (lf 1116971880478474256) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793849485) (lf 963883575726948416) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 6567806583544469602324) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 107212853116956) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376418857106) (lf 900805692213329948) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426915254343) (lf 1004392886789505044) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615723) (lf 101166076067876) (lf 8389615723) (lf 8389615723))) (node (node (lf 828750302433935496) (lf 10939269172) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 67623924883483) (lf 900822184887795752) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241853473) (lf 9002641686692668473352) (lf 6241853473) (lf 6241853473)) (node (lf 1056889) (lf 134151559610406) (lf 1056889) (lf 1056889))) (node (node (lf 1564833) (lf 927851487487967304) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 138546787123252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 6051198665889813790732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506485) (lf 1044936275868319800) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 9003002003250161090620) (lf 1204357)) (node (lf 10805813393) (lf 1117004870861127756) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 1080983764853276724) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 9002758782482003574796) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 9297996761853464100880) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 9298086864632337252424) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 8560136008302017871892) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 7600959364060951412764) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398212635) (lf 1004411579695415334) (lf 51133398212635) (lf 51133398212635)) (node (lf 68726792364093) (lf 134151425392676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 900827140072210486) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 981896874993221672) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 6936723444023752441864) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 127554758180906) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 14093746258) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 1135024766928781398) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233316286277107722) (lf 9150503894947532996662) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 111060070252556) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 7896125277042280857616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716463577138528272) (lf 8043744298613848326220) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577781943) (lf 1098959680724369428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 119859854393384) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 8043744272225569259548) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1099000917242314812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 9002776811174164250662) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736230924) (lf 918841538850160698) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 1135043453861691432) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 8560090965708674318344) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 111062620389426) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 819750800901554310) (lf 8043483056850111528976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 918844280247222336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 738671708655091732) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 3154255887) (lf 3154255887)) (node (lf 32439284424723) (lf 85765396955164) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400341) (lf 1826879) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283625) (lf 8560054952304818077732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 119852807651368) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733389981) (lf 16376389748) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 7453331373773036159014) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 117660831105088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 900822184887795764) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 9127526408) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 846777892263657528) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 3309941) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940896786378440740) (lf 7600842263873569800208) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 120960038027404) (lf 1080981565829988416) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007157) (lf 9002776801278559600660) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 878304192388087836) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 1116978477548339228) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 1004406080929234964) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8255135803) (lf 828752498637864996) (lf 8255135803) (lf 8255135803))) (node (node (lf 101165808402568) (lf 112163272884276) (lf 101165808402568) (lf 101165808402568)) (node (lf 103916399648939) (lf 1135009369000722472) (lf 103916399648939) (lf 103916399648939)) (node (lf 729121) (lf 81372987424776) (lf 729121) (lf 729121)) (node (lf 1056833) (lf 990883184735125542) (lf 1056833) (lf 1056833))) (node (node (lf 1564827) (lf 981894683016511560) (lf 1564827) (lf 1564827)) (node (lf 127008023060679) (lf 981894675969933364) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 8559955859918876213260) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 111063291478076) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 115462009143366) (lf 1204359)) (node (lf 319523) (lf 1080977171206242382) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 1135043453861691444) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 97865930522636) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 1548459) (lf 963849490866372624) (lf 1548459) (lf 1548459)) (node (lf 5302231057) (lf 9298122893429356281928) (lf 5302231057) (lf 5302231057)) (node (lf 8121147507) (lf 115458653700116) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 4496719912) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9150485866255372320796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388745191374874) (lf 1004406082942500914) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792886373586534460) (lf 1098968476817227812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 963883575726948392) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990851) (lf 8560036922513145774088) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 101167015591986) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 884824) (lf 9463472261)) (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 900822184887844922) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472331) (lf 837759150552727568) (lf 13758472331) (lf 13758472331)) (node (lf 11745419407) (lf 9298077826646756917264) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078690807826) (lf 8855419052257054507084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393817) (lf 6936723459416915230756) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10537312403) (lf 136352529055784) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 9150666010240467468316) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 14966931530) (lf 6241869901) (lf 6241869901)) (node (lf 974959) (lf 801731999043043366) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 1080966176089964602) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 837765192497971246) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 11946262578) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 837748699420753936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996941) (lf 1117002666804314176) (lf 5167996941) (lf 5167996941)) (node (lf 8255332403) (lf 6272640663966070390804) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 1116999919636250640) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 918820090991149084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259220) (lf 14966390792) (lf 134155184259220) (lf 134155184259220)) (node (lf 1153058410315284712) (lf 97867541135396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 100059853537320) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 134155384815704) (lf 16980353181) (lf 16980353181)) (node (lf 1827007) (lf 846767996659007526) (lf 1827007) (lf 1827007))) (node (node (lf 270351) (lf 131954482479168) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 1116994970222805044) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243881) (lf 9002902895471056437256) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 115461069619256) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9731907719) (lf 3424633) (lf 9731907719) (lf 9731907719)) (node (lf 32438747488267) (lf 900799095143563280) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302214727) (lf 1135039055815114816) (lf 5302214727) (lf 5302214727)) (node (lf 66528306044981) (lf 7305712375291212873748) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731956877) (lf 900827138327379996) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299827) (lf 7527109337371195686940) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 1004418175557320724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 846766895805202468) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378251) (lf 119857706909748) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393243) (lf 131948912050216) (lf 138001394393243) (lf 138001394393243)) (node (lf 942181) (lf 6272631650169745866760) (lf 942181) (lf 942181)) (node (lf 141304157634800) (lf 8560090984400371990570) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1826967) (lf 1117002671837872200) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 927853678659469364) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835899593) (lf 6936714439023520940044) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 127555966140476) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p34641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1012200c3d70801100e1eb840288a70f64229445587b2115227fc56709fd14062b38500a0df18e4837453b8aca14ea29bc5650a6d14d62b285348a73159429c506787b2419a8c5c3d72315469e1b19184a34b16dc87f509b8ace426a0edc22b03b518a61138628a34716cc34d51a1a0e209742e68426a33f054c8cec14302e11eee3dd81e6a337047408b912921e946662d98605232f165434d47cf91021f3a8b2c15522ca05c23fac8810fe946561458386a327063c0e848778f5a21da8c8c0612312096a8c7c5d50b9a1b828c6c05d00d2109a8c5c0690bae10228c4c0eb01ce00ba8c3c5970046096a8c2c3bd0d5e054c1a351838eee15e2876c4ab21d9418e0cb9062a2cf05548b3518184160e548bfc18103611ede40987b6a2c3084c8b0517d843205ba8bdc6ff071145e62e68608a2ef18dc31a85a2a2eb0ef40a98342a2e7062c017487f910221fa8b8c5cd0c0945be3a2874d0e5d45b61ed84e0a2d7063405d81d0a2d31dec39851678ace1ad41fb8504a2cb159c83891570d6a14128b1c77b219645542d151618eee15e486a83caa2bf0f6430f85a287170eec1c5515d83d207cc0b747d9900a1f628adc21503e607528acd15522af017412e51558baa17443b0515385160e2216fc22305bd454610a816ea29f1bfc1c5514d8c26088485a50cb8ef6432a3cac83f0f29452e10c8176a293054c1a45147844e173412c514581ae0ada1c6c3bb0719450e1dd86ff071945060c781d6a27f1d9433e871aa27b184c30a9030a277190c31f85a28a1f13a428751398442023c1435137a07a105c81051359c7a39042308e36a267184c110808f21720a1c898d0830f3144be3a687430dcd44b665f8541198d44ae3b3871aa2530554281507f87a6185483f9120a24f118c822512583d207cc0b85123877619943348388a24308840498286a23f199c26e511d83d207cc0bb511b8b6e1a6a88cc10f007a0c6484e9117a12a04d23d6c83f0f59445632986510ec11ebe40287aea227164c2ca870aa223162c2c6870aa0e3175c838510f8ed60f2239bc0d1018a02ec39b8061005d20861528820a173023c85d48658b5a42e23e8c5af10c22194443887b0fa21f0c84090aea21b16bc3098221011e42cc142910ba1061efa884c65b021a04d416f91078fc61e9a882d0e30ef21d82881c6d50dba1d82880c09305091f8e44387e2a1ff0894024823ca1fb086487dc0e5021143e687c826d04ce3b0287ccf4b04c63bba0bcc1790b6216bc82541799e2a16b478b417582ea07ac0bc50f7824e1342198c3b7066143461d990d0a1eb0f5c03180ef081143ce19a9070a1e3026c22850ef8322063422850ed896a128c55a50eb900e1f6e44b87daa1d307bc1008108a1cf210c3d9c88f0f6543960aa8176a1c71bec37c85a284b7089c12d50e18136114a838c22720e1437e30d8453089e009c38085a2a1bb16cc36d86048ab31bf42ac8732a1b7060c29050d98c62090415b44978ad203bc24b50d781361152265c701099614da86ac80f108f212442350d3876e0d54868c2130799433e37b818906e543361dd8707219718d43b050c98aca0eec384876083b719cc09382ec83b307640f481daa16b161c85a862aa18f16ac11c50c58b8a015c1f750c3814216642cb85930536064c0174079846e01e4444c7c10f2722243c946e98dfe1d82372c6e90e8a1b92860c77b0e5d42fe85387c2a17b09c411b50bb806611ac07b80aea1731c4c31550b78b0e42d64308887109908d610e8234a167087401d823aa163184431350af843a0c5411d50ad8c26189a855c7130af942a610a8172a14f21ec43250a58e261a223c4c78910ea1a22851c16702c20812850c6710e120bba84fc10f026d42762d883190475426e35c815f0a05426610681e70af21ee444b8840a12f04dc84ac7c50f5721b43d5509383ce20dc44787baa1231b4436b8760a1131bf429b462d87b24222314c5cd0676019412e457d8c5a15f4314508f82d242360b18204a1171844230862aa113187c0528452a10f0a9472050858e0e0e22836c5810bd9045e08c81170409125e3228496a0af15a4322849a8e6f06e40e080bb040a045c82b47358e6a1d0c39b5057844e034c01781b90382415a40ec22b20d91f362b484968f1f1e3c3e64815910e20723c1c7831029420e44387d0a10300140008613050921660aa82049057184c3088f908b07215c43885828f0b1e2441546838f0a21622c1c5ef0b061a0a3f3c7890fcd205e3c28816a0ff10d43c6c78d0fad41f640e888710c141ee1538efa90430a8c715478d8f1a20823e5c8870f9541e63f287d390f61f4a3d1c86f0f4541de0ac815d005d41d60ad8157005d41ce0a8814f005d41c6034825ca0df159421d849687970ecc1e54c29813a0aec14d4b6982360bb25afcb5f06ba0d3c1ad8b6896bf2d7c614835117012d7e1a9835f16bd41b608d866905d941ae0f581f303ad41a610a815302ed419e0c6819108a941967ee84651fcd3fb60f681f503ad3bce7f683151de5418620c8ffe846f087411b505da0be418482e4e1d9c3a37fc1818e32a0c3418478382f51f65418e3a5874305220e3282fd05f06160bcc1838eeaa0c30be41878edca0bb417482fd05f05fe0c5476d505f9df20bec7d3505d9dda3e741818fd8a0b712d45545059895a2aba82bc0650409) (ReplayFast.packedGroup 6 0x49860d9925f8f6a203a92ec25324b70b8c01752598b6a182292bc18b031a00ba92ac205067e0b12411c8371045494e0c79142a4a3050c0b9524f842a050c89281d0a49b00bc925c18b027e0752924c7450e9a1cca923c62b248b1e7c43552438dfe1cca920c6b10ec148fe381838b0cdb19b43b0523d8d061f0291dd067093548e6383838ca46f131429b874d0a054686220853d0a8246840eb52358f021efc11d523383020e540d951fd874647f2918c755058921662b38858a45f1dac916c3cb0e3a48ae43a8808a45305048cd5227a0de10ec07680e90a6a13340175225828605d2911c4c522514886066814703a5487e341886282df07ec0b7521d851e188290bd07506914836384853aa417131429d44f78d4e053427b520982a60d1a903c04501a545963db8892888348241d68af724124774905877b130e26149068a8b096612945fd8c0f0c7219542fe85f721c6459429e8543242e110460c5165a3ba482490584a5181e08341c88bed23aa203c3d287b5240e459490dc0a92433156c23d520ba416301a90bc53d242b1a443975209a416301c90492138a7a472228dc42d08763064378851b0e3612e433b92118aba136a904c39117da483454584a5181e482c603821323aa203c4029209183e0e9c0688bdf0de6157423b842d08763064907c1890a41483616691dca417477425691baa4132fb41098c1f23ba0e4457b854d23aa203c40282cd054e2a2c25684a5180e303c23a910f885a10ec8878c18a40f01b407b81b3036e060c0958c1920de48160f681fb02e1480e02e825aa403173412d51ffa3ae0f2a8fec76b079545968b280faa3f7175c20351f983ea04228fbc1830a8e47d63788520a3e712ac60351f18ab647128f7c43b0a7147b604490fca3d716bc8f4d0b3217e18aa8f3c2150286074a8f2c43f014d478e21d8496a3bb306c8ee84b117f5478621d91df83361c2429c51dd983647048ee84b5151547762518c0f0432032404490faa3b7082c8ec51c1a382301a8ecc7750795475e3d2880ea3ab1ddc1e54441a2ee11c432a84410bee168a8e9c043047947462168478a39f1a6439751cda1ce06ca8e5c17502a60d928e4c2a708f5471e2d98608a38b032423d51c3980e0b348e0c4ab183546fe02191aaa37b467c04551bb859a2a2a8dcc633056d46de3d787bca36b17348ab51b38de2147a8d8c1fb02ed46be43a8842a23318e483791190f991f663ec87bca35b01248d5c5b5047946860c88c18a33f016402d8204a33704fc01747b980221ee28cac1e710a9464631c8498a2cb07940d951638a7a13928acc2152339454e05e802ea29308548cf51458c721952893c3f10a09446660c842d221f1bc486d51098ed215342bc5101824e19cc17750df877e466a869c22722c51cde0228736a197089c8d050c7844e4592857c3bd229142761139158a0ff088c88445838b52160a450c2272321227e1dd9194913b1194893489b8df6432a44bc09320fd223e1dc9144911b0efc8a948878766443a440c21d223121ee30a910090df00f484e48498b6242ba41fc21d218d20ee3bb90d290270f6486f42db84460b6a119c21d04650f361d983cc856b0ee415a428784420a1a144c22105110a16110828488730f4c21c43e987a20fa21f7c3d107dd0cce1db833284a3087c128424f843e093a15bc3b9056d0ace1dc82b2886b0f4c21a432f876e0cba196c3b706590dc61da83708473087411c428384420a0a11dc21d04750b8611182e085bb088c16e43c987660f221e3c3b3078d0f161d983c489830f5426043eb87a20faa1f6c3d107d912fe1ea84be9023204c40848039026200a3fcc8130ff1079e42481e68f6b21243da4805909220ea3d2c8490f491f2640287c88f3f20143cf4797900a1e5a3f4c8050fd1004641f8010906720fc419479d907e1e723efc86f0fbd1fb644087ec905f22044174875911e223241bc88f106d1ff644787fc90a3225c428478b912e1e2a41ac89710691fee44b87fa8fe3225c3f8486d90da21d2412c87b10491e6e43d879a909b221c4264781910e1e02414c88710511d0644e8740913322843a0489591321d0242ac89f0e81214e44d874090a322543a0458790a2161a427c84f0b0d213642685868f7b21542c347b990a6161a0f3c7bd03cd1e2e3dc81e680231e2c00847878f0e00423c0c781002146a623d845486e70ed41b94375876a0dd221bc3d3086d130e1ea84c2a307084c8c1517b877645ea844c5652111455e1139156a253159c894515f8452457a8a7c3bb229d43ce2eb90f2a1a31ddc86851218c2a4482877c3d921dd43c61ec90f0a1ef19cc87b50d787b2435a859c5af2165428611590a0a19f0ed486750e187b24382862c3d12189132e2b284caa10b0eec84242c5877e0b1211ec2250479126e2b4849a8a671594299445787b2115a228c3d908a1113e1ec844e96d308ac5b444958ad21252249c569092512662b48498868b0ef41a24349877a0d221a5c3bd06950e3e1dd838e87130eec1c4438787760e1a12ec22704b90966113825884bf089c12f4c29845230a2174c22b05d10bb611582ec89a30f6c2684257844e095a203c3d7080d141e2b385068a0b159c28245038ace140a1a1c3bd06850d1e1de834685e308ac17842eb84560baa177c22b05dd0a6e114829a88130f5c204440587ae)) (q (ReplayFast.packedGroup 6 0x344c98492f51a26097c69c931d0b5609c420b92fca64f024c30a932588fe10d2989d31d2626344a991c0c9059d4bd697a8d4ca6431e7485d507986d241e290fc5a70b7a103c32785ed243e189a98ed31d1a0d4c7e32a82cea63b4bd43ae874b054a195468992b3077e43a4167531b821e04d298cc3691a354c5e04780911a364c0c69e47d98c2a1f648905315a1fe05c2989c03726114c461de8364a61f166c34d52bb877a4aea986c3bb077a355496c8d20a617023c0575309a5663372983c41700aa4c1601b92f0a6070eec1df93018c3e029414d52ff8f2e01ea97ec05525e11e563e3879500f54bee22e8626a5f348f42f652f78c26213297ad2ef1a254bce30a8434a5c316a418292e0a5e301ec3c9c7930f8208da84ac10d06024252970c65b25c1097e1de83bf0bae01a412f52ef877a0efc8a352ed8c021b7a975c01d01a54ba692f81b0a5cf1e7405952e580be101a971c0930c2a10da970c6c10d0d4b7e1dd83bd25bb049c33982f0a0f30004001828720f20b8296dc13510ee1a1a96cc66905d52f861ca8be0a5af491405952d5811e02ca969c3692273184c89c52d18f361f0a967caed15d60e5c57c52cd8d82020284ac135212a20fa965c03d026a425411c52c98b96101a963c661022a1302962c86d0f894b0e1dd83bd05d60ba42c692c1802e08f295dd2bb06c94afe09a87ab0f8a08ea95ec5b10cb621e634388790f9208ea95dc74b0eb21b7a95cc695075d4ade02192b58b6e08f2959c3bd077e4ac602e8256a55f0e8444352ad876a1bcc428511983da07d488c52aba5562f8c1cb8bd6a5570e6c1d08c3e95574aac25a84a315554aae55784a5192519b6338866ca5532f942568a7ca54f1a8c1698353065d4a96379871c846700f411952a3815a08240d952a18d221a6489d529f82aa05c294ec09f012a11d294dc03704da16c4187888980f6222411c52998ef21a543714c0f8ed2303a94bc0e101c600ba94ac18d03164a4e042807f005d475e8eb83cca52306043798372a51f0ea48a1528d8d6e0d2a199c6a7029a0cca945c54d03654a263e487bca50f15046605273a4e612c42518c94a50b12c42508b30a507128c58e4cd3994a12c466951cd841a060c2a191cd0af14156269853a9fe73fcc7f786c520a93fce36086c71fe54a060af8506a4ff1a84366527d83160742816d135113a40b2090c1250242081259ec5490a9614fc59e4ac5895a1274562527b8ed61bc42a2922ca4f30eec0c78204a4cb03b431c9264a4ef063c1c640cd8aba033423d52758de21ddc0c48521107a20d4408880311160f1c86782f90e35332e66584a51599467610a8bfb233949ce65384a1199949c69388ad1094a3332938c4b509462b12933c64501de12628f2c0e923c92fb60a68beca4a738bc82e43ab8756494a8eac21323a9493637b920ea47f48fc56284a1156148fe25984a51929488624e84ad09522aaa549c34f152547ce2ad860d887611c2305c60b0b1218328f0c28b07191fde0a686a703ce1fdc19851dd827a051401751c1898a140a8ddc05304a146be26684dca3431bc438e41d783ae06c28cdc157068545ce2ae80d12281454e1a186b305dd45060c5813f03a5446606881d0a21f0b4c867506b85a60dca717c11b05d1307e0af8504983305542824c0f8af246bc38d4443888613143a68536980f0f6c1ec853497f715740f98151029e479c910915297db1a9c1984443898a14d4281844320ed2a2e21d8a8a97bf06541024af78f6a06c2545c7430e8e261e29c81f50f9926168b281b28883153c8f041d78f6a2002060c155224d02f63d687d6816f131484d4081a3ba46ec57b9119183e085457b91c1095a301c220808122822f7a040c081072e2fb2040caf7238247742208987130a02f410b8081181e039431c84991516301c2548bfb07ea075c05b80c12499075e072821721f6076483581d7008207dc0c691729517031c23d408195ee085c8e08441130e2614250849d17f6301c06381d91fda075c0408108817b477454580bd221e307a28dc7530e6502f654580bd03da146c5f640bd95ee470454584a5181e12b46038441130e261471780cd017a2fb48cd851b95ee477410891d5101221d440788050ed212946078639095a301c83787cd1832150428d519b83ea03b48cd81d4a2e715a424c820507ea45ca717d1dd15ee47042528c0f0c7212cc5fd8441130e26140ec8fed03ae468471784990316063407b83f5005e01046e5514181a24502040c0410102495a8e0d1c1247e46ea8e0d1f3238148fe93391f38aba2bda8e2c70705260e328e1c3bb247d306e020919f005d30568d7857895ef30548e18af7238a305257bcc1b23e6156c57b8c1b98360b3460a4af7a3e62bdc5f6820b183e47f44048875101e1ed4402876b074614f42a78c1903061bc40d8871b0a3e04ac33b84b909c147be37e91ee982b305488c8a8aa4cf12b46035119896a306c887c77b24cd30565458c1f15ee2fb410591fd101e201442383b3096a12cc25284ad0a9a460c60d8bfb181e301c88c8639221e035424983f1182a49bc60c854f08e149be40281830de2079c276851ea4db3d7c1318f04a4cf11044c38985096612942568bfb181e301c31c86550bee17f48719266a4d741c4214526982a605ca933c55b0e65496e148925aa4cb0fd424c52638796) (q (ReplayFast.packedGroup 6 0x115a599c2a5166530ee2098d46966700146744a458442169c97b485d85da0e3a32bc11b05de163411e456d854633da002ccfb0ada34246a78d530b4e00149bc865709aa217468e84891a8a088430983d5216d217626a8d450cb2215e26c8d568caf4de468e8d4f10ba195c9b18b3310ad217642e8d4f0ea21d243ab91a50e5e1b7c30982210b4e12246a58d5708da1c4452290b49667184c11085a71a8a12246a583d508da1c4432c90b490bb353c42b86c11a8d215e8d28d568bc30a8c69b456d9aa617846a7885710ba33fc1ea856d0c2600ec2d5821d268a42dc430886b0cae198484187c919e644e411b836704de09941758cf5066a33c242ec5e10c26023c002803b1a9e16ac3ad87492702116442e48578bc2001459985650ad2113c2c98451003a353c30985ab1876215c3e14c3b8c2600ec2d58237109e09bc1329345011e218484182850556096c66d816b1a212cce2f084590c26023c01d8d4f0b561d6c3a4885d8caa4d14430886921061e74142930b055603cc1674857a14e4d122f0c2d50009177e054847a85ab4de468e4007a5f208da002c2d519f6001c69f88571a121d5c3a486df1aa618440028d4f0b4e135410e85e1109e177c66f45e187a61efc6a28d570912196442645df9a9e354c2d38005046e0994137821d08ca18441e980a90eb61d2432a885d08ea2ccc32c8c3b0bc2177c6624c3b8b4e42da599c4d502d634ba42ec5a716664bec23f8861102a4cfa42bc2d509b233ea003c2d519f6354c26a8d4f0b4e34fc2448d4507a611948d28d570cb20a8c14e8d351a3a1c4c8a640059a7e00ec6a984651a12184400380051a9e169c26a84891a8a46946ab8659216a1c4c1518d34909f16ac85e456f8b5608da21bc2130eee0f3486a918285ab10dc16a84e48adb159c2b485bf0b7a33c48c58cfc8a2f150c59545158a862c7a244c5670ad216fc2de84879a2a10be8c58d3a85ab352c21b8d4f0e92159c3ab85690dbe34fc6ab8d470d820b542438d150912144c2178d450816104c9b18d3b0b2a1002244cd1503fe159c3ab85651476136c87b8d23069605ac61d83251a5910be2df821f0d8216a41e985131a8a4d8c21786570b1a213c34185ef04ca1222243cd571a8e1b042d483d30ace15942b4918b1a7616f424385131a8a0f6c87b93631a4610bc32b858d044621344388687060612268e98d08890f07fc2b387570aca28ec26d90f726c616540b5834722ad0b566a78d571a8e1b0404883d319ae1d5c3a486df0ace15942b48cdf0066107c16a8d15231634ec2138c951946327424484870ade15b428b851509e213bc8ca42d59a8e107c6ab86c10b52159c2b2821f0b7e09ac02985ef10ae21743e5878110da46ec26d83db21ee4d8c691865705aa1a1a599c5670ad234648c58d58885f15a4217854302862cca9b1c5670aca4d8a9c4d1a51a1910de21b8cfaa70f19a440fc11b05dd10de26b80a90e92159c3ab856508f2354c6a38d451a7e352c289889d0c2232dc21b850b103e33043c286e706c64cb440e8d2290a71b2443f8852a70b11bc87843ed80ae17141f6538395e2150c60153818ace15942b48451089e00949bfc59b09a14df61518732a6f7136439853798aca15a49bbc0a50c3e115a9bac66905dd4dce244848723294dc615381d2a6df159c2b2936090ef21dc344536d874e0bba65ec5670aca32dc2a08cbc991f1294647536b83fe07c40b853698eea0f1a9b3c2130eee1bc42a083a1255e4d96915871a80fb1e4c03e5363823a13429b0c3db21ed4d7e02f84028e3f1da438f52858e12066c1c6522d8ed61bc491651fb80d247ea941d28525062c5a9aec77d0dcd1ba63bd86e8a6b7043432d8305026a441e88382e0a3f307a48fc424f80ae093a9acc5cd2681118e15c825a886f02442318436a6af4d5c18183051ae14d5e6ba83191b014d562e58404a6a71df436f93518eaa195285bd0b726894d3e37e8532a69b165412e534b8d8217aa9a4c61f08a94d1e91e8236a68b11ac3278626a687024423280ae8b03160431352fb8c22193c97d533f8122184499f5341866a09728ddc5bf23754cfe2328434a67b0cd41765117a22e42ca940c6b925014cee00e8452a6731004204805f08554cde01d80371ad14cd61488197070d092608a82fb05c2092411d5333807a0da408682870faa420c3f387bf05c215fe2bf823a99c3097c1de826504c60d940b586db19c14cc611d810d222d33766838cdd1a4233e4180803d266208ec2d78d50a663348467c810d06024cbe01e911684931f8c3df4247843e091c12487b8a4c7082c931532d822a19842614bc980160b82442c81111092eee5dd8bc904822d2a3f4c2e10fd21ef2995c88510220f32994c77107994b7e3c087a699bb337468382a519cd33761688cdd0b624c32852c5950b1a182284fc017004a034a66ed30925be0b4412f8ce71a8633e401e90a5213e4ca411c826319b94ca6087911699bb041466e50a586324c3284fcd51213e0a9c699509f807a4b7c6a183bb077a08ec3df87c70f8a1f0c84187ad10da429c8528d550cd20bc400b8025213e067c0d580d31a9211642378d3d263a0a8468d531d8c2618ac1ce9120a14b1964852531387ba1262984c3bb077a38ba97ec2cd0c0d4bd63618686886f144c21b50bf846a34e685f86269a270efc167425fa626) (ReplayFast.packedGroup 6 0x2d061cf83a1168151be1c783aea8db185c229546b939623fc1cf8972a8d319a488d53bd812e02541024a67a77a299c24e8a64a8cf004c00a80f0a8cb1284533546382460de4174546180c610129ebc509175533469e593d69937326c6688509194d326e286850b193550f6286943ca8bf0f6c26d545da862136aa2dd43109c151664e79457893a274aa2ac229045627649f489aca8a715242a08c028d9b19f43b786cca133150c0c190989f970c047e554518bb61b3aa27d339084551363a3875525d9512e2e38606a893082c1cf83c8a88716542cd8646a1a71d743a7875b0eaa45dc86982290456510aa23c347068a056c12d54458e9e1d1c2ad872ea887510c1a5543d8eca0834a1e544383e60e3aa20c55d03b150fe113822b068950f61d2854d0cfa1b363668578a87720dc44a54398b8e18120ebd291073a06040eb54378b8e180a9c7c641271d50d62d1943387b60f5c27f543184560f6c33985a2a85f054c1b1914aa85b0c14772542b8dee062428f54298b5e08daa13c67309c1509683b8504898f131c89454238a7a136aa10c4c709fd507e1ad92aea83b06440e9484381e2081239cc20d149d1b36422884310fe21d43668739227d459637881830e3645940d8541b8aba11eaa0cc7f50661505e2db904a94ef127453b4bc7894a12b45e35415804a007c07854138de6303aa08c15f06954ef625693bc982b305438f540f82d610aa9f1c7470eaa1b7a0dbc1b727c550362a683a321a9502e0f9834a999b333424e8cc4a26f44dc6eb407d806e01f2832d0651c4950262d98ddca80f057c1a4508190c221ac84187c9210208da127c5c5049d501673083031cd94f6e09193daa6af082c1d188869af720dc40441dd893a2e620dbc22d26ae35ec1808dba836b06d40ee81b6a80700f411b540189a6426a9d2d3e700d219149d253ff981a129454453fd951e0d4c53e53fb94da128c53353f980ca09729fbc3051c994fd6880834aa7e74f3c78a53f18aaa1cba9f7cf0f27db106c6c34cb9998a142c65c53eb98d2127463853e983360e3a058c0b11e294f9e034825aa7cb128463853e3a6ae3642561cac3093a2aea9f0c4a518e14f7e1e493dd910a1b3a9edc37905dd4f663b2867d0d993aee1828ebaa7af05942824035806a361a86ad18321aa4f12829c6c320a502d609084d081633c442308f0a800302d400080b0a7ab108402f9354a1c311bc87053d38cfa0d747ec53d19e16119470053cf88d6380296fd2df026d4f3608f82eca797017c20253c98cb60434170534582460bb2999c18b02511cde1138736a17f16bc85f42498cc2092288bc03b222d1f6617e933287a70f4c3ec5275874249d292ec22b24b94bd62d492f4911f083c44752b38b4e4d1284ac03d21294a2e106928a97f707ac5fd509da566427283fc30520fd4e7e259939ea733048c9cc5395841a4e529c0c54327014f1e01d8236847300f411c46e987761ba28e7c55b239d43661dc90d8a37709ac8dd5291873a4a428fec20b23f947be2aa91ee90f7088443d486f843a21ba9e2c777078d4f0e0958b3292f303948c8497192f212844b853c1a7824f0c4e28395122d4f0e1cb83a311e94f064d689e5073a23e29dfc40f1e114ef62528b92a777023c3098284a773149422a53b7887e03a424a4c1f8d72307a9dac5c70b921d82231c5cd08c532462a98c90a7671a8c19853a785164a12648c4c527652b065608aad094a3242555d3a715554ece0c88536958312cc2508ac0a7631d543a7867522ed4ebe2f485e312714eb60338402a757375c2089020a753185c22b53a7896612c42508ac2a74b173c20253a380c6081255ac4a90966128455a53a1896612c42548abaa73f12b425a8c888917037c319848aa73b4e7474182fb1cad4e7618982fd1dc9223e1e290eb111d4e6e9cd939d081e37629cecdd32737107420890228f27469487f85b5257501d63c98074a73307e40fb93978cda0bba9cac5430af14afe28592bea7273ff42308ff695e70e4c1ca8af2a7230b4c18f538f8c7a168a9c6c0a30a5a11529c5c7470e9e1cba5efc7790dbd2ce62b28bde965f2cbc2518b38a703060c96352fb841a06c2963c20d036548ce1059232a57f1dbc93f4d598aca2c6c2a68ca49a070c641828d02996f159c2b2854b0a8632da59bc5670aca2c9429f8b369a4b13a49634d19821e0434692473d8a3e1cf43c548338ace1594333c66709a10a260ff81f125f204ac0b892f90ace15944198d450cce134414492b71a110a2608585ab007a0a2495f4833a5f24adc68482891066043c01e91171aa520ce68a805d19d220cc68c8d58a5f3351c67d84d90ad6352a97bc6690d3508e61868238a5e316dc8e6c047047934c63b791cc9a5f34bc68183131a3d34be18082fd1a09346624383dd1a5d20ce01f8ce885131d243ab85db06320c3418082891a3234c469483350dbe0d92144c301061a0c4c24385650ad2351c2098d151a6a34b4691805d066a4d049b7866905da0bac12b85931a8a00941b383770556115c68e8d3f0126185414483650fae1af4419850ea29b0a2c94744878ace15a4243484f806e213a87bc33506c942f62ae81d2a16f00fc6acc105011534be2ed84229a2313442704cfd866a0bb400f934099eb00f409a4cf180a64bc266dc26504e2336a444c053111132762b285690136)))) (q (q (ReplayFast.packedGroup 6 0x83c3b8927f079955263008654a373037c8dc554787464f92aa2c7b310120f12aa1c6ab0d52168aaa0c363215d54fe35686deaa7b18049ae55398bf254e2995c76f06ba4cac95f553b8892126aa9cc5ff21c554de3bc872ea7ef37bc1828dfa9d9b4fdc7665535804e1152a99c1790c4954c627e8067080d54be3568504aa5b174c3b04c4da5563132a95d12503a554a62f18b58aa4f089c1625525803200840455231a4620d2a333c4e50cce1372201c0630805548e10783ca989b31841c98c4ca3ff083c8ff80faaa435464249551f82860752a8ec08b00b2017c24c551b8802546620380630f99545e02f808aa7bb4f741e65515875a1cd2a63c61b089d0cc640588070fea1feca638330aa271d0c3a686e2aa231a54a87c55f0e6954362fb85fd21c54fd60af8c1f21361fa49fa54f38d2a2f7aa6dc5fb0bea438aa10c01d08a904e60a9834a82670a246a740038272000c0995407821e04347dc4c75872e2b62621cb0b18860e7463a53e795b62e0c1ce8b6c8ee71dcc3b48c7ea74b536c7f252558d625082263c6b1098d489e35c94068fd3175c9f3422384461fa2221cc07088530de1df9254984b301c9134b6396c630dc6128c6a986f0d541b08c36984b0d646124c2fa9e6308e617835906c2308a2e8c5d12749538e9eb94e2985f30bc1aa8c5eaa1732842a18b1c9c6f3d9c1308f0e88bf117c235845d1c6d54267f3846b1c49541e3b785789fbb11747ee45178a2e3302a82c03b015d540e13c95018f9e202a818c617089d117e720845f20614d6e1b4935aa9ff12c425484a1196153f625189f8a9f7059410254f98b8e191a962c3f1183d1a2e962868a891b173c24693caa2630174a765043814614c40ce4f759eaa3bec1328ffe9ed3395473282651d493c467078e0104ca38fa6cecf691e22099482141dd83ba12ac8984d959b3a365413882631ee93d662e882589b933d646e482631dfd53de4ee84ab139953d67a48dbd04c63bb2a79cb79171e0d5c5b04f858b8e16d43034dc38c22184c7c24b6397362dec1ab8b629b4316d4a1c4d8f9b423bdca798d8e9b43370ca7982611b41370e6e182631ea153ce13682671d91378e6f18d9b04ca36220eec1dd174544c62518b929c8b11ac22e8e449bd342e489893ba9b1b36347bc8f2504c637a26c6cd8d1b1e09946d04d8d84e23632a6ac213041a2b6a979d4d51911379e04992f29b3b36746c582651bcd53c670282631c293c8613682631ea537061338eca8f73015c3dc4d6d9ac609946b64d9f9c0a09ac6fc4d959e4209ac7624d8d9d9209ac7924d8387ea10926bed4f11b2a36346be82691b0536566ca826f04c2367a6cacd951b8153c6a78827304ce09b476354f1a9e23af41358ef4a9e309c41318f4ea9df16ac2d79046a9db174412d4d9584ca3652a75c555033936c632c865b1b6153a67898ec104d6361a6d4cda904ca364aa73d4e71b9a36141328d96a9cf539c781826b1d7d539e13182711eb9539662d8c5ea9bb0e54a6e54e3971e142c5c453d78a1a4f5a649c49d19253b5e5c284ab171933162f485e719893ae676b826b04e23ae276bced704c63cd2a70cdc7083a3ffaa6fd07302ed491e01e8d76815f184c0479247015d534ea6984ab0962315aa6ec18124c5536e2078fdaa7cb060c2a192fa98b34f9462c8c5ca7cb12c49f254d98a8627d2a6bc775079953562518c8298b3128c62c54d398d212a462e54d183d607ec08444f58d4213d2a67c3d7084953360648474a997049c270548d8516063c1d3838ca3831bc40c185470a3d3ba68e08562999b06547744c55a91a33325a1cb43072e0e8c5814b4396860e5462a5345871a4d141c45435875a156244cc4c72869200e9fe8aa68ff30ed4351835305a622643fc880329934ecca63c1e306e553162a8872ea26b06448f3502d8a164f7a44ed135205a22742369030a9870e6c62054c19506128453f54bf894a3162a5ec88527b152ee55383a514f91ff63fe9290a973015c12854b7875a1d3c3a385610e654ff69fe8a4f073a2a52a5ac62325492c4e1cc839b162529361cf839314991ebe3d7885ea96700fc06954b1830649829fec3970746293293fc88524fd3e767458f9d06023bb2549caa309562a6a53cca7927fa2a9253cca9306ba0d5c53c4a9395260202a57d221156a2aa2a56c4b5095a31a2a55d4ab07420e8c52554ab94b60e7c54654a989422b1a688c54f1a21529e08e84daa94b44049c384dca947006401380d2a9430fd403552eb80264baa90ac74f0e8e4852a3bd47713de12a4503549f85a6075aa14c03b285131161cc8c44987f0e6461f549d8522029aa4dd37522021382a4cc03d1d41525e3b883c8a92b150c63354938b9e1022774c4cd0a75396e72d83051dd1524633482eca91f039424a4e8786063a1aa46c4ab094632ca9efc77127bd522e071806a80f300dc03c54898992140aa43cbfd0a822fdaa42c3a51901520e30c829aa903173c2004fa785fa3e9aa3fcfd91d160c147ce5425a8665092582c393073e0e84582545b8cd2516a4ffc9ff28fb143428589f2a8f71dc43ba8ca6978714342858bc293ff28cc28489fe98b714342858c5aa8f3142463c53eba7d6128c2558c62a8ef128424e89eaa8eb1a649c553d387424f4aa39c20b073e512492f81aca8e30e7c1d08b42a4c3082c1cf92612891) (ReplayFast.packedGroup 6 0x49c84d54ef813a027c31054898d5a5222a64c7550e8e1b9a225c0e9089552d6a778f150b4e3c4a349c68d0d26168aa49c4ad1511414e78d86c31e3d413e829904ea8230efc07380a30409311e1d28c46a7b31324270482388d6383a245c82309151f9e3f38e3ea77310242c98456a7671614170531988ba40ba98bc5250ac54c462b1852509c13b9e66685629cb3396417e8ee687ef0f5c1fb958098cb142c6324a77978e29da986cef50d823be25e4c36917920a1a225c44b0f994b9e31c9492a5bb1ab428152db85160b125e5c35917954b3e3bc957aa58747ec933524182a64fe28f4c6b92821461632e8f16a23f0a4c84ac707071d092e125918a9d130a741624e45803a00540454d558c3614ac22a4d51a6020a7c1c546038b2a16343014d4d8a56531a6a4c16b236a46143044d438cb221e269ec303062a0c6473d4d339a660c041898fb29a673a6417d8e889a5707ec0f68087028a05c2690c6af2a81346e1ca91da87fb18e41fe84989a0f447c34d4afba59e2c145898afa99f3159c9204ce789ca4ee42704ce18cb2043c96d4c21857e096a5e9c0a924652efe0209564977b184422e862a97771dac0c1854724c50e6e3b394b482970e6c0a54bb986c243425a2c74f0eb61d1c9da90dc90fb21f47214969939e273401741a18fda068248fc46908ce3902440c1152ac121f6235904a8fcf11ac82347d58eaa44c41a447939ffe103c7fa465f84520894154465d845a55541e1cfc106023aa21e0c5ab1fc90ec62358e3a85bf391481f42dd8b26162c30242db8b2e163c30242d98b32164430242d78452549a125d09b20e1087e60f87e9244d06861ae83a10cfa0c7a089d25703a1003e0898d0704be0eec1de83bf05b6003c0d08d3305f62eea0d0c00f05b6044c683829f054e346c6738d512272420c3df90b328520c0418182f519f235546708d2a801f0b6c0898d0707760684673803b001e0c0418182fb05ea33e46aa8d331a56338414f8d1b1aa216bca1487c70f861e74853824b075e1c34396821f0fd5092e6a8829f1a36044c683803b033e073496a821f88da35220d0c2a1054e2ef2007c2db0226341c1dd83bf001e0da468d9301054234f46a88ce70c2211942d790b3262e47a43e3839d25cd003e007825f0226341c10f8d33053e0a9c68d8ce71aa24c5c859910d0f7e06841258241123e1e020d0c1131a0e0a9c6738d5121661efc14f8d1b221a4c5c12f821f077a25a43c082431691003e1df83bd04be044c68382db0342087c00782d705b22ee416e8d33053e0a9c68d8ce71aa20a042d790b30f7e21341228b4885bb0b6c08a8d43077a0b5c5e587530e960e441cb8bd309ae1cc20d0c2db0226341c12f83bd0342355416e8d2b04c20c945a442dd85b633e40898d0704be4c4436d8d4d034f099484a41a185b633e4086811319ba341c12f83bb076219dc2d8865b10de1efc3e387c50f86420c3f187ad10da429c16f8329064e04bc0cf81a9034e0684699829f075e346c6a8870d06da184c9dd95330d0a0abc156876d23290b6e0898d0707760ef4690930d25ba38bc6a1888119f1044e9618d2110fa097c1dd83b1077a1e4c6958325054a339c151829d177e34cc6a88d1b18420bcc96983c107860abc15687d50fce0b6c16e81130222197c32e91948f271e4c67c92c31a420eec0f781f705460a945df8d3303a2339c17e81a915d521f643e92c31a4121f65a282a31a661e4c67c83bb03de07dc1df82a5177e21f46734b45968a4b0c6908bbf85460a745ded3191a652d1669583bb077a0efc5de8bbf06aa2d1260ac039035202ca574c5af1a7250a243ec1d103522ba22f6c5bf0bd91fe60a983bd0ec20d2c1c293988fd7184c31547b9826613923d7c221011e1e02325c21f0f710dc69b184da865f1da460a414b86a60b4c35186f30eca19f4a6487eb10fa222c9c8831d0d961c6c38c803d0b4e052c3ff929106e60dc40c286130ff2192c09887a9214e1524313414b8cfa1bcc3b282d306a6532444587190e361a8c43e86cb0b4e1fac9c893d9063a00f43fa832f276609942df814b0ff2192c2a6850d02621ebc2f654c98fe21feca6455a18a9a0834607559f8d2e1a3c2d14d6f9aca35bc1818d60ab3b172c20041998d5a488a0cac199032955a601f9568ab370554accc21502e126164c2871aab2f135489445078a0e1262acad5790b46111c29c559383361c241c55591912620441e5558f8b964b92ac6c6ad224d562e2d98654ab132214365558790c242b2ac2c46f21ad560e1f880c10eaa124a0cac195005d560626385a2aaff1df43b095252af155f631c944aaa6b54d42d1557b8c72536c3b0450783f6141a906c19b241955e638087050b4555de31c87ccaaeb039424c55738b921ac42d155718b961822ab7c2b90fd155b63be8654aad718e4a8e5461891e5182081c03f21ae123c04d852d040a040c0695569813600baab3c09501361f32ab2c11d005d558e3569128aac3198416f55158ac254528a5c07f2295557e38985ad0c4952be021805d01154886a579221094a320aaaec3bd0d5e1d829a4c0a5269155660349558aab717ec2fa85a2aaab555418c83031cf955662eb8404aaaf1ad428255559caa0c1476f55538b26162c30455518cda0baa43cc5b110f1553e16987f6aa9b19bc3358760aa9719943318760a4ff)) (q (ReplayFast.packedGroup 6 0x37c1e78473293208ec3df8829265a13041f083e308662132239c3df2082136401143df87b640d41e982d11e1e0f6481583d72042037c20589290b1e0f3c2cb85b1060611cc75083df1fc212ec11a826f1c6e352481e44bb87b640d433082d11252163c2cb87bf0f8a1f8c436888125ea0c9481e8d491ecd0f7e0b5892887a73c3c1ed903507b240ac1eb902101be0f3c7dd83df208211cc1e9830f135d0f4e1e780df07ae40841ec902b07b640d47878fbb07be410432c85b1043a167c01682ed05de4a041b3920d12fa26041f083e3097a0f4c7ca82a11c7600ec048923488e719642d8821d007a21bc08787bf0f9220a426084c307c20f8c3de843388661e021efc02309b23a84787949901be167c016858f07ae0f641ed82ed05de4a0490683df25ee11cc18683631fc111ce1ed83d9241a40d481583d720420f3c4c0897d09760f8481f821d0b5e1844944823a87bf3c3c10e83db206a0f6481583d72042008c06f83cf0e5a3fec81f83130b5e18444c0897d047612ec1f092888047037c20589290046006c0458f0f2076037c205858f0b2e11cc7f085130c0e1824a1983d712f240841ef8e370596461a289cfe10b3e163c1ec83db205640d481e851304de24dc26d934f0a6644bc34d447392520f6c0b584dc81bf210406f81cf87b6273a06fc9df108211cc0e780c5095a22ea06cc0d901be25ecadb8946839f277c42081cb1e1e073c1898ea0839f277c42081cf1ff5277e4ef8472908311cc42089df87b20b7a4e9d5ad17c1210622c89290052006c1eb83d901a60224a47947688e73c3c494859f005a0f6c420847312ee274c48189df201213744f1816b14360ea417789e6a01319dc481839107b20f6c3968a1b0ac6568490686f3136d277e4bb892907b6277c607c16b09c1274e1d68a1b074e26dc37980c70722084c4e98677181e14f42a095b11421274e063897707220f6c4ef834d28464352239c84113a60f641ed855d09ba072423949d390823c3c1ec89d30ab60a9c23c49e79fc20bd47dd49d393a647224f1c54d2075274e1c889290b3e163c1ed854f13a61a6c270812b02d6277c477898b13021da49f290e72729277e7f0830f2081274e2a783910b3e00b41ec83db205640d44e9867709b23a844ef8301061a3eec4cb8fe093bf23bc4c589810a3256824e9c3db12524104270816b1fc21b9418789730112180445d84b5130521064208ffa939f050c26e48419e1e21044e989cf12ee156c4ef88ee81bf035c06f89d79176253c4bd49d393a6275c4bb49df9316276e1d180c693af0f6423849d39e1e273e1838313135f24a47f0816b1d41265e1b182ec90830f644cb88412055265e1ed903490833c3c42089970aba25da4cbc31302863a82420c3d92b6240ec2898841142124ce2d7903e926300dc2d78d39046d0f7e49983df126124a61eb93ab299e25a46eb8f0f132e26bc49449b389c21cb426e49af84e226bc81e499787b640d41ec902b12e6167c016899705da3eec181830105a6410475089b30a26136481d49cb86b624a24d7c58f0b2e181c30482c9201d25a62c7801b047923ee2e294b891871d3439840c79186031c4f3802d004600a400d83d9129e515c47d8968929f0f5c1ec948e918756f416780c713ce008c00d802d0052230c4b483d911f7156c23848c39186572c24f89d289e7073427040c7939e253c4ef84f311f60f64ae589d3094a230c063855d08e5264e3008422929f253c1eb83d9094657224a7c4b511852106068847289e726bc27989e30eca5714ade894f07720f641ed820d0a9a264c2bc8841108e215495695b8935f56f44a783d707b218bc319849313a5264e28595c113ad13ce80495bd129e0ee43b4820d0a9a50cc4eb89af13b6060c37889932b8649bc4e5909913a618cc42a84eb09e6424c28f509987ae0f64a4784231186180425a89de932750cc4eb95bd129e0ee484c814d1326403e35791872a814026ade894f07ae0f6406b80df2b92230a4d7c9cf07ae0f641ed920d0a9e14cc603874f03ea126c4e989af073a15340cf870d07ae0f641d7900908fe403a4e7c3d7139e5164ae6897913bd273e4e784ad118557364e783d707b212bca4788c2ab970f5c1ec95b2ab93523c4e955bd858e56f2ae3cd3d1a6553c619e825c93670f641ed89b3241a27da6cfcd9f04e253c29a7c3d907b64d3aae2c3d707b61a8c35089932502275aadec2c92b79570e1ed850d0a12278cab189d6ab830f5c1ed95bf82aa1402a19c6ad286556f6adb89d313be129c46155bb8d2a517a16dc3d705b6108aadbc6452b6d56e64d786f1241a276aadbc3d707b203bc24d55b582d61b92ad9c639092556c60c88c06a0af03bc82b4ee5862a3b92844d3752202048c844518f8d5e0d148c79446ab5f0d8c93453d1842a49e278ad3d11e2956b61d18afa97c32bec5828be0a83b0854a0e55abaac644048d34eeb9dd60c546994eeb9dd6397417f8e4e9dd70bf418b8eeaab530e9c8c955a78ba60d22ad2d40d15b9568e56f940d1739174e2e986b925c952760cb949cab03128c5c34b578a7e2d5aaaac0a308ad14be29784e2a30b55548c244438a9e110a759d40d1491210e9de88429d073acc72b83031d0555ee3579298aacb150c86a5561892e092aa58c54329613c2e78a845d1e154c3e2c5930eaa6712945d15527a3d2) (q (ReplayFast.packedGroup 6 0x142cae584a514491206ae083b30a16237a239c3a317750f8e0e581c52b5d0ece1f18a1d076612844f9443991a6129450e4377842a07440d1c1f302e500b64b481a306ee00b2219c419204500b621c81a309ce00b41ed850b0a12285c4f584330d2a13842408601142612d4465894f08e6281a240c3d72b6a109a219c2d1234e266c2198563028608544bb82d32b5226da219c3d907b648344db82d312ed0dde1eb83db08660ddc23284f11c710dde1eb83d907b60dda219c3d707b640dc2749024834757040d143b387c62874a678089094a234a0d1c3b3097500b6ae081a3005a24242ae8a0b07670f8c24e8a1c805b068c1d9802d01b303642ae855f14350366481855b123100b60d180d9090215fc06c83b3090215742858a17005a25da1d9c0d903461204345870f0a160ecc5238143042a07440c787bb13850ece38780d903461204345802d1316050c10a81d1018e063c1cb896c805b167c01683b305da050c10a95ae876710cc1d9831509b2144a3ddc397018d1c3e06c81a30902157c345c50b122a15fc06389190d2a23bc1c988f70dfe45a425589108aff031c1d088ee87c30e7c06341a38346142c1f044f189d238d21f0c1a32b8251f41f084bb941610e61ec847487c312b439e88d287670f8418984328347570429e83d907b60ecc0d18a2d041a48342a889bb146e1bcc9488769073a075c3fd812b111645b433b871a83470ecc06c81a307b610e42748e3888730f5c71a41a387ae0f641ed848103460dde81484e92039068e0d483d7034613a41bb84d91d350dde27483d71e12409c18a837683470f5c1ed84bb09b2407c0d1820d09de13c42bf8769074a02441ed8f0d1a8240e401d870f109221e43df8585102a4dcc21c457f87b63c3481c8315007616c43458848897706a41ed8e9e89030f5c1ed8ff909d23fd21d9c4812b820ecc50e83e387ae0f641f1948f11a50f8e25a95cb145d0ece06c8481018e14242bf83b307c6255c4f784bb119e1cf604494ce897712d41648a2087c756dc4a788b7096a572c4af43b38e7a0ecc1cf89d68767142429e83d707b20ecc06a849513de12ec46743b38eee0ecc106818307960f5c1ed880f100e079c1f184ed200d1cf6106853d01ae146439e8a29096a572c521473d876608340c1853d07b6156c34a84e102561cf43dd87b3035e12d40568a132b96281a39ec3d707b613b4278901e8b2f4ba4a91457f841a14f4512894f2b6e237c4b180d70a32291c2ad84ad142d14661d9926f09051206ae080d90afe156c24080c689770224212448187ae120451984a3094228bc4c989f289031ddc1d9820d03060f5c1ed84eb097611fc80384ed0a321202275c3a3073e262a241c80f23f9120625d83d707b611fc2408483200e079c27588548aff570423944bb87ae0f641ed900509d2402a239c3d7093a282c28489eb094a109404488ca81b357042cf858f08e61af406c916d0e5a1a6a06cc473039a0364285890881b30364239812b072214f4063835d0ee2082c1e4880f0f6a142c2cb4473872214f41ec83db08e60d3425d812b039a031c2bf8363122a4f1440787b5230212f44e1920d147515fe0e680c702560d341c8853d0afe242410595450b2f0f641ed9181097a26ec9068a2c8aff031c1c8853d07b20f6c2bf8bed11e6082c1e2880f0f6a460425e898f241a268a2bfc0c7072215fa25ec20b030606c225dc473069a167c2c7916d0e5a1a6c25d91a70b2e0e4406384bd145a1cf44d1459781b211cc8b686770e5a167c2c7869b0976469c1a68391018e165c9b38a370e7b15fc5f64597a6ce26aa2bfc7f1100e4f12261c6f10ed61c6a25ec3d907b648342a983ae897745b42cf858f0e5a1a6c016899688e703642cf802d07b20f6c25e847305da0bbc90684bb146655ec23a85628977130c26c84bb0afe0f5c7ed830d1d3512ee1ed84e909763c341ed830d1d3d130e1ed84c30b2e13a481c459787ae409a261c3d7098615fc1878fda8aff0f5c78444c387b613a425d830f1e1912ee1ed8fde88e703641eb83db098612ec21984d90a260c3c239451387ae0f6c7e284e91f85130e06c8a33234e267c063834f1f3d12f606c859f0b1e07340e385530abe45b434d8677097a12ec51b8a2d2b5e267c063834f26cd12f62cf802d26d912ee1eb83db07c210cc18684739f4213a47d1443387ae0f6c77184e91dc10f861eb83db1d0213a473f43778076350a06cc377039a14f406c95c112f903661c8859f005a0f641ed83e111de0bbc90689810a1210cc0c1812b07ae0f6c4b994cf011222ec10480d903621ec41f1878b09da407a219c3b3077256f44a343e3906a13a4278873c87c30f5c1ed8fb909d23ed21bbd16d0b3e00b42c7872d09b21a6c1f082ed05de0ddc1ed83d9241a26041b3943312fa0f8c27484bd07ae0f6471a8f091f1e407474d803b026a02f489043e393160f6c1ec920d13021bc41b383910a7a40a47c98e391e1a448484195af018e1efc10390b3245d0f861ed83e107c613a476f8e1f1cfa00eca03931b0f4e1eac41487c50afe13021f1c3d71f690f861ed8fb885970b2c04543df83f21d821a2c6af0689008e4b4802287a741f46f343cf831e0e1a06fd0832b0d008e787802307a60f7c82080df0602136475040df9e1e24cc1ed903507a604543308f0f043a0f6481583d72042) (ReplayFast.packedGroup 6 0x29a239ec01b0d2a1d34a9c8bde8e1f09ac1388ec28e0b072c380c09b240d14ce2e990ae89cf16fc2d582650bdd047618c886f007a425a08ac01b01da03a410085690efa18e408a811d0b425534aa5922909c1047608e84e70a65192e3b59365078d14ce31c877d0caa006c31c80e501da08042b486d5220618042fa85fb080e124c30d95352ab655fc299859f8e0a4eaa299c8c5095a27a2273c01b023a045431c877d01ca07ec32a86010bea139c21e85332ab5047608a80e503f6563408e8533aa4a456208ec01b03f654bc1fd848f06c6558c0ed877d0ad2080431c86ad0ec2563408a834d01ca03b407481ed03ea195491486db0bf6167c0cc929f2af2547401f90bd08be07441c8811d278a201c3fd853317e23124615910f190d14ce2599185150104762998c56822b006c31c877d01ca03b4074820103f607b42b481150d5a558cac6952f2a9a123c32587010e1e033ca8e802f023a4a7a380d525253e1354238464b83f604542b486390efa0804ab1954d2b1a1ab407280e903da192c380870f119212cc4f4470f80361df42b482010c721d8432a85fb0b3e0664aad92cf075e1874154470183da03a407281150c9607eca97848f08bd192e0699207007e4a7a2c7c3a116590f8e2b18666834b0a7c1c7419980361c0c383955a822b006c0cc86390efa03bc1b180ed04ae0d3407280e9040207ec0f680d50ad20f8c32a86d522061b6c30085f50bf64b3c374889b0dd61be4203859f0056549424984d102e210b422a812b0ab61cd415383910b1e045433c84eb0d160ed43258181034a536403988bd2a9e23420d2c181124a1ddc0d294728d17248c45f8073136119e645788e500e623f2325c4eb030206c43d887b3106a202490783c513b1163e475896b12de22e43dd84eb03021ddc2cb41158456549433c82291ade163c6c581151b69163e2c781a5115e12cc47e41a5876a13ac0d285431342553c515458f91ea150c4de43e38c721df432a801b07c611640cc86390c9203bc1b180ed04ae039410081f501aa1af42b491030db618042fa85fb09ce101c21e859f0b1e0d9c381955b22be00ac115952509a20e1c1c882a70d161eec39e864b0cf336c46dd86611bc1192e2c2864b0cf21c043de870e8e03392470387011c2d1cf6a92856b0e791ef620d80f71189192e4a088e100e6280208ac03b0606368c6f68dab1bbe378430985af011e0f442e281150c951eee475854312fd1cf6115870f1ad636246f28db300760c0c43c470f8f761c3c7b98e470e7a3c723ddcf331daa386c39ec26301ee22ca387c6132266380c708870184c624c2345d5250d161c04382c41b081a374a380c8c5139223f450089f113ea082428c468ba75645844e4458f887a1c2c337858e8b3f07ec0f691bf2629163e1d780ef26020aa423784da87c7066431c80ed01d208042b4858f220618042fa84070926186c22a4199803606641f187050e02556c2c7c6392ad915fe1ce8bee8a6712cc54d44f18966294a1f1c3e30c721df410085690ec21aac273419987c606642784513845608a4384838e89e3166427344eb8416082446044e78c721df407684932a92101a1f1c6390efa08042b483e322061952271c4ad11650f8e223843b0c721df407287010dfa1c241d783e30ca912ee4e68481895a230221cca19086312b447043e38036556ca51865e87c3006c0fd80e901da05dc5df817287b71df497643d98ed215e21ebc6ff075245a21d9c2a124ed0b6e825903308ca390a0e7d393200103662ad84e2818f1dec921402d9c9a39bc1818e7680530e748bf402388621e0200dc0232b8200b4014801b0b3e163c1ed850b01b2245426d84dd0256020434d934f14760f849f287b31012031c9e2835b127d0366014801b07b6036426d84dd039e239c33b812b11de24642bf80c707b20f6c109941f06b6202c9b387ed121a0c7c90682d111ee469c16988f281b303644ed80c7073e073c4c540d9805a142400d83db01b2073c26d84dd0cee04ac0eb8a0301b2006c1ed84db0cee137409581d7039e0f5c16d899314850b6e25a84a311c6253c51441d78a8608343b49164839f006cadd40d9839e03643bb80c6839f006ca2f40d98d2a00b400d83d907b613740e7920d180e14cc06c938702f61bac2a691a71316271c4d582d3029a1a9c4a1837306a250643ff41cf805a14244fb83d7084610943008089147212d446b40d9825619dc1ec83db241a301c299938702f61bac8d392fb0f621ed43fd88910e36262c4e3906b135500b6014801b07b20f6c48484db09ba19dc095897d041a00b434a8a370a9a1da41d29165145a48344dd938703ae469c169899e805b27fc1eb842505b60224ae584388053073c00dc0292b82006c1d9802d0a12031c05482130eee03641e6880f2b961ed4a3b855d0a9e23fca35938113ed03664e589728053570400d83b30a1227ec25a88c707ae0f64251948f13dd006e240802d0036260c49d873d11b600a42568a12805302a429e855b0aba153c521891114721da40c180c706b6498200dc3d7003610940448029096a15744584029805a031c054855b0a9e13ac25a88e31776235a00dd5c10766142c0168029003612ac50b892d097625dc48180d903960f8c2a9916d13362844063867706aa4d9a25dc19f0e7a034a240c3d713261cf4ae083b30902))))) (q (q (q (ReplayFast.packedGroup 6 0x6d4095884891c706bc0cf93c10a3e089c4718801101e22448fe89ad0de64a443b4820d0a9a1c6c473896f293e19f44c88d2113c1239e182896e91c71ed40d7819f2782147c46bc2250452235c945484992d634f44248edc91bf15343db48d980520aac112822926460aa23dbc76b0302089411486608a3f06bc0cf93c1138a147c0c089e5044a08a43bb866191ae498a28fc5430a9628f450c851f144e148625284a311c20b34520451f887615ac80641af845608a42898389070e2364375817b031e06bc4f28941135228f448b83550a3e19842a185208cc320f440890d08a3f00a40d7894111b226a41208225044e3b0428f8367049216bc890908310c22ef20d7c8df035e08ac1148387031e23e41d088ea8c4708941138ec0835f00a41158229070e063c46f88e311b2239c12081af0a3f089c7b641af8a260e8c4ec8547074a08a411282a9049206bc27582cd0192277431189cc8493089c1148f30835f08941138ec10c26089411482a9015208ac11385af1e7a144c4ec822b04520e1c0bd83890dd60d9c124851f107a1edc0d7803d2661092633090790491239e4c883a311e1238e49283a311c9237e01488df11b6090447148df845608a41c3818f11b2144c11289911342237c47848e3845608a41c3818f0a260894492893511ca237e46b8bba91b7089c7aa48d98456089c1148389070e1d34a0548d781520aa2466c225044e08a479782631da1232e1338ec2918f45d449048bb8456089c8ba483582aa54ba194c6950dc90c9e1b6832706524652014c029059220d245ac77d2a9122c63bd8654906b20d401481e3116200a40f188d9094a287a458c4b50946233241ac2c700511a8e9d785e7147d0e6e112822705af367c6b68d60848f08941138e0b1bfa098c6b341e381de191416b4029848e078c4748029129a0894114877707362594196877b12960aa405494dd0a7a150c39986fd12b50e6e4a68777048e078c47483a30a9a0e6c4a5851312b62eec054865e8737091c4a681e311d2197c05494dc848f25340f188e9041600a41128391048e254c4588965065a1dec4a5894503020e6c1e2880b101e201c3f687f510fe1ed43fd855b106a1a8c39786eb0dfa0dcc4ad83050602150c79146a3929a1ddc48d8945073608ac11282270cee1a544b092bf12b247a44a4836505a61a8c9538edb04ca1b2a41ac39b0456089c9f2895b0dfa20d439748b183c61c34458488781be4eea123c029059a091c0f188e9116a02b444388b192ca23a44a283af1162144c4ad4887872225340f188e904160cb44a5894524660e6caa2424783c6152c47441e383c614f40148247116e254c2a4853f12ca256c3bd86fd0e65091e0f1853d075a231c4b241e3918a252c01481e307220eb44b28945048e0b3445a42478de625341078887101221d489f89610efa12cc252895112aa18048a241e380520b3445a865f01a212b44a9402992ba078c014824711d2545445d47ff8456089480b8f0106063eb2123c029065a252c0c0894d041625743ba8945073e0e6c1e4880f0f6a1ffc0d984b50152091c45a47ff8a7a152c2a1895312b6078c01486fd0e5e1ffc4ae432d845608a41d4917a8053078c4a68965065a23a410583a3128a221c40788070f6a1fec458895b0a26252c1d79291005221260958305109122c64a6820b110e202443a880f100a1ed440587f507360e8c11381830a8e1bc4467913f0362147c4b0830509723484ab1894917da2562437c54709790cb61968945073722c44a6432d92ca257419682a710de202443a895d12ca2534462894b072e232c4a985490735232e4a2894d0aba232c469c54123a249d2465d13512b521be4b2894d118a252c1cb936912b90cb64a688c512960e5c9b4886f118a252c379894d072e1dd4404887511961c720f1c95d03c60cb2449c893102247f2467c54709850cb64a68965128a0e8433b8213065a23a4462894b0de6221c40488752256232e29e88c78a8215244ad8953032203448f34887929a0e841158227110e0d341a79175129123161158229074e0f3a196c94d042625944a287750a9a12d445a832d1296144c4ad936711630d6c48d432d929a25944a283a103021bcc196898483c719dc4a6895d0eea22c4474820b03c60ea44a589450962254448d835b1a36202c43f869512c21794251932b0d9625544ac869d0181078e458895d129a08ac112822922f60b3c0f182a8917712ac4a948b191620b3a45bc0d10cbd22c61d6888b844a08a443cc0c5055121be11282290c460aa40688952909308ac1128d331e0d21067b08f0704c63742289c19b0a2500a61d1854d041a00a4aa392fb1296256c0bd8512906b19dc34a939112c2252495f91e912b11ffe37e87470946255438cc43b130d0cb605482cd12ba091e25184b112aa47b44a841e38eea02a406482c712a623a44a5854b29b9061e31f82c4830b558c0aa84d7030a1b643be8173197e086425a8ab8830b300c34b86770d5a53cc661876902aa14142b38a0d0dce0d341b18b9718ce30d41d0821307921ffc65f818511320fdc1fd8c87094232ba0c2c80910ea201c3fd880b0fea1fb4507860f219a313c16986f306e606140c3831d06621c640f185af045e1a94123832c8fff1ab42588c870182128c65747f18036536c88a47bd85c60e3a3ddca6f0a16) (ReplayFast.packedGroup 6 0x86c11482a91f6202a42d788e5114e53742a590b4856300a41208924855b00a412082ad055e0ee41b583270eee2492121c213041a23e20d7c22b045200448bd8225035e05ec0ef82a90192090c47a88af0312129448591ef1209090e0bd822b045200448bd8181030622fc4de84a523de26e20efc22b045200448bd81df136a060448041df895a077c0c088af059a10e20efc22b045200448bd82b2835f00a40d780d703be230416682b483bf00a40d780d703be22bc166824283bf00a40be81af23aa203c3da88070eee089415680db01ba035c0ef822909020ac42a586608563089c0be8029055a08ac79d82b1045200448bd83b9136a0db4428869d0271120611382251d7e08ac79d80110e1a086c114845905523d7c05480c90c2616bc0d688a30c56043401e8431a14e1e1a0d7c22b045200448bd8225035e23d44d68777055202a42409262856722fc16684ab137d06be1158227002200a41dc8225045206bc21882a90152528c24082b3097608343c58149069613ae2ad9248897708ac11391e911f2241c8b0850b1a42244a159c7b1100e4b1c1594481802208ac113853d249204e221cc4ab121d10c616682250b22089c2cc822905520414a738d210c090ace8ea88f8835f24943bb94d511ca004401483b904560894113822923aa203c15481e701520524a6e834b0a7a49220bec17d056606ba15ac8d929ed06be47c896f073206ba159c17d035e0e4c1ca88ea8487236415a41b586064af20d7c2291f1105f61158229002245ec0be89ad00520aac167822b045200448bd8923005222fc06b88f5041a08943bd82a9015212944dc8639035e0acc120898d036a203c3d280fb119a08be1cf896a836b08ac11390d117720d341a289c0835f248c01488bf01ae1f843ed87a5100e03ec5dc868b2a9227020bec22b045200448bd82cd137e12ac46c89b4825b1bac37886f328a9024e4d48093112623c2049c8f1131a233c28989a0802304b400882cd11b100460968011085a06bc01482ab044a089c11482cf116e4f0415480a902fa024c47c8917115e1dac06b820f0796203c42387a501f601b433c94e70c02244c0da9507094a142c4829583120d024e0d7802905560b3c09688b702fa089411482a901524f043248459002213ac04988e101ae08bc12180fb119a161c971907d0af9090e4f287a3101a0f141ad8988845f00a404988e101ae06bc275812d116e089411482a901524f0411780fb0f421ecc9c0422f835e024c01482ab059e04b445b817d2782192422c8011119a161c2be8861102a14846f3409389d606bc01482ab059e04b445b817d044a08a415480a9278200442168227012626b446086f30302090c0368073045e539c4e4860113c234c4252850b13a2560c4ea42438052230406b89ad030213ac1128229055202a407d87a10f66235a117c64908b20894113806d119a161c03994e725c62724300881513c221843b290ad0a9a19ec4c2409389d606bc014812d116e05f41128229055202a49e08459002247f45dd880f0f4a237c45f80d701f6233430a809325c61e34143417da78224944a0892311be2392096c011035e08bc09689251282248c49a84bb125615143db88e5111622cc107845d24f504b61178011035e04b41668243086104b621c84ed02fa04b41cb848082fb05f44e644ed80520aac167842d0a2226d44e688c9141a062401480d7041e0ee43b59523101e079c40284b3094a15044f48a0522c218e424991b307e213b4504451188ba4002117c22f139a1204218c9cd059a12ac4ee422f802206bc01482ab044a08a411782cf055203149e082431282248c49588e508b61eda121c02905560b3c1128229055203149e08105048611749e08a19136a237c48042438b0e373a117c22f14320b34218422f835e0b34288822504520aa4a51819f045e0e5c8ea880f100e20243d288750de60e5c3b582130a3e4a9438d824322c11bb60c8855323cd1afe459865f895a24aa00cc805241d00460d78019002105f650c83971369006600c93c1044a08a432f82cd116e0aa421c839702f9197e01482ab059e222c9e044bb92820e5c491401989764f02008c011003223e425dc22504520aa406880c5097500660088019122e197c06880c50871006600891d5101221d400c865f036a034428f4587844a089c936451f8a7a15042a48a0d09c70644190c2152a3d06d629e85410a92242c48080c9115e1294306890480331dac00881af036a1c7438d822504520aa43b5821322c2475440788070f4a2014117920f0486006416680c9056b243c25589008033239405480290556089411388af059e528c06b80fb003211bc7ab82631df9090e1128229055202a433b80290556034406282cf0c92090c7808f8d0ffe006414084e3217d090e12184ad0aa62832121c55311a9006601483b900420894113822900323d6c7808f8d055e0ab4131826510a2372c07d90150d7e022c30088dc845f05f447a41b5844a08a4379817f91ea0aa40bec0d1018a26d4096c4ad117d00460d780290436067c9e0851f11c607940c0817f02fa26b449188ab23fa1534405880f100e20243f687b50fb621d40da873b0dde1bb415b82b5048209141218287131a1f5c3e988bb0022161c1a6896b045e1a040968320836b1dac115822504521c6c33b82a90152)) (q (ReplayFast.packedGroup 6 0xc044b84249859a0b6400880f9069a0a9c0e68391005208941138ec70d4617944fc89dd0ee20f1c40387db237247b450f40f981f208940e6822704923af41a2828101020d84115822722ea2642140c0f9044a073411382491d7a0d141af88bb134d092607c81cd044e0a041248f4b068b0d641aa89e0850303e400882a7039a08ac113822901e60b3416c844b04de38547a18f351ef200ec23582f50b5e08ec968930a849322ec01488bd01f2269c00881cd07220aac2d0822b0b22089c4c882cf06c2083c1e287711e72223c40589670e7e18bc43f83031ea61b2c34d85db116103e61158227068a03e4124899106b6259a124c0f9044e08ac1a28967039a089c115834501f23ce41128ebd06020c0c7318f5302861a5426c88f1135215347a640f980220a9c0e6822b044a089c11480f904923af479c8f2d1c163d4401d8281048f1e643ce90830f8e091a140c46b2615092607c8011054e0d5446082cd13ba12c425189c923da274207cc4bb00220a9c0e682271c1e00a406b80f906a2073411382491eda11ac0e68029044a089c7608613077200ec2d790b323d61efc3e387c321061e74853913925aa189c37981810c621d9c86c87dd05021ff225dc1cd0897089c7a54247a2720b4c85941cd8976073416689dd044e08ac12391e90a42348416c84b1089627220e6c1cd0976089c115824723d227541a6802905560b3c46081531a420d2c34e87450eaa14464f0850b0ede084400886550bb61b3c2568883139a211c90995068977091c00881cd069a14841c880290556144416781b123aa1ddc405887f044e08ac8f488d102a634841a588dd0d3a1d143aa850b28a219520d8c01100520aac1678227045647a41a68391041e0f14405880f10fe211c3da84ad02a634841a5869d0e8a1d343aa86550aae15ac0d88a150a1628220d8c227045647a400883910b4200ac2c88229283612ec23d855b0d360ebc117838f025605ec0d845578bb61ddc00886cf2306484c50a45458c7222d228fc51f13fa142c4f8451f8a1a14245184511848e089c115815306961d5434e82cd1a420b648f481cd069a004429083910042166422584072aea49cc3b883c7101621fc28885e90a1a1b3a288d4fd13d9112e0108599011247b42048428848f14840148241048e0b344d284b1089647b44ca4247839a00a4120836505560b3c45e851f096618e445a8994839b00a412088bb12ce07341ad8990839b22ec01482410a8a259c11281cd048b3bbc1328fe4843722f4256941b133107360148241132200a412088bd09662654014824105560b3c30089a700220e448ea880f0f6a202c43f87cf0c921ddc2ed88bd1152148411282290a3e12b44cc81cd048e086c07b85111d9d07363288011072210848c88493239207b40fd843b02e6268409581cd27ca23c210dc5210052091411582250436089c6c782470c2603dc6d6827b04620c0c31386cb10c21a7c42645458052090445d85210b22166416689a50a8a4bf48f6844a8a8b08941138d7d011212c44ca4521854e004228fc8bd094a2672111c10d0cb6088a21cc029055608ac1138599045210e2288c227045236941308d9289db089c114822509033ae46d48d7e8897267425189a488730d0ca2381f30e9a0e3a037c06f08e910c630086ad26b90ff670582651c4d0f7e0fb83de83bf16340ef43758746233a1b7c3911dd50dae3ae8b4486571bf4a624327956a488215bc1930f790ad607683fc856705448a542b18eee1dca157c63d089509fe00d82ab00524622117cd1109c9077e2ca945a835f153c612417f8b5e4202088c3b70fed036e1c98b1280e303b4a50406f88f6155c22b40198a822762008c1df002208bc3bd80db0ab20b340bf81af055e1bdc037853f095a23048ea880f0a220062037c17f035e077c008822f0ef6036c2ac82cd044a08a415480a9055e1bdc0c486490e1a00a41dc821b11922734456892b01ae08448ea880f100e1e940f387fb01f6433c1ba807100de161c088827f086215f2157c8d5095a2832117c22f01b90ab67df824388d6387a0d7c22f035d039607287cc845f0894114887901b506be0d780db045e22dc25689cc845f05fc1c981af095a25d40efc8b701b506be0bf88c1072622e20bfc0db033e08ac114801122f608940bf417d8d5a53ca06ec02905560b3a06dc0db045608a4008917b01ba23e44d6839912dd0376114801101b608ac8bd80dd11ea0e4c47540dd8452004406d822b22f60e5411740db845608a4008917b044a06bc06d898d11e226443bb80dd0ef60aa405494dd0a7a150c39986fd134103764d284ab11b2266206dc24302fa08ac114801122f6077c47a82ad135a08ac114801122f600a406d82411245036e1158229002245ec01482af137e4754255824d101e26d40f280d701ba036c3da8480855f08ac114801122f600a416688bf01ae0932156c22b045200448bd88f502fa00a411282270c6218cc15789bf13720b344d682a923aa02a4a51880f08b21ed444b93811eae10ec4de41df83be236a140c7e10fbe079c1958740849b475487582b683bf05f401482810486004438683b90456089410d82af049a0ab476e82b10eee475440382b303be06041b78459114a21447d886a50b5e42d2159d1d5100e1fec014824d04820dcc37a87770456089476e80110e1a) (q (ReplayFast.packedGroup 6 0xa9c45988e5041e0f144078807101220143fd88750292248c289832d126a2504239837523ee151c91680ad0d024cfc83e90b082931ed4107802901ae0064472801107220ee4115822706ce06041d7877b06e624840f38149069645bc29e92a30ab624aa1b9c18100220e4411582d306e602b495184671c451fde18c8e7886e70604008839105a6443c1b986eb0e5e156c1958a0c8fe71bf49f847e18d5a1b8a3efc20f0306165a3eec22b044e231a3cac84f006e1e523dbc21523ce050c0d146b18a8e1ac235fc0dd0d7e00643d1877d228a18043db46bf803200442d085910d361cb435f91c900211ede45984b3124d1e8e3db84a50f451ef605484768f6f006445947b3803224723d8c01912551e9600c89248f47006449747a1836a05c23ccc4cd027e13723c6c06727451e2e2ff85f903091e1e33081d28ee7472c8ac476988aa186c3994741842a45740e8473f85de417239dc23f22aa173409947379e0e0c1476e471f81da00ba38ec25324611c462ad873489c7154c27146b1830646cc6bd93568b8313fc60f86b105d90fae37883ef07d6170423f8895106e47d237ac2c926011bce2cc85cd0b9601ac01746ef8bf6066433c819c86ff0dfc1d746e18dfa1cc22f9c7550e8e1b822f8c3ad03b115ee2f9857b0be1173e2e7952c8d4b133c33481288d270d74a5e92ae8037006c34946a380362efa34fc01b2b3d1a2e00d95688cf7006caca4679803655e2337c01b2ae5065600d81948227006c08946618036495a31ec01b2a7118c600d94da8c47006caa146158036485a2d1c01b2a19167600d955a8b0f006ca6f457d8036496a2acc01b271d155e00d90d28a43006c9d8451180364a82276c01b252512f600d92948977006c94b446d80364672225c01b24510e6e00d91dc86db006c89d435980362fea1a8c01b24b90a0600d8c1a84ef006c4504249803645da123c01b0e6d086e00d910483af006c87141cd803641d20dac01b20e506c600d9076805f006c01741858036168a096c3a326ae48ac38f40f9a7ee381a057c66f0a4e1342049c01b21221874acf401980220e441158225044e08a40e682a701f20d340498323015e19dc1b286db025a1a540c2821b028639ac7258e611be2397c0da824700760b4c1b6801925aa2624236864a830b19dc0088391033e0ebc289818513ca075c4ec412d825606c40da8695033e1b6c0088677069a0ebc289818513ca27642a3812d12de0ccc12489d509a6558a096c12d00220e443f988750ed21c6a124c225044e09dc76241858cee00441c880270b3a082c1e2880b10121fd443a8333030a0dd451a956309a646a423c889d14310616013859d1456558c26991a908f222740c241b58cee0d340da821b118a25ac4d689c526ce26f42a9941c843700441d788f911d6245c2899367121506d6008832d075a23d20d8c12b0362006434a83670256004433b834d07220ebc0da82d313121bcc325853d0a8250744bf41b58456089c79e4019802208ac113896f11f20b4c1d68e091e8a11ac4f289cd0aba507400c8f4083630d9c008819f257102be049832301f20d9407c8011054e07341158227015e06c479e86bd044a089c7608227036a00ec01b8df102d6358a0d8c09301f2004415381cd0456089411382291d963d1c70b8f7d1e6e39b4123816b2172368a057c1cd044e3dbc35e81cd0456089c79e81cd044a089c760803d0369024e07c834d039a02bc1b189670502086c12481b1132200441c8814311e2082c1e2880f0f6a024c3bc832b27ca2682049c8f1132200441c889a901260ebc3888513097a268210dc1cd0c4602bc07c86db06c6259c0e6822b044e0d44180821b1e850d461a880af01f21b6c0e682271cd2086e34a80af01f219dc008836313220d3415381cd072200a44d4876b078e201c3ed91b9133a024c10d82cd23da26942f38994812726440088391075e0d9c0494351815e03e436d8363044a089c0b5816309b236548ac869511e215344d44281815e03e41b18967039a08ac11282271d923d1418083031cd63df40b586db1b1909de115822706023cf2124c22b044a089c1248ecb06023d1a124c22b044a089c18c8eba836308ac1128227280a392a057c249036202bc0e68227045600441538e09044a37e40408301060637c470b84d91c2215ac70941b184920734113822b044a3b247a2808106020c0c7358f7d09b23dcc2b58f76815f09244d38277039a089c11591e902a60d2c3aa81b101e60b3414082d9015e13b20d8c1b111b909de07c834d049227841a8880b0f9e269c0e6822b044a089c13a815306961d143aa82771d850d46008839126d20f1451f820f059a237213bc01101f20d3415381cd00520aac40588070f9e1f6c13b91b90bb6107c51189fd23da4c7a124c0f906ca092401482ab059e089c115815306961d143aa8655044e08ac07c801102a60d2c34e91e9069a0e442ed81b111822344109902c836303e4008802905560b3c113822b02a60d2c8f4834d054e06c43aa87450d3a14444ea43458602397a124c227045647a400882a7039a089407982cd05b209240a9834b0eaa0a04276839b1b1a02be2d7803b0c2616841158591044e11ac057930b0e1a1e7c3ce869b10d61f1c95990b31e860c0c7bd428181f207341158021044e16640b580890a3e101c7338f3f2aea) (ReplayFast.packedGroup 6 0x72444a8133047e0d246a78837047233ec198881d1a8e1b1c04082f51a4508e60d3875703fe072444a8133047e0d246a7883704ca16ac11c830d25961f1c08587ad106634643348324866307240d387490eae1b9a192ccf502160bb468c41c9834e07fc2b387570ad20724205842f06621e143c7918b27aa0dc41a4804d0e761ee426b91a51a120c942438cdf04c200dc03d43258f221f8c2438d231a8a0c9417a88808f7322a43dc82a51a111ee63c78371039215a402693d5085e102c6ab929b19bd1cee29e85670aca1cea3c7c3311a751e16198853d0ace1594333801f1a760dc62b3856905950cc60d381ff03e205cc43c833126c6166c64e88a88663351c1b881c90a7a137426d842f0f0a069c68a82270b9a07fc3ab878f068e19a40c2811b07ba109411383310a7a0174020802f088a11c23c7c1c90a7a137426d842f0f0a469468a840b103a46d46848d451a46337c692805504da00dc97f882c8f0b102c3c28d47115a35123c2c53d09b613746a381a70eae07fc11f8349103a348c40c878510361e3c1928d2511f609849c4473ba6c2207426d42cb8b9610220e4c42f1a8e0b2c20681c91a8e1ee40d3875703fe0d2439d9299184622ba39dc143114d0b2e3dc873b1a8e07241448d171a16098416588af8ace538a165c1a70eae07fc1a487490dc6135c16548ab83e205ca3dcc1a70ebf07c40ff81728e770dc487f442f834e34b2165c81d1a12069c3ab81ff069234ec2b38d151a46351419282f509d22f3a0e4c5cd06e2181c0e481a70a7a07fc2b387570aca01748ab9203068e0b2c9b0804109b90dc62d983708393069c0ff81f102ed069e0d381c90ace15a421741c9834e1d443af87490f721cec11f81330ace15a48c581c90b661b6c8b884250592480a452cd23060233ea3dcc1a70ace15a48c581c90f721092445c8a51a6e0bec69441a5834a0eba3dcc53d02d613920e4c1a7115622bc3dc816b106e0cc429e84db26de22dc44588b5114e22e469482fb1a6e072423d48b98606348a45bc1a7115622bc3dc816b0aca2034a4348b5882a337a1b8c53d0b1a0dc2455c23f115604ca457c53d0ea21d2439747b9834e08fc29e87b909ca22ae2d986db22f1224e2e686068fd746b49e147a389124d2a3add37f08ad148e9b881d4834f1d6c6848d470f46148c0d38d4f0512225436d87eb03fe159c0f8856502e2456426b8d451a7613a464c854316311fae198853d0ace15942b4816b2aa6199c012845708e11e8e29181a71a9e351c14484e7881a34ea144c5670ad256720d3c4e702562254144875b0a7a13749b781a689cf148c27385159876159c2b48d471a76107c9af8cde89cf225429184e70d7a0a24132856729c6351a273c5db19f60014144856509ce33a40e488a70d2a14546514523915e148a38bc0051125148e29186bd11563454205875b1a12139e6a785ab09ce216c8538d351aa60cc422c871721161fac16a4523915634546a7840b0eb61e8c29188b48f4714f40ff85670eae15941b2834b02d61e8a45acd0919be014c3ca41a79a12069c69148b3858a0b3a457d213066122b627490c4915722a444a86db0a7a1d443a48879193a4c3c153873291530cc429e847a914f35642a185411641229618183151a3d228e2b493fe901b104466f47ff8aca159c3ff9361101a33fa16ac2d51a7d2286286850b193d225643c853d066211ec1b8859b1939224e1538ce290f30cc429e8470909f12e426f48378eb634223fec02509a11fee52d854114ad1e8e9b084dc8bcf178c2f38ae48eb71d6c8d685b50a7a159c2b2823d002e199a3add3c30a7a159c2b284e50cce16dc9604693853e0b12291c23f19b609ac66c44ef8426142c3508692890b13a423f84ef090a50ec291445b99da0c0c672433188b61d4419887490a7a1cca22dc33108b614f40f881f90aca547c4354469996a129455f433188b615942b48331195e12942518ab9059a32fa198c75b03fe07c4198834d24a10cc62a0875b075a116c1c88565112632f442782130eee0e9c62986f7066230e423483c9100e1fec86782d1234d0cc6353834f05a60cc41e4475b88d214f43a88749114221e2234c39108b6159444a889d0a2e084c41b87a308d2116c3ad87490aca142c350835d27be176c32a87fc912b116c2b28569075a224c65e884f112a084c28586a10d2632d425184a5225a0b3455f48a18d2a1cba445c88b1abd2276a4a8b08912f2afc2a08ab8912b4a1c664489398ce1504636488b8606349a43cc45b0aca21ae4288b2d0a822c9a428c5430a9a330a427c45b0aca2126a298c08906f116c2b29382901b357418c8d0c8fff1ffc6808cef060633ca3ffcd031a520c0468747fd89462ca42a18cbe88d3116c2b28569195e150c591437186e2139222dc46908b51f7632c865b0f4b35149b78d2288b7119c22d8d5a88d315942b490f108ce11a467547a3996e2cda35fc55b0d2a45ba340c2ef069514be295852e8cbf03440ec45c19cb60c647434513814205b4a7d43b98fd2307a1bac65b0b5a1c4c309868910e2420c3f18bc886e703a4076839a865b17040ac8500829316cc36d92f681bb006448e80dd069a00643d2834f0fb9037600c87a3002203743d282a7075a0e9c45989411246197c2ae88d308ee10ec49a40dd8032037432486bf0f4611f400883910f4a)))) (q (q (ReplayFast.packedGroup 6 0x1bba3f8c7f109421fc42588c0c90871944a25483f8c36115a41bc0d10f6d20ce35f821a9063540c1e6482d94c612945c3478f86aa09043c74829a97e2a6240dc4b32951206633c853883330eec0cc81fe80ab143402a480d832e00ba3ffc10103f11fe6741831906023f223f8cbf909462fca3f5c54d0a822c6a3eec121005d1ee60cb87ab832600ba3d2c4b328c91d86022816102ce170c3b080d303720faa25ec0a308a903f610a807f097a07e407080fd0896074a0b7c1ed02dd1e8e1de815303f11e4607b8dd08e6f571c39b8e528f1f09e4a8090d08f1b55d4a8e47858f0a12c453195752b011e165c68a6d094255d45d14781a2be11d23b0c0dd0b86011422580d28ebf05540b9475784fe0b123a8c06500c207e23a4c1270ce64cf239dc0a103f11c5e2d782348def2d7c5a4808106ae2d32000c0010f19173e00085ce8a27000428940938002024a374c0010fe11a2600095508d0f0004a08466d8002210a335c00127a1196600087f88207000408145ef80024e5a2e1c001277916c6000954c8adb0004aa54569800246f22b3c0012ab9159600090a28a2b00049da44e980024452273c0010dd112fe000866c890b000493c412180020482140c001050111fe0008c36885f00048e143eb8002467a1f3c00121bd0f96000889a87b700048aa437180024272123c001048d0b8600091028437000410d42d58002424210ec00121990816000908e8407000484641178002045a0ffc0010ec107e60008204816b0004aa680b483e3188c37141a7967a21aa0c4c5950cd6480c1a5413580ba4802099cac500af32cc2528abc800300046a34007859a29fa000c0010ad2159c0fc840b26be139a002c5950b1a181a000c001000a159c00380558a162fd2011c50b178609046164007804600143a48757000e1b8c0404007804600042b4856703f24d7c69d8d570fba335c00287490eae15940b584e119f612e43d28bf701022fd45f986df237e2f8c68480070eee043400288710fc60b840c486f70909001e2d886868003008c0fc87490eae15a402a86df07b64f540038d3b0aea07e400285690112000445184b5150501560fc80050ad201549ea80071a7615d40448001090e00142b38569181500060118d570fba335c00281a70ace1594251849d094a11fc69f9379040634746a98ce9044216b4309862710c221a443390830f0621343ce886d2272170c1f383e500021a240c083eb159101566a780231aae16a436087dd000a1a1c43986830f4619240fc8569011249c2011c371034e352c2698d4503f2001495b816b1a1233ec087803d19ea1eac3e2805703f2351c0b58cfb256e342400281a71a96134c6a2810f19ea1e9c414803d043a04cc67482031a7e0f542b3856927aa34ec27484bf181601540114133834e352c2698d4509b233ec087803905aa0f540fc800503fe07c40b98135256e1e9c3d58d0910521f1410e878100aa015e6a7813304ca20fa02ac04d1a8e069c6a584d31a8a07e42b493d51a76349402b805485ab024404782d48407069c6a585650ad24e120fccd4719be07e40d38d4b03fe07c442b817083f3106c10180050ace07e42d8845b0ad210bc68a450f884a172c30244c185720aa2144c58d0c0907e60fc8d088407106c0d38d4b03fe1d240f88757040613042b686de8407106c14480a9000a080c0f880f7021229fa144c41b0a1e0a2423f8ce9034e352c2b28569270a34fa287c0050ad22fca260c0050ace2fd4243c50b0101116e01b8263111110be8c5842487df12945be432586c22d0a141c659148907e63f5936a80f748041649170800f0f4469d4005800a0a8c00340559a464d6468a40079a8e14540fc845b085e34240ff81f102e2203400383251aae337c6a2805509d2196403d850f1062420c3c18829115a0fbc2608d150b76002c19a82591c5e0aac15c83670506347203dc3250d7a17bc40d879700f6121a2f7c6bd064a22b4243d0f71a29116e28a80071a12116c2438d5688b7102c22d8d4f05130a2469d44878b62337c24385e1806e098c678451583f2001c270816b0649001e0038d0905460012244d3470bdd116e2058514800f116c97c803d045a353c09994b5091209946a38d530832193c003445b834e352c002872d09b20c940a488a4800b001422d8d09062634d222dd2f908b515b626c817088b7355c22d8d3480f700dc029826300f5116e00283151a1107e60d38d4b0972134c26a87fe800b00140fc8d22885f001469141f98ea207e414e838d085e355c11cc5b7047110be21783171a6910be3f58cfa864b0c946964239a5824dd2002c00505fe0bf417d92f91a02343c22d93c2800b0b440028305047234bc69b812b256e4daa11cc00505460c04684400585a208e467d8005085e46b4684445ba35a343a217c303034e215c6a54005800a069c6a584d905a210bc153845a885f4f0c38b423999ee08e44458d05235a2cca11cc23919ed0c96192856d234a0a8c21782f705e633da217c325085e16d411e80170ada0a8c3a881f9053a0e349ba91a51a3e0c24679456d864a10bc2f08311061646b42b645e1864a10bc8d68d0106121782217c34d03fe0c949e188aa86e307fc0f8823902e50c96192834d0ebd0cc68419138864b08e4684830f1aad08e60d384d91a9507268c6825c834f10bc0d3875703fe) (ReplayFast.packedGroup 6 0x3dbc1f6902687a33e247aa8e931fea3ea4801822100060f442e2865b0b5a46da510d0011d4e412c7cc8fbf0cb641e49ad4a1f9ff63e54820903f06ea3eea233c4671fc528769429360929b0b3406e894c943731946354513813a144a50cc09d0142159250bc4e109ca154c2684981930211d250ac47508ae284e2a7847a93df27bc1cf83a518b63202508c347287e07324a2c9450c11283e5078a1106ba27445cd4a1196f60d7c6354a0f96a227445f24a0da90a2c42505c9d115da0d7c588446788ce3f9a504c44f08a2164c503c01d04b528162b1852909c11856a1f861494070ea488089b294030a441c748ab802222ac1c649ff824607e24fdd343248a42c2490c91d12420d3c492485d804a065c42e49f793f627da1abcb6d16ba0d5c5ba49fd97e2322c6248c8d029630aa4fdd3e707460e545bb49f795ce31d456d49f5a73a3a5477f83011f551d963b2867d0d9527ce622808093e31a6412448ab852622ac1c5457f8afe2f5206dc0db188d27be4f7850d28e22c424f7cb190a162c7a4f6c59b0c3a257c0ff41b18362140a4a6c249129927ae31891688047143401149e981420a6a4f3c4dd0242199a057c0af09c927965778be307462ff2293c52709c123d647a81fe93c718c417049e18ef61cca4efc37b05d52776051845085e323dc17849db8bfa06124ecc37b0bdd087610e859c93af065c42c49d58fd21c3a4e8c35b06c202024e7c69529e61d348b449cd8dfe45a24e5c74f0e651c3e6f1870f1ee2098c78d4267939609b41338ebe939736141308d9684e7272c1398f0304da3732139c26f04e636124e5cfd51dda09c46de49a193423bb475f82691e0526864d0826f04c23d724e4c771078d24c63a68930938f11ac71549c5832613b24e1c655138318d431b869e937f511445849bd8f464f6c8ba49bb8f46028c27649b9a1f236fa4dbc7e92b4d26d613682611b3526bea3a89ae936308fc12c83db84be0f6a4d7d215049126b607080e3073526ae33e86f10c9526a632a9145275125e63be86510daa0662297c1ff0b6214bc4bc43b9877247a24d3c0a3005d26963a1874f0ca9246631b891893473d2c1358dbe852f0e2c14b83508fd71fac5908543194926867a482651fa9267e62b8c8d281a2c524cec3bd039a00bc0fc8123069512f60ca84bc933745844924917a3f243a487d891688670074204440d881a4084207903c881b1034219497b970a25ec5e04999990a142c645494982b22522279c4f30ac509161228f4a932f09a41378ec087fb0ff46fe49959e6209947cb49938c7644c24c8d5a316f5263e1dd81f88def2d7c37b401b8022006c398498d8d2a54da4c5cdbf083a3f924c4c74526a1261608b812109c1260e2c984089303115c296847a92ff028c0ca84569287250c2c3497d87f200ba4bdc241185525e630d870a92ef06d4017811702e525d662b83551a4230aa4b9cf0f081a3c224b8c6fd0e6a157c0ce496f877a061446c84bf288d25b621b8be492d745845f1496792ce38aa4b4cb4f16f20d3c5b0496788ca3fda4b2cf5f1b9e09ac80c4401aab210049d6928c92c747a4aac8c1e8def1bdc0408361179525865b58b8306ae2eda057c0af09c1257e2e486ba92bb13ec270495b990a32345f88c5709de322a4acc8d92411255e0fd81ed02e52556ab3935492a718a40b8495191b20d2a4a7cc33094a2a424a6c6210309252e21e86209293132428047038e0e1c0c3c549478a2a43724a2d1792519250e022817491cf0e3c38188e6927f16cc2b6869a927715b42d884e0926f1d543a386e29267172caab48f7877607fc10e88f692631884337492fa07e106c6ed492d883636fa495c74d0c422362494c11f10cd248e38493e892374efc7894405801e101248cc6350d3e513248bc0010811245621f87cc922731845f1867d18bd24460008406921f1d4412b490d842e074a485c909071e0ce40ff49098e9a0dec1a5490783b640da46fc72511bd203615b880c920b23640ff49038e9a0dec1a349019df23b6c1828e5091ff538c5bc95a5172103e618c80f891fb0fbc53048fb87b6097247cc33d03fd0cb60ed832c91ef1c0c0c248f599f21ad40c248f38a9a2bc2478cfbf06023a9a3fcce830ff250b478f48ef88323c4a475c4ad11d3129463148e78e0e0612471cff3209d2386292937691bf1cac0ff48dd8ab611e2202c5cf0809236e7528d77082e3a6a46cc6b70d6606121dfc2ab00520efc14b837d036a07e246bc67911ab065429c48cfa1da233a469c2ab0052190c31f869f27c5234630d81fe919f12b456148cd8da61b640ff48c9897e2da2208cdc708223fd2462c09d01e11b0e46286c320361b1480846c38d861b1c80948c7842a074243bc877026d23167ec8fd50d823f42460c62d08bd22fe008877b0b461cc245ec5d529e122e63bc87308943128454e48b783ea07b40ea48b59b0e107478941c5838a06f40fc48af842a2162456cfd906323a2a455c2e7030922a6311821a914f05b40b285c2914b05b40b281f891470c44783489b8cc207e244ac11b005d222e08380ff03f122260fa81fb025122060da90a885330b8c14c802e90f30d5c0404233a65e08ca02ac055010121ce34f81f090db028c04f856490d70de41c082a890cf12fc1764857a15e34842e48608909b1d2c3ac86e28ddf007c010801d0bea)) (q (ReplayFast.packedGroup 6 0x5d437b896f0c360cc450790ff027a34540f7911d084a1fa48ba8d8f0bde32f4153838c86630b2421287e908b224ac30083f703de05d488e85f70bfa194432982cd01ba192487f86f7043e25bc8ba860f0b36187c30d843d103e0d9c947838d127e0a9c8e4853d066223f45cf87ba8663363c0bc862721f221846b483311b4d24ae1fb8cff0c02194416687cd1256283c53382cd0c02274424e4b7ba0d21bda495c3f70c0217f432882c9059a0374212847508e21fa449586f687ef05d430085db1a2e343c1fb82cd084a33ec2338b9b16f629943b890d1101621fc2528b9307e22e54367c6a10a161b3a67dc425059a1c14a848fe11736142c5ca83f114cd0fde6878d1702ea180416680dd084a3f841fb87bb173e0fd46844b9f894a2e942858b9e87ef343c0ba85fd084a07bc2fb86010ca60b2416680dd043e051409e8cfb07ed343e68b8cff0ca20b343e68a671a2e07bc23885f70bfa194432982cd01ba11d415382a11a1e168c8b4856d1299345e0ba85fd059210943f490ff137134568af86f526924c0c25f8c249a233f747f348fd85520e4447e492b819e0a8405f846f12561852687c2a7054203442378d0f13ee3f3a687c2cd01ba0eec47b874d129a12fc1c44cfb8b3611144be8cfa9987007c661461d8c3a1c2a686c11f05d9342e20f8dd2812708a40494d09887e0e6a10ec2cd01ba1df48d386af0dc64e1c334821c83df07bc0fe81769a0b1df40ba815525ba135c3f04d038e9a1aa44a64d018c262ba267fc1ed236133ee0c2895f11a123f68b088fc96ab121c5aa49118b96244267cd267155533de4e88c5f06be2f8a3efc543073e1f7a67ac4d508f533ce1308d9899e3172c2cf4cef893203b49004ced89aa11e22bdc64f0af533ae28a818499b7191466d4ce9970a33962568a6299c7375c20e903c99bf03dc5314cdb81de0b1266cd2390309335e27084e509f63ba2662cc370c41268e4d18fe4998700740ce8750997f511c8a34cbda79e11ac1308e0e996f16cc3024cb58f1632ce30c861d05a932c60ce8000995f1fa42124c9d84c63d22511ca23231532662a787189903156c27248cb936a232a63acf211df117563a8920089ff47ec84d907109fe14042ea93f882bb087c12b87e904b20574aab4c678b96181a465c8cb1b113196091838c915b22b47764c63823e0bba629c7cd064d314625a8a6e8a4b138429284e4989f16541174c4da98631b2624c3930742314a623c703071130b66168c61074a2c1a5ddc3011f5100b60168bbb06020c647c04c459f8e3ab41808f1897f71b642b68bfa98773d9c7878265207930e60fa838c986f08bc5b5452b88f611d4295883e986b323462b83a3162930ce21b8c56985b0e841cf8b2097bf2f7c2034c2592460a7cac94c23a0c23fea60dcc59073e4a0a5fed2ab189a2ff25e3c2651cd60c047a2449d895a127454e491f923e41142358e3c958f19548a2946c94eb2f1c53a49ff93fe128c25a8ac6981b387c1818e42934f412c1818fbe856f0e3c15b89a6980f31449268cc09807164c8ab818697ff4b9c32a458f8b1e2f9457883a318112fee38588cc97eb07cc0f581fb0d2607421bcc33706f207e239bc73717db0c5417d8fc08e6f3c5c17f8ede86df0dbc39b458f8b1e31b41d28b088b1f0e7c2c74be194663c0a5efd1130b9d2f569a48496979f26a423a451d830614725e5c3f3178710f40c24a2d83e628b20e3c1c7037e07e25aec4e516ba13825dfd5610fd12ef63aa892a95a716248cb49ff95a61294667411f823e27fa486c19112192eee7668ed8921b154c4864ba39d1e3bd41808fa4972f37cc75384651d3912262d5848896ef23442274b6b89c21394673852526fd263e091811f131e0baa51cc08114722d3c2f28bf8947317a4a9445e3947233145cc85e317352d7629484d09693234422a45b7808646ac8e985b70dc9234630b88d0968b153c8d74b4394ba12d45ac4b3f9dae12c45cc4b3d907e4ea42b34abba1da2aec2528cb0966f12b42558a6c966753fc9794b2797fe128c6024a83a7fe12d42518a82842f085cad44b19893a3032589d35f25ca19040724b118ace23ea581c11b29952bb625a84a329562a72564cc05096a2a02482c3bd12092b163f484229587164c2c5859b0f011ade35b9202956b164c2c586069523509c1174a57807600f46f94a478e9a1d0c36f4a45a602564c9bb48e188ea238423d42898b2a0a22521c0af05c1179e2f38b3f0bd22b8a520cb31094a296251fd3fb2a6612d49fd4a3d8ab2126251dcb99096a299251ccb85191617946444a3789462c8a51ac5e5160528ce519831305f63a12519cfaf06023a5a518cedf1caa0bf477d4a2f9efe0c0473a4a2d83d607420ccc77d03310a6611482988d03054c340437585fe0dd21f0c1ed07c1044e0088112835f165c0d7492983fa24a20c4c673031121462a588508f33154c3cc41df8b36077a32bc0490cad277e33889de841b0834884470588de1c12515c4212b1d05660ac94888b2f0b3406e43db847e0f6a2a3c2090b2d14662a3851894531ae49fa4a2784264caa512c2152a5515f6115857c9447125c3f448e991d22a6a510c313062a3a42460d29d01e122ae22c88c08f070ec481f45c5805e064e0c988aa87a3067c23e8a2107a217140018e7d1d520dd473845c58f4e1ea43c190a72abe) (q (ReplayFast.packedGroup 6 0x2ec065821508961e826b0cbf109562fe26afcbd717c60e545774d5d87262b626adc8d902712aee24a849301da53b2467c8cf157535662af85f09aaf07d40f681d09aa7076c2704d4f96060d2a1efc33706720e161c283df03f1352e62e8ca907462c726a4c2651b312836a388a0c9a8f37ac1318f7a9a8b09c41328da295f73c0c77f86c11e0d274e6ee841d209115fe6bc82651ae5036e2bf8afb13a6036a6a1c4a3096a2a726a0c7e904ae3d64030849a8aff274c2bf8afa9a6f12cc2588a6c99c734dc6714d3f94c612d45c64c4193fe19f4938471f81d21c7a59bcbe516120e646204a3b966e28ea69ec1430be12bf61c98afc9a734e8469c49ada9a2086408489ad02e12e562858b94943b28748804d3b98ae0e7c58a4d39a0b6322252ac4a314a904e609c83649a6f106c20c8dd89a6b0c4c18a8ea89a6736641328dd89a633bec7d48303200519c63389276870b07e41c28c62839b07341a54d2f99b60b3a696c757059d33ee67d82ce9a53558c84d83649a4f3c5c6ee82631edd34966eb8f6704c63c3a494cb69125205c2691c1252085347e6c88f2704d63b2a68ec0f71b8d346e6c882ff1b0134661b78ac89a2f28c45dd8e929a2b2fe425a8a7e9a1f0bec73e4d0989c2076c1b74d059a0a0bfc7724d059f920bec78f48f58e9a1d543ac88f4931f263c1764d03a4ce41c466d4cfb99b641c482b4ac9959212aca494aed93fe2a0c57683a5148133ce8da907108452d2e0a1915092b316242c98595103e25623a0cb4b15ae0e545a644438286110c3a044179bba409c20b9048996311747fb4b17894a2c5a5efcbdf003a007c6584cd98c2618447c5444d889a00ba364c76f0d9116062c0831105f239ea2c0ce9905ee3eca217c42f0b02310a66bc1d70e6101ae0da806a81bf037c89c4cbd8a7a25b264bcd7b24991cee25989748887032c05d81b522a10c961928442813b027439d4c43885e33625cfc11b0bdd2e262c9933a96f738ec6b4841f1c7d10ce157843296c312cc53e49c3859a03744e14b47992e12945594a5f94e229841cb8a5e8c3b0e0c30e49ef8d56340a4f2c77d059a03740cc85ee909321244b649b58c26232a4d8c3151fd1072e0e59206934729847598a7092eb52aca5d8a4e92d330b44f2492d94c229241d18a70905b027c22a47a58f4a20b23ddc449005d110e2528c4283df0bfc18b8e7882230344a0d40d7925a110c06b82c90fd225a40f78111226e0b4a088c1ef01ae110c1648969125a04420f7cfe101ae110c16487e9274a25a40ae892d02ea0b340a187bb03de26623ddd4e312de0a8c8d28fcf0e221eea4b7cfe51b7e09c477749698efa532489785671361255616487e8927f1a4434c818489fb138427e8cd68887110c06b87df8efa532432a44438592035c221892d0222338c169444381ae0b34496844305463f8449f89a3171e2de40ba8143234a2d3c56e839f0d85110e6be84431fc224fc674444381ba3f84a71911d02ea05140a1812b088624fc5c78b4f16f2298c56e8b8b0ede1f7a49fcfe5083e36fa496c0d7085523f62e180d291d3027c07848cb8b5e34e411d47bb93de0152380cedf05f23c5a24ec49d01a516967cf8eef06063fa22c0c2930309127604d82950c410ec624e88e8866301a430a4047808e46aa10ec9230ac507be22c87012a12072c23340d78b4a16042fa82c902ea087412c85fb1a0a07bc06b83310ca2194c16680dd0286051443991ab11960b34497859f0f760ec449545a58b0217d41648175043a09640f780d7066205148d588cb12d116060f780d7066219441648580876311641d892eb12aa034a2c0cb7b214a33fc0ba911d059a051409e86f723560c8c10f82d311fa16242d285b3125e167c9f787e9080e56744da8f67009a1f342c08a0f25d60ec22c0c64908b206bc26884db08de4cdc11b87bf0f861f2c853858104a123f68bc885685a733dc5bc8b4f06ba2e3a0f7cfe101af0cc416480d7022217d42fd8d0502ea08740f78cff223a194432982cd01ba050c0a2813d10e646ac433911f059a03742fd85f50ca621cc30782c904b2194432482d3125e167c47e93ef0f76101cace85af25d61f3499b8d15046e0aa43e183af214e1c3431242d38bea0b2412c85fb0ca20b3406e89691b1e0b4c31888330d2a45a44ba82a719790b4e1d78bfd04cd044637b821f00aa538c1af835b28f233da06bc93f125a17d41648175043a09642fd8d0503de447419886510ca60b3406e8143028a04f443991ab10ce447c4dc8b6f14c62d1c5c48b6115ba2d3c0c082d329aa035c088493f925a05d419882c9059a050c0a291ab127e1c045c28c8b0a1626e40ae8c848e0334443809508927f05d40a291ab028624b4198955319fe1944164893f00aa538c4dc91790b9a1fa412d85b30932007450a82a70e2230b47e7493f82ea05148d5813d028624b419890a50256447416482cd01ba05540ae821f088624cc17686090b6626e45c78b7914c62b745a78b8b0ede15ac0c1905f0a8d24ae2598a6491fb4fb41368cf28f77101cace8063087a1f321fbd5192b390cc632986510bfa17dc49583311a2a18041fb817505920b3406e813d21fe1bdc507896f0c361eec10f81ef223a10943f491750bde4a3c1c6893f054e1e0c9f9887d061e2d523ddc92b0592194c32885f7059a03742fe860107ee) (ReplayFast.packedGroup 6 0x14841b283bd235a19e4274833d0592050cac980db02c605a41b283bd028a153c47e84d51a5214f40b5812b069a03740568da508be14ec533900307a205ec6e483b100ae19f43b78e0b0a8e2cb208ec2af073502b606e852d040a00041b988e8809715f4025877b01ba38e43988365077a0c8c64084e5054e0cac29e84e1069a0b241eb8a03054628a471b86511276134408585c50c1e1e0c43e93f3230a047452b80ad1be641fc70f460fa30a0f422e2c5c507a22af470587f88b8b1e0c8c28e028afb18049a9404b80960d9460f83f90d724b149ec8153077a0374164895514520ee42be8909074e13a427e842b118217122becc1f07f2459c1de860f010e10842e2857d134a30e2307c42b224a17f43298651085d1716043816d13ae00ba245caa7149e2a845398a9d091647da0abc135195d012e1b283bd09c20d3406e82c900960a7c15382a30b8a17dc2fe86530ca224ec0c2860f0106021c09a81570e9a0ce44f7880d0a4a0ebc268819f0222042c3ee9185023b238443e93f3023a3a9c2358df28fbb1e0c3fc88488c1f054c1de8425224a45643f4890b075d171602582a3054e0b241b2815309c20d3406e89890856108c2dc808703121fa41a58b0326c22a4450b85251b52117c2e280571bd6382a2e2cc3b13210f46470896c80970b241b283bd09c21394324840b01ba1f742fb85fd0ca6194449d8e3d030a183c0258083010e04d40b691bf0842055c1b7874d0b8a27bc154852508de43c41e88e3f8e9a0374150849d08de27ba025c4e106ca1f7432986511c7a0ef449d85fd0bee0b240a984e5084a44948ac87e9085e036c0ab8e3f06de3fec02582a113de11bc988404b85520b2c02588e09c7f46ac14e8015002e30dc4f747dd8592054c4c4842b084638dc04180870fd20d2c64991008b8b1f742e295b29c7b4d8462491009c73168c4d243bf85760efa4f7c9ef177a0d92626c0b5282a1342624d0c90672564a600d0031f520c1474948e198020202267cc491899012e23a88e1009649942674e378856108c02f8bfe938f10dc54d42cb938e40020adcbbd069607ec0ad9577059538d600780b4899f457c05284cf005d38ce043802e91a3003c4684e2b801e24ea711cf99011e39026c4cd891ffd0dd66ed8daf1b8e0dd46d34d89a0923ef47cb8375208d353e6ed8dd508ca35a2698c025099206c2196cc1f0659055e1de81ff015e055c6a747378e6e34c26a1cd43096a4f8268ecd1d1c551ff63fe845490cf36244334b5394ba12945a94b35886e29f21f7c43707dd296e59a84a514b5386e49183392191385e009801f14a9087610e83ae9c233fa41818f9e9c07380c0404959a40625649584e0f81061e82705c50b156d2afe2a6854b157d37f6529854914b503ee10791d701f51eae1c393350f55225e6fe88969c0f44944634e038a162a126fec5490a7e2b3a50cca19073537b616584249bd712942858cac9bcb12b440146e78c461b9c2fc88729b671bdc7e74889858a22243ab48ad9b6622b418583071e45377e6ef8dcf20ba0eec25f43f387e628f26f1c09f14792c3629f8b0c99270b8c6494de185ea3f3a4d8c307136123d6451881f20b91e062cd8780913323d444c4ddfa4a6228a599d4ff166535fe9758d7e9a7b157c69e49d98e86276210bc0c5042d2256115889493f3037416689f89273037416689388f2b09ac3ca410388de040a4b8c6ff12e124c63aa893093db18644f64297852e0e324ddc21913751e062c987808ed3026c3b44223860a088a28cc20b0a3127663a789d880371de400d48e3869a238a6ebc30f1f9d374e3228dd194aa24526e7c8a316d24172667c4a7166929561fa8d929483290425a8a55148131961768c6505d52f960ea818b032213425eacbd519b52a4ea568a92870b191407783849443207c5b481530cd502ce96a80b301223e42123c23f04be091a456cf01061e405a1cbcc0917ca0e5c5ec48a3915a333c51088a31ca5288618583091cb922b64568a211df20c5c7284dcd810e372e041802e91eb1d1447a4db58516207a287c50f08551ce610887389b673bcc7e94b3b8a9614fc59d4ccf861a0c1c1878e9898e3036c598c6c3010216062c0947e952f047c174480390064ff454b839514b528365068080893f12bc24f8ccf16620e8c638420184021d743e64db184a61d5a6d6c3f30c82124a3c8c7911c6530062858c009b171f3424a8641080d34566c58d149b57009409484cd08a9350683890571a811cee39d89689577125c3f48aba9b531c7c2acc5590f99324e831802e97d3440426f480d901a447a5edd3a119252bce5ed8af317d136961b987cc9b3f0dcc24c4a9196062a426cdc019124d356e6ad83649b334cf42ca934090f7310454147dd81ba144c46287dc849f420c3e5887b1f1e093c798497f83ea12644bf4d9786720dec0ff4d938e3e12626c7ce930632400a6c5c4b109662a226c4c3bb05d12456017871f1229350e6a18aa286ff0ebc1dd837e9b0b3a941808fbc9b031c7c34584949aff037484f868a91b70c6446d437f83f20dfc0ff4d6d89b635b42684d7987062e7a6b9cddd060636ba337c66f183135be2858c128b8b004498080a50b8935b6a5384e480d701ac0174a4b949612d457a4d39976e15345724c939a7212ac82c4b33966612ac6494d6b8176359e065802e9ac7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4adc26b82a922521d6450c43e385220df606d8fce852321f4acb8734831300640088027056608642458089052216dc95b86f723a616347f091bf0b124b949d2837d07360b34a84818913324edc60d86c324e50df60b984e1029e1344117852520ca2662148c48b0112009c159801900220b3415482910736286405283ee85230064154848b01120214008802704320b340b981b5014a5334589948f1665056e30586f70bc62e8c0ad41898c161bdc1be415b8c1628e47f240a19a1a510c433402388321f9a00cc48b0142086408087a3091604042458089004e0864151829f004600643ac874b0eba07f41bf929903110066011848b01120214050802704320b340fc856510b2053c00c815b000a0a441f183af05da3092148d2990d2a1de44d98755065602d200cc0a1043207e40a7885909161594011829f05460224042807f004e0b342468d8b03120f8c22481b500321ec4255893883130b3430594b50e1a1bdca8481888047086490c80230eb21d2c3ae81fd06fd008e24594cd085a472429e8a13243201fc1638257053e022404280a10722009c10c82cd01e607e42b28859029e008c0ad8005145608bc33b85b30dae181ca25851509321bac62c92830f0a1fc4105835b0c960f14407880521b6334a0adc14f0521008e01191e5036a006428f899a8047182c9d6840d185e23fc62c927322c2008c0ad8f4e891b182c9af840d185e542497942918dca44bc34a94910521122e01382190b89087600c87b112425422050c2a3014104961308f6a81430284044808500fe07dc0fa802704320b34092860b0916181c2c885b3056e25dc49b83af014610e410e448b8b321aac15b9299075d10e635f9298824b02840f9802704320494372817309b21a548e4891f075e1ec415b4125814252d414f808903ea07cc013821902e604f4092870d24320624a84845f0dee22ec4dd4189859a03cc50785e31c4e3fbc77a95051f0d049604483af056e006421c8941124e24f448e88e50dee50f2050d11d004f009c0b280a10432003c3ff40a1804e0284112816b256e138409282b71a4601fc042819503ee07d4272821923a646fc2c684d1091653341b285630ef2145a050c189004e0404154808902ca086424680a103f11236166930307df0804a668b3281430b340c482c7004e040415480110112028415b89e929064c042c58781043b1f3459941898312009c0b28219020208743d181f906ca1d643a5875d0d2a0dfa10ec2c7004e0624042807f02d608741d789b314061a54348872d243204941b2891f07721ec40ca84d0843b19dc1a683a910d6309415b801912821ecc4929367126906261638027020205ac2708165043208741de87a3031226149ed83b916b9087614f8027020205ac27084e5059a02240b2821903b60d9426486d50dba14a41d7837f043a0eec1f794cd091a20d2294c4e107523204294872b801e07e2294c1db1a46117c8c28c0509622fc2264c16b09c212e42728165069a086495d81f90a52145c39583af09920ada3fcca331cb22f8228bc4e125764f8ca9f80b4804f1fe428b80271a5213544748011135923a64d688c1a392247c3d847659b0e107c7894027804e08643b284250b96245a424c73d11711d96013940f0a2d1a062cd8680821300744c14027804e08a44d6402782120b3430583630a2e00145b486db156a0aa43b283af184a35b410e90fd299a115c01389ac8ecb0b34084860b0dba1b6c002832b1ada156c16682190ec9042610c8517027a05144248108913b53cc43ec7450e9a4dec92448498976338c6cd480da3f60b1466d94808ff308944d647dd92ce40023b2d0fb16651d6e2c688428e5f1b6c52146b5824a028c298875a8d6306d41cd81728c1f0bbca4e807f010a225411589bb014638bc1dd85648b9f4d7c9e586b522511716a6881768b43050c28bc2190a2d15f62be8f250b5a3c9a2bec5ab0b52169c79445778a962be22bacb2709562c6229dc4b116b114862548ed68a2f481408444ed88ba379a264c01911ca249449a86b11281122e04480850432132425d84ed10b226ec0cb91011452125c4b143ef84320404612812103f213440cb85a109d90df651c80551fd50a460f983af071e08a414881b4856f065c4e242af82a605c20adcc9b0bca49ca094cb3b0a2d047644e854b1619015e0fd81290e3d012e06e804b00ae05ac215816b0ef60cac30085f70bfa168c328836519ae109439783bd120a156c0ad92650239056e09e816902861dec26a872511be34a42e78409003a0004228819d06fa27ba02bc04b00ae056c581930913b215f4a078365067213a20adc0570722012c095834d01ba050c0b1814502d60ebc14f82a3059230942be940f084a055c1b281390bb617dc2fe83dd23d224240ad869d0d66239c21682b71ada05ec932853d055e34941f789a2855f15d42bb82af09160f34405880f10fe1ed440292fb14b61d948fa8cca8917122c2528c6f0a1631ca157c0811c06142c2528c0a80af012c06e857d281e17dc2fe805726120d9419c86530ca202b647b8b9e80af012ca07857d06ca050c1de805709b6194c32885b1015a35b416483b8815b564c06d8ffb0ad63ff202bc04b02d6109409e8145028615f4a0791ad0bfa17dc06e84d50a42015c2b18dd1049604e46ad8e3f0f020aa202bc0dd09aa) (ReplayFast.packedGroup 6 0x208e2598c568fff44bca648b108fab07b40fd86c48f6710349e58ce28f6304cc1d8836114cd000e0d580028f2b035c305478580a61e523c0c0190842545a3a3c05d216d1a362d58271260d18f63288d928117006404543f387e60e941d18b4c87e72b5c1d08ada87571d1409c41ef83de3e9c74841c18df648720dcc2a1075504eea128d3112f9031609d933281430fcc05d80c501420eb400887470b66344c31e81c103721a54305813f0502143a31ec3ad01420fcc06287471a2616cc06880110f021a3431e836d059d18f600882d50c7a2f6a3c0c3ad01420fcc06287471a2616cc00882dd051250e430291710afa17242e580cb075a004405d94250f022f9426e4781818a07b43afc2a111651d763a288c28b8300442e043f3875a0fcc2d9950e87e700641d69511075a157c7f680a10022182c302828924320fcc4674759853a34b22bec7270e4215b467540a18afa02823a5c7710d9515f63bd83ad002203442b09515296e15f47f692490e6616cc27391a503ae0aa42e582c92602126c3a540a18eb20b24050855f1ab2011c3a547598142157c3ac448d9a6a12323acc6390ef650d41d680110e6a1ccc2f885b303ae1da42e588b7093502863bd9435075a00443a385b30abe028492485910e6646b427383e503ae172c3ae875901961da424d813f0e3d1d768d6855f05921d2a3acc2a9269230a43e6474b875a1cd4924859109ce1d2c32f80d1270e0aa452284768e970b341d680110ef61ccc2d1832683ef07dc66e80a9118d1d1e1d6950e88c33a9c75184611d39079631c83f10846124c92a85fd0bee2f0a0d9c1e501ea06ca386c59d148d1bce7b08ebf06063cea362c04102e51afe98686c70d8a3c9a1efc3df131d1ade2c6858919f9196600c864b8086545a141c3d50505191e32786ca80970b340254355890a0d522e7c5cf2b7d187621684748c1f196c08688768bcf37b421545c590463db22e0c63d1171168630982868b3320448ec45918e8e272a182c305279115f62b081d88aef005c00f808a8aeb0164078453b83ea015a294c3fb1131148619e82588a3f353c1388f148a37158439a4517898a069a264cbbd069512ee5778be32aca2fda246cd8f1df5105e58f8c5f194611cc65543f998ba2c74650847319510dd646d841686ab318c1a54343897e18740ff42d98a4a4d22159c1a91c8109462df8250855f35942358db884db1d1c3a78730843b0d0c35b9208843347a49468408842f357c07fc0ff073e2bf20fec5af0af907762908b3e82b709bc1368dd882031bfc45c40fd9a762fc2061c5e715ba2c7c2f28b1c811317047e68f2906023ada042c22700d200ba03fc73522f653aa013c0a308a5008e16088f880330064013807f0432050c04280c50226085c061817302a6053c17487b70aba07f44868d3d0ebe022416682a3058e087495880fd0046001455a8a170e161a7c36b851480470b3407e86e509a6534c011810102b60d541ad8bcc82b754244bd8f4a820330ec20c8fe51e22411c7b488ef280e0d6c88b40239dae008c59f40fd8dee54240ad40c3801e009c080807f043200640a18085018a044c0b281c7118203f2013c019018a168400cc019020a006406482cd004e50bc159815304320ef42e182af05b20e6c305842507ea0fe41638157008e07749f5857501860e7c6928c550a162cba061c02702a6086400c83bd0b860b3415982af285e0b641cd860b084a0fd40648047018604f425d86f302ee437415382c702ae0b7422981dd0aea4fac32383f9069a1e8c0bd812b015240046e48737067219643b19473196228dc65c41dd859a0772159c42b091a0064013815304320ef42e182a700220e6c1598019091a338c1a6802702a60ef4445817b02560324a1780a9059a534c1ba947b28e63582246c02702a608640b84375963a12ac58a42b7a9ce23fa013c019020a009a148c291209216b482342918b4e16a4825407180e23a9a07fcc3f160d02e61c08a9681431d2c28d4071862e412a013c01901720adc00880c3036a032410c82cd01fe0a941638027085610940ab89430f42172c09e839b21ba0d9403886dd001e028439b8574804f0b1c00c80ff01720adc00880c3036a032410c802712861e8409e839b06ca0dd44b4889d0d2a22e414887350de6451c3a78d5507ee522a1bac36505420a9407f80c301720b3467180050de64bf436d8b69091a106c1ba9408891b341450f4027858e006415280b9056e004406181b5019202a410c82cd12861e841a6812b06ca009c007888b02f6123426480050db62da439b8d6089930044a7390711eb2367c59940278032086415b801101720b3415282c71286030c3d083650736013467193ef125e00148a386db0b5e2da40138dc90836371a013c2cd01e614ec01393ee898f346c17d83151b7512365bc8b4f15ba1ddca39448b99c64b242cf43ef8d2a1c421f1cbbb1df50ade1538018831306242a48576831323cc60440e3869e0d7461e40e19ade020203ac87917a1009e6b9803700e900660138019002206240fd80e101c60e6c080917c8313006400880270432122c0c481530f4605cc15b82c70faa25648ba90af0e8a4e62011c0230f05062624580270566006400882190312131c0aa8173027a0e6c307801107364cd41f783e30b6e213450c82a887c71bdc1f143ef8022)) (q (ReplayFast.packedGroup 6 0x88c8d6813703b2089414e8220844b4114800904b0e6a01c438a8af884433e6402391ad026e07648008e41001e46fc6ed8557044646ac01880130b6a1b6c03d85dd1eda3efc029810d05fa23b43d787a7025d04de80080471c82003c8df8ddb0aae46ac00b80130b6a089409b86db05660dac7df82cd05fa0a7403d8f991ab60da484280f714f504de14e91ad200201c482580471c82155c11191ab0062005c00985b5237e3e6471181371f32088480080711bb636647b680530c4a440432d91252471189631290368cb744040ed867328624a1419b893309a118961ea810f25bd17768d58017113a16d4151829d05664dd40a480190b224a3c27381f512cd155e8d68ea686d716d411286db23320dac16e857c890f121c57942b3913a19a40a4949126ea1c9c39081ff0aae251a111c047235a0acc1519000801b1c4c2d6865b06d2184c18288f30fca218443887d30c4a1a142d085dd001a088a1c3d125070d260e28595068c1f11948584243807206a430740919c3e090c048497d84da22c24bdc01917b525b6970903e812318440488865248a30524b3ce89059d0fae00783ea921f082c99441379f7e06a401c810d0cb60da48838136817b043401c81a925a602f409b479f80320c9a3c9c40b2a2e1e4a3cbcad9146a2c0203bc0f700661e5c3cf8077001242ea479d0830fc6196c5e4433b8676243a424c69510910ef61de86b907c923268418367050d230698488c88c33004446045978c3223ca0f2c59703c91fc600b8d30804300843f84761801e1d8244ec755113925660308c20928303a4a9d4753832e280239cc75313b1196621086588427084c00c8738927700fc6c049358022310a217c011085d1fc60098a5487ef172c1fb44cf8022311a1cbc4cf072d001e5f987f1094a001a497c1431101052e2858b65175a052c5b848e1895a2382493c4551bc6113a492c26729e924761f98b8316b60e7c57348ef991a150464347878b262852320c2150f0d11de29e8477034d08063b7877718bd062625a8c5c824b049478940e58c821f340fd818903da07d40728dad040223ba3b3c7670eea1dac663476798d21d9c63641898312190407287cd092e045416741898c821f340fd81ed03ea03946d68201031223be3628568831319043e681ed03ea124c1fd83ff0b96175c0728dad040216542c48569007e062423a88b117b506262b4803f0aee05ac23a8bdb17fe1a6c23a845f069a0eac4ad82ef2b5206248b1891d27ae10647b488ef12430c64824491d8966271a0c4c18907a1245e69b8d3e801700e460a81a9001604c2486c5b5112523e623289fa913f491485643e98b7a205c34183e90a1617aa406c5ab0c9e11ac8368ae88207123c0e281028dc70bd47e0425f847e097c975806100ca0712201c4b329810b9e0fa81ed03a507de8fd8cdb080620320e0c63f038107463be86e2818b3f7c7f184d31fd1015e1dd81d1042a56bc0c986d903ee0eb417380c500ae56641b888d317e90dc600c82ce80af0064689801901ba021c041866105ce08543c383bb03ee0eb40c995af25b207444268057119a0b0c16740578032037426985531a52015c889944e818b4b6411f825f24d6021c8ab8371109a4ac413f9113099a0312426c21500320374043808302ca071c3c340c5803203740fd920501d6039c0628e3285cf0a9c0fbc019042a03748b581d50dce034406592b5036a07dc0e288cf00320b9a373c21500320374463927d1b9a44920eac215003203740ea81d9224a025c0c5803f1b950eee10a817302ea0744a6495af0032037404381b503f633cc1dd43b381ba28ec6e88a3e83a3006406e821507661b6c0ba95af0dae07442ff884d06ee0a7c1678c030dcd213600c80dd042a0ecc36d817302ea021c05d81b487670eccacc81750c520064167866b2b3605442f3466b99b619141508bf48767074410a95af236a0ecc00c80dd109a0854041808712ee24dc1ddc019059e0a3416243b38032037404380830cc208540b28d1303f1074600c81d105cf03bc16741d1803204444674193842a006406e83bb031e050cad781d105ce05c4335817307d61b541d9889f0bfe1c0c2fc808705c2064c13f802f0e3e144ca21885c83270e9c0c9489f80320854336c18f077615a401f95a88767037430081990c7218ec72280f085cf050c173438b810e181a0e8c215028607440b982e7842a006406e83a72b5245ac06581b483a3074400c8215028624340b2866b031e03741d395a922d6227c06581d5071615d452384d300ad074600c8215028624340c783bb07d603740e882e7074e56a48b58d6683a30e9c10a8143031e07443368a47076519b610a818f0286243400c95af05da15dc36c81d103aa00940b2866b07760fac47c891718ca355448e866d0592233a48ed14519f5245e1dd8383051623342ba8491084524360a1959902a2085400c80dd1ac656a2485c4652162024496b4587803203741408586920b0a841c648f9874e446247bc997048923ce15e94f88b071f2c2c142b385663a9a1efc4bf07bd23a601d930a91cb389c3278e2891b7193c7f248c391460202460c7b9228522ee20e8cde916746fc3ca45218e9a1d141ed8520913b1d1419c886691171dc41b093dc835706ac21b4879803212d45294877966e21dc57f839315e121de1ca839f17b1) (q (ReplayFast.packedGroup 6 0xb342528a52948f2954523842494ab006452980dd010e129459180c107e21d544a48d92948f006452983f1094a2c8a0d1c1e90345290e00c80dd1132172c3374a39853e336a51bc01901ba0554872912902e6017c72286a286630074198415182a2053c6b54919859a037448c42f189b616c46b64249859a037412482f0946b107c6a44a25a08e107c6ed49a39b3e268a510c6a50d3526664cc85090a1a32ea4e5c2cd01ba24523e2c1ff0cf223ca3c4c045139516163e285850f11287e01b9246943b156c19347fb8ff615342a18ace943312cc25688ee8e832afc6fe4665985e12cc53c44038806001a331c6650cc613a231ec63d107d0e663a08a1915b60e645b64a19873e3572508c3a9270e280a500cc5b18f127ee541927106ba350a4f7cb1714a127b61ed825a8373157c33481b91fda28840ec44618456324a0dcc1b9270e22dc334822b05de0bac00b801f13c90db616680dd049100a6155802906d9073e394872303fd02c605884610626073a4f3c8951421254e8da89528ea31d4412e49e582a617721e7cbfd079e25a21efc3df06dd278e2d9856d0309276606e839a93af145430449cb81a6058c0b485c2938b04146bf49bb810e020c2258880817702ec4404485890a24ca4d6d0f705820b824d1d2050931266e203848f0fa5265e4d290c09287004c00e8e0e8f43085400c80dd22d61e82487c14303a91b9e463818d0dcd240601f81bd0ad1050600c80dd028205842ee441582862892209c901082a104c6ec49019a16408a11cca4f047229f2354c0050d52074247bc03f12851b160aa82150bba1b1487247f790da1a8a38cc7712b12243a1e1c90107860c0c3fb43fd8c721c62134c0e525ca56ca122c26907f9049612288f7024909a6134826104de3852134ce0504d237e205acdf11bde09946fb400f801e02d2159c00f05650cee007833a914b003c4524587801e161a426c00f1099040e0078102914f003c453486d801e21b204ec00f013915f6007857c86ab003c1aa47ff801e1ffa1efc00f07bd0de600783788173003c05c4343801e0d0a011c00f004526460078a96931f003c6cb40ad801e02b2397c00f0e5d26160078c4c870b003c1c248fd801e23f24bbc00f173d25b60078bde838b003c0e24947801e2fea499c00f18c524460078910920f003c6614093801e024a47dc00f196523ce0078b48823f003c08f41c7801e071a476c00f16ed237e0078b10919b003c4f148c1801e279a457c00f13d914be007852e9153003c4bb489b801e237a438c00f11f5216600788cc9067003c4574829801e20ca3f2c00f11511d4600787508003003c0004513801e144a374c00f0dd11a2600786888bdf003c2f745c3801e170a2d8c00f0b6115b6007856c8ad3003c2b447e3801e2ce23e9c00f10b1159600785648a2b003c28a44e9801e13a225fc00f097d048600781208503003c14043e5801e0f92170c00f05c1086e007821a85ab003c16a4205801e0812101c00f0405045e007811683ff003c0ff47278576519a390c00f0ef61bf428a4715801e0b3406e90c107ca24fa250c715094220a238ac4b310511b7e02f90b68453003c1148cb48d7f006448b4597861a39f2248c00f013a0a6a17fc2fd05fe3aa219bc00f114e52ca0fcc16903f20a7c19b800f0dba0b845cf86ff001e046c44e88c1173e31241a1433783f21b7435f816b0542046c44e86df0b2e43ec16741f9801e046c44e822902d20d9419b809d0e2a1afc390860b05120b7440f8383070207fc14081f9092253e2390c00f0ca235e427447158032194c1448db5059d1b7e007865113c91afe007828b057a2e7a248c49108491a16104820b0cb7006454d4625801e02744bb45dd801e085444d45d5802e0b8c50845a9931a1a5437e86f91ad915665e58558822708540894583801e1d143a68755071a2e7a2abc6530ca2004431e95b3093200fc0fa82a9085e1bd224fc63924ce33ba0acd1fb02b2021222dc2c124010bce18382f30612393a1f9c63907ee56ca0cbc6bf20a63bc2064c0c901b60e441f992850e9e0e340cb93a908ea117c2c740c988b60324576445b8b1e006424f897487e70a2c14994f8870f18e4322837086d7004415080cf0f550da698c9046860b16bc22d423987322a52112c47518a502d60fa81910169088e97785d484431c8439383da825f173465f410d865a2872038c2a30442088c03882a5031e231a038c22100e23efc880823909c101c603882a320020a747cc83690446067c1108ea7021a421c0478039025e1e9c84187e327660a1a111c2211d4e0a747cc82a32002088c03882251f7e0da457581a9210d0896111807104423a9c09b90470472412c148822480e3088475382a320020bf403882391f7d088e110829d0546088c8259417256e4ad48918017060a0d8c34d912522850c16a48838684470a8c1b382211d4e400409b90470b520c5c1118fbf044b089418286c1207d0c160408ce106c6241a112c2211d4e00e48434223860a1f8c438896c84430a741518137208e43fc8d285890b16505c1118143044208941c4874d0e861b7c966903e844b4004823903f0d820204523801b01b5088e87f94170546400417f8fbf0286088687f858d16d20c8c35b8f6d282e0a8c8008137208e05ac6ed903f04d646ec20f86c107e6160a09bc2a3008e) (ReplayFast.packedGroup 6 0x1dec0509144850b12b4255853f155a0b3465041e583ca12ac2a484a91951079647784b1225906be00c80dd157e021c1df838e81eb0e540f28d39176e2b941428b810b4203d40d78bb0850b2e6c256828483cb07945d98c5103ca2ecc25591f1173507961668a6f170212b40f28b9a885f10bc315cabf22390ff6136869113e10e5600c8a6f095a04445cd4293875a138a0f2c3fd176207941c8877b059a29bc49e84b3094a2e3c5d28e390c72451439991690a2a15844f18ae5087a0e54310829316e907963bd82cd14de4754252880f174a45140f280a115c907963da921b270103d61668a6f08e60e8c8b084b3094a03d45c78ba50a3207945d541af859a29bc25984a5171e2e9483781f51a5606ba1fec2cd14de155437e83fd094a2e9230ec0a90c3a47da2d0cbb3096a0a1600c8a6e847726bc458423389662a02086ce0b1579023623888ce80070a9c08292eb2966023404a80970aca043484f8d7f066e16847f380991f3244f41198ea7007a40043ec8fbf0ce608ec17790011f320d9c14384d30fae41143d68002847708b40bc823b05de23243df42339d4e00f481b931b021e1e9c119908304c209bc1428f6d208e0aac90045a1854e16841868ea68b433a341898fd6821b0414a598095012e159419b810d1d1a168411ac313046916860828d7f066e52cc08680991b86025404b85651d1a00f42d08d1111b6232a2d0c105066e52cc04a80970aca0434746803d0b5e02640468d7f007e1e0468884ef0c560c4c2d0823a8c57041419b810d046b0a9c7e7410d820a52cc7228095012e159404c808d1afe4bac84f80dd007e043427787c10f0224ec11a803f0f0216bc08285a10e2e08ec130803d1cca2c2446745a190561efc3e19083102a429c31589030b420e74153887092073e3c9928f9090e33e247fb93271fe91f0608684ef0b5e0414a598095012e159404c8d7f0f8220ac438803d0476232c3df87c32106429c3278f97205e0a9c98e8ffe90e33a941378b508f830414a598095012e159411ac30d060e0a9c749410d820a52cc04a80970aca02640468d7f021a0414a598e45012a025c2b28d7f263221c415386c7046a15ee18683071d2508d613785af081608d43e086830af5043601f8781054e20ac2d78cb108ba0c1c7c88e9d007a1f6411d8fb70f8e1eb498d810d205121c622e902a86a712cc62e40e3a2ea1acc40f407580ea309c5f5835318f901d607180748e5f0f2c8ec8a768c2f1c8c3948871004627b2114c68f0451155e3a6890312ee0d1a297c5f713b50c9e1c880db044b0a2c15440938c2e006472285770bf6024c36a884309d20894297852b064d14be36a801901ba1ba44bc86db0bf6474c2fa877d0aae2534515852f2ac508962fa85fb0032037404986d509d215dc37489791086059430b8e450efa0ebc11287c5129a3344397494d822a55da112c47b0a5604540e340938bf6210c00c877d0c2e255c2fa80dd012601e411240938032024c14f85fb1086185c72285770efa0374a8981f10d521f8466240938032185c0d189570bf617d43be91bf129a210c164842f01264c0445187cd080525368df82a891f70a4c1c4461782d6185c47d8041126e0064a8b878d0f3d23ee020808b0032059c1f585fb0bea1df43688b150b3623ec468894d02861bba58ac5f50efa0374439c65113c5185e020808b0032059c1f58e450bea1df406e84750c2e1b4403c88d10c72260230bc0190c2e05ac23a91bf0bf61df406e81f10c3e0aa230bc01902d60104045816707d611d48df805d1a4217ec2fa877d01ba518c439843d0c2e01e43d284a108060d6c2d24033a66e361c0198e00961b1c7c0178b0d0f99295e00c80dd1c2e2b5c6d2403994ae380401c8e54940f10dc630463b8c7618dc31c8a0728d92c4e34e89890bb61c62588d20129da1952586c0a30e552c262fe8601010601ea084c44f02121142580cbdb2b660c9a57fc63b0c7250523b5c76b2b22130a4a8c5950b1a096c4a846038c06468a57ec2cd2ad52be64518d1495e700645554af1813a0aa2461c6c30dca230a577c019295d2bb67498f9d061a0bdc76e48f7802a23da024c043009205d2575d517081928de0aa8a370a090dde0ba801106ee00fc4404ae786e6255a56fc0190ec12b6e35b917095b316d4ab84267845a099c64e8dbc95af21b41cd4acf82a64f3255fc083010e1ee255bc01901ba0dccabb44199fc210647f2430b8e8a1d343aa92770bdd0c2618583091d510df61d7837c953b3e0c7f3910d1c49070e2e69240837706ec0e1872a806b00f401a481390262774228903129de1caa54dc21502864a7a54bc155246d29ee3bc832a94ef1dc43b58cd494eb29dc53a4a7986f224ca338c2e90ce20bb2539c1ff06f617ba1efc3df1145296e3f48d9494ab2adc2598c8494a7107407b8aa8948f12a467249eb854e1cd2406d429247a2032371c30f0dc5124eabe8492920f241c12e428f851e0b3a445c47508be13ba0a0c141022521e6ab782a88a170b0489840798da223444f1400981ee16bc9e380790f8e002499044f1859a03744f544ef90f229542858adf09e22c9435082cd14a62c242528b230c72084444585db11622cb42778af08a1713c4592850b14a913c65238b15003213c252aca5510f321e45944a5594aa2c8c1668a53165615142598b1494ab)))) (q (q (ReplayFast.packedGroup 6 0x122c23d42338e22102c2789553139a1dec37083fb059a0374328898d01ae22cc72285770e7e115422f823287f7102c16680dd0ca22634466921909261dec2d086e10e6a1d741fd899b139a25de4c8912887f7102c32882cd01ba2334aa9816b09aa167c2e591292a3650841fd45a1892619442d085510ca20b3406e88cd0816486424985a1113626344bb899b0d720d924cdc2cd08161384268801f0aee0fea4bbc651059a0374466840b11361724aa9816b09aa167c69481692a364e3448845a1859a0374466877b0b4245bc27289770271124e90c840b0ca20b3406e88cd2aa626343bd85b313c61c842e589270ca2102caa982cd01ba278c2e585b309261e7a4c8d101027126362ca859b0b1a1f9485241b98596435c0dc49878e0644ba373c1430dcd26164079522929b0554ac645f181a217c20e7c1cf075d250e1b18d0306e1149e2938a052622482a4a0c14302251d6e3dc838c83cb2c1c590922d163507760ee81e48be7377c6e7875b0be521ce3298872911b0ea4446493d8516336a49dc3a9229d05060418087028124e64f186d7238d1d4615f87a30ea124b6000899a922f07d491d47a7828608543d347bda3a60d8c2c491568d1324c45de895e8c3b0c647f4448380322f6c4678421090513164678483a4ce0b3a1f4c3e90d110eee3b8835d24c102c65bf87b301622ed400c8a3f022218345718baf07460d3e24181d58f6a201430e9380835b050c1dd40b1816200645368939095a2e6441e891681632d6400c80b10ab628ea058c7bd00322dfc0ea8ae3073e0d3c9e2880f0f6a202c43f8a6d042202c4262812b07522dcc0c084ad035a486c5cc44c580321ef407a8735249219dc95f84c481632dfc00c87bd01ea02c439a92490cee289c262cba902aa449c51f40b18f7a0754571839f069e4f1440787b501ea02c427284dd0cee13145138ba883ab050c2af83ad03a91ef600c8a6d09662e321a7c34d06ba0d3c07a957b16cd02c6058801914d902c61c88baf15c6060c3de8b9901624a8a3dec39115c62ebc496842d2702156c3de492d975e2b8c46d8bb507220ea45b98543192e4752495c5c315e124a6009801d04a618521f4c2e907d22642481c7e9093d23ee2cd82e5053523be16680dd0daa0662351c0870106006406e81b50d4605ca3ffd1b50ffd015e0a180568ed300644ec4581843a4ac20a5c0f502962d522acc9172ad61e922a5c6e501e9152626082ce8787156451e42f9866a277c4d6428587860a1418782f883df07bc2c042939a8e347a0dcccb1200102c62a5854908b214f414983ad0e6a4924a88801116ae00640dc88ef02720d940a182151a7a0a949258d6b0162094c3b4877b059d23be1d6853d0e6a54440dc92492412050c69e82a516be3a3457682fd1f3d15262a48019095a29c20eec2cd03b9152e2a588fb059a23ba47dc4ab15c523be2568a4882ef05dc0b988e381062b5a2ccc1110c92037425a8a4914c216643ba9219107a28fc52e80a901ea18341ae94b114d5236e8fe8d7b23ed18362a7860c8b33044446d842d14c229241058649147e10ec2cc8a6a907b156c39e898c8b3329845248a71125a47dc2cc883c91b729840888a4908ea11c4054855b0a9e29c42398a6a91930a342e182a8912f028445848718c021fc20a8c143042a006406e815102e5219e7048e2104ca37ea424c4b9225110ce2c98432905711643c4891e815b046c44e80ac8fe31df44e19352839b2ef40e647d98be655b23e0cfff1eaa1e146e347bb803203744a147b3803228ea3d5cf6906263dd23d3d16b06ed1e860a1821502e21e840658a2c8e67454c85740e381c60d2238bc59b12be234221fc43f08e917567f988e31fc116868b784e68afb459c1de893f00950ff600883fc867718e44e5400f83d2003a19bc5af215904160828336861307cc19d41ef861207ba2b9c011109115c638388fa81271804049453f8d2a29ea29aca1125ed0cc600983308a3700942ea440f8b6a45c205cc1f5017100ae01587f08043007c01043e9859a2bfa03fc51b00fd08ae20783e8815b08ac05645078b62261227bc4bf1251138e2568dea89971b8c708410382064382245c5b30af90ffe20587b2836708240d9421d82a608721fdc40b09150e5600887aa817307a405c41e383c6374a122c4a5195906a60d482448623219c1a08a7285f30be41888e4e85ef10ec55d42859d523f0417b83c283cb33a4523892a828f1834555413f803207943cf853d17b604fc37e8639130e430422380dd127e1c8411d413f8f3e2f6c06e81e50ae215cc2b5853d050a12cc2568c8d0a9a13bc1ca8a55027e051c1ee834d18ae0f34405882f09ee30ac1b1895a828f1e7c06e8bdb032218e424c894103da03b422583fa827f1e7c06e8bdb072a064431c813f028e0efc24c81ed26e222da0a3c79f01ba2f6c1ca813f032218e40a3849903da03b41fdc1d307f635aa0a3c58901ba0ffc06b87990322132c0a3803f23cd051e3dd8da8827f18e409f81470e3e364cabb83bf07fe112422543fb83da22dc1539140877f4b9406b4395832218e415a84c5192214d43a687430892141c22583fb0cf2562c26f42858a7a1d040f2819123ce0a9c27141e5850a079450c82cd112d0a1600c8285095212cc3cf8bdb1572150c1ca84ee850b0a14643854309de00645ed879f072b) (ReplayFast.packedGroup 6 0x2f40ba8957003203742d9917109060a2416e943907860b3c3af82c5051a285205ec0bd0db616cca1c86db017a466408e86db017a006406e82dd091504a608e80bd0032037436d85b32aa6180ca1b848a823b1b6c05e860b0b66006405e86db0c0a172c26286db0b6602f430285cb0b9250e416e9171003203748cc850f08e2020c0b5808712fe1374167914d1321041e3a58885265102f600c80dd0db616cc1b280bd0cd2052419c836d07ca139c24594a4817b1b6c1b28153003203742d989450bee02f49878872817b16cc36d836502a6251405e8145027a006406e85a302d2050c083872d135e17dc49f8715067a04740179265069a19dc41591c909de0ec45898132823b53bc04e82030146132205ec1070e5a472405e86db06ca054c0978171040e456489281070e5a16cc4a285f7003203742d18715067a1a743488391069a19dc2ed82a7078a24ec14f880b099221fc216874b026619ec48f8128817b1b6c1b28153025e456489281070e5a16cc4a2801901ba15f434882a7243216cc36d836502a625142fb80bd003203741d8867b123e0472097c6db06ca041c39685b302a625142fb801901ba168c38a833d127e15f44d7877b017a0d3433b808302da021c26e812f1c6a07d414f94ef071e07348e4842d072200641d682a7123e13bc342811d025313bc58983c5025235ec603411da552286c08e8c44825f235c266844c820f16cc36d836502a625142fb80bd003203741a686770bb604bc32988730ca2168c4f081ff280214f42af855b0aa21a7443e833d09a6041c210816d010e04141118813111608e609987190761088e29d9190820f102c00c9125229e041c11c8e9320020f8c111423990ee121c2568a4d0471041e4fa83d1095a2cd205ec01901ba1b6c2d991ad026e4ad48e692b7002e44943b9836502a6097c16382b3128a041c88d872d0ab624ec2be829d055a3eec7508e3b1f2a3fec17e80bc855b0ab443b8d1d02190ab616582ad08d612b46f982fd1c05041e12f85b30db60d940a992b5002e0b1c15989450bee006406e8106858f16cc8d686db1a0e097c1b282c7077a290a163c6db0b66097c8d68d070ef64ad400b86670dfa4df212fd1ad256e481436d85b3003245c46d08966844f379443b42239b8e3bec1828f54825f1b6c9878ad3002221ca091c20f0416296201ac0351ca9041e2cd8872814335dc1808dae80ff234434f406580ca0a9c00d807f0a421fa400c82cf093e17f427482330f3d01fe032801b0b1a162c113807f0f1617f400c8365067a0b0444d80a109ca009400a836504a618a411381690d0e2c3404640a1844e1e2c1b282530736139203fc06500fe0a9c16382c90582006c032833d113611ec5ed407f80ca006c1b290710daa20d4160889b0b51006e03f85fd06e20194050829f054e006c15585b5153a3bba00dc01b0b1a041c40f85b501421692083c10700fe17f40ba9219090501fe00d858d0b9a01fc166895912aa0b2432884992402451c00f82ef241228748b74107854e019203fc60b0ef201fa050c065054e006c05085fd00320b3c113858d0b161e2c37b85fd0b6a041c933842102ea207c90487450e9a048c37193f3239e283a091c01901022d0c1b08beb096a29f2083c2270b1a162c3c585fd01b300644fd40a18b3e0b4c3bc85fb00ff174400c87e123f633e2032c07f01b2019203fc58d0036028408382ef2202207c03f41078b6a006c2c688f50eba04bc16482c7241241c49338a8281b30ae416382c90d6e16d415480a10e221e2468c407f81b2048a032c58d00361cd42da858b2402007400f829b05de0aa4032822300fe006412f40658eba451c2c6801b2402007c1778065068e16d42c5801d05360aa413685cd12b21fa424c81e9020e0814167836f0bfa100a1c4c4d50495048e2da8017004a007c9008463058e034c154401b8b160f5c1d485cd0b9e1bfc00d854905424a3c0f483890246182c83180a102ae0b1c39280cf0c32021402e84248e4b089c97580d3268223da2a4c60b0b6a152416381568ba316343bc9201228e463c00f82ef0b9f1bfc1d487308b3f17340e2840b0c161de42cf80191c8a120c3a39203236a0d8c3f984750fc24b0c59e459f8816071430587790b3e47ec83880690ba2237c37f95ab0c1507160e285cd05921fa4901859e87f71d1c0494233a402240c00e852a838b19440e280d70b9e08cc4f5877b0e4a07fc37e84e7038a102c1fd95530466167c2e589772b0a546a392c5cf04660a9c3ae45cf838a102c1fd9553059a03746788872838b08cc3bd82a508160fecaa982cd01ba391401f86df2a3a25cc0e285b310e6122c4eb8721107e11c444b8002838b42dc02c82cd1c8a037401f81b5054e1cd40e2871129650fee11983fb081617ec42143fb859a0374318877b0b420a9c398423387f608cc249c09301ad08ce205865104660fec90c8725059a035c7229553092603744c6877b0656136c27084551136059c55b839b0b9e01644de895e8e4b0fec2058651059a03744c682330926554c90c80d70aee39143bd832b08aa134439f874d0e4a28dc0b384e48e7f13440ff84fb1601124e3bd85b30b421c8c4eb423388160b3406e8651131a08cc2d985a12aa6471c24987210b96249c20591c70b960b3458045a1859a037431882d48927194416680dd2aa6)) (q (ReplayFast.packedGroup 6 0x1e46508ca90a820eec58e83f9041602a40808c888777006455784ad02223222080c079194232a462e80ab163a474446d40f398ba1ddc03c8b1d2a1603cca6e8ca718961a5408040f398ba01e46508b1d2a16060c1dd8bf8815700645ed8aaf042203cc654853d00f2328422c855d163a31741fc8d4b11b602ac916876b0c2216b4252860f20fa10d2079c0f30ab64e7a105c20b08e6236c1d18465245901e603c80f380322aba03cc0f300f24e7a1ebc01d14290e2e3278ffe870305b445283811265087615d828b126505ce361854a8297037401f82a10eb502ee458804907ad025e0a580bb08b2025c3cf84cf2a11025e0a580bb059a037404b89ba829702ec22c814b0a4e13120a5c215028649a437b40bb817605cc37b8527029505ce10a814324d1052e10a8143059a19b40a182cd0aee05cc0a5937517d105ce0a58173106e13120b9c0bb0dee0b2410e414b8176052c2ae8a0e8297157426241138ac217c205dc0bb042a050c16680dd02e502ee2738527042a050c05d95a909ce0b3406e89bb004a020c043866112ae1e8c1748fe102260eb4320853d07160f440a58cf305460a14024812489cf08540a184c50346255c27340bb82860b3406e803f0175149e30087de8a3f30442528a8c8717050c041838a8a0317a441844f78ef61fca275c55b0e29139e3e989991fc1133e01f8afc898b1e7c31c84c5007e1b7c3c644c581261df424ed1450f3d125637b93a487f71f641fd8093237e0b34201877d1a420a9c2f9448b8a4e158a243c03f08162baa11dc2cd01ba08ea231c5db069a1b1c9ae80f488b7012c06b444d92aa489a0b9c35902e50e2e4ab86c4861b2a342a08a8685fb206c5a342f395da0bcc746831305fa3b6a182c6492ada4d4c4fc89c085ff294454c8ab311b62ab205ac0b50602219a0f3c21510662442097c025002a04ba0c0c18103cd09861308da285ab04fc8b042c79b1a0a8c4b2410187520402159c53f09a226ca156c51f06d10a662eb8958851b050c1d74281817a1d3c328867500520b3a11cc363228e1b742e6801105820ae417084f7047219e4483425f824e44040ed827f06f10926328865314e508e64bc84cf112508a63be88ef2289088e7498b9710ed080e269850283e73fa40248fe4839b0a2c4914199808200642bb808b00ba07340f98199011601742bb82cf053e4e2c3ab41f380320374167829f0a221d5a0e6c01902860104045805d2a2e05840b580dd03321cd426b86950a02182c9248591215e176440e86f7127e3f847e793a50ae203fc02a41998ab62f6a0c3cc0105fe3f0418b8e7c82e3370463a41478c3e061a097c28d0ead047605f843e812f344404d950880f3153c0a3406b91a211d2024c0bd0b6601ac024823c80d7006406e80bd0b6601ac03c809702ea255c01f87472a2e15dc72288811086215c15384990ebe194c2b6811d2aa619bc2d986092aa603748d1848b0e42199a08ec6530ada037405e85b30da21ba42fa81990492036c5768402812f01e403580190b66011404b8893023a022c42180590ebd047603585b3012e224c03c8607017a33fc00c85c70ebd025e03c804500d6006406e80bd0b66194c32880972aa618243ca811d13ae172c3b085771c8a122c390863d08e1025e0a182d5012e42dc0b0816700b21bbc3954097817a035a03cc06b017a16cc03c85cb0c12025c06b85b300f201ac63340978b961e04049838a80f301ac03c407f803254743ea849880f3006405e85b300fe210c722807912ae126404b86090c161724274852b0f3d01e600c8e450aee16cc42180dd0082059c0458d930ad2016404b95530c12182c08e85c90ca61c8403c898111d9025e00c8093155501fe00c80bd0b6633fc06b8aab2afa126203cc475092a1e7a035c07f00f205c4097801901ba16cc26c813d028a025c0f982a122e21814167847b0b9609fc146848300d5025e03c8171012e04bc8a193870032037403f80bd0b66136443e813d0b22482437b81cd19fe0aa40f991710ebd07ce2d189e0839b050c00c80dd017a059c140856508ce3f3c94e8876812f05c403c801901ba02f40f481f303ea447404180410736189404b82a882e3006403c812f0e521c8c28a829f00fe037405e8cb70ca221cc31088e301ad04be03f811d8b664664331869a80ff1b4436b86010bf201e400c80dd017a16cc08e848300fe109426c911d0032037440c84d7177e0b3c5ea88ce823b1b4436b85f900f2006406e869f09b2234423840798032037405e85b302ea255c0418421023a17e430086d70da206b4241812f0ffe116c2b380790932086c23a8987054e036c749814920f60c347e7414980322a0a097c0bd023a18042fc895700320374114869f030e0b3a08ec0bd02ea021c210808312ae16cc08e85f7232201ec328801901ba194c4f1856d017a16cc097915f052a24bc01782a1129211d445588af23360a6429a8877141e3f3a097c0bd02ea006406e85b30cee176c0b88215025e489c60c95bf129224c434e84d30d1611ec48f8b63047213ba097c019017a05c410a81eb0ca2037432989e30ada068c0ba85b3029214d4154812f0e9a1a2424e868b09d628820a4c019017a255c32882c501ba194c4f1856d02ea08740a441718ca2006406e865313c615b405e81a312ae1f4c3d1814992be04be1f291a2823b) (q (ReplayFast.packedGroup 6 0x6472243b180320ec230ec0dd133912f606e84bc8c1f0374454460981ba25e2303c0dd0e05180e06e88d88be7006451f45f181ba1f921b9c0dd06e517be06e873c8bd3037434f45df81ba19e20cac0dd0329176606e86608bab03743114569803215a22cec0dd0b39174600c95168b9f0064a8e45c781ba22622d4c0192955168e00c94668b430064975459f80322b022bec019213d144606e851086b303741ac4571803249c210dc0dd0435075e06e81d6836b03740da40d38032034a078c01901e115b600c8a8c8acf006453e4565803229fa2b0c019150900be06e802e8a97006453445498032299229dc019149114e600c8a608a3b006454a418581ba061228ac019153113d600c8ab289e3006453144e780322aa225dc0191545127e00c8abc892b0064544447380322ac2236c01914e1119600c8ad4886b006454744058032293a1fcc01914b10f8600c8ad087bb006454f43bb80322a921cdc019154d0e0e00c8aca86ef0064543435d803229aa1a4c01915990cae00c8aa081bb006406e43059be2098c6f742cf97422b845d3847316f90b3677c82711fe10a6e30e8eee84c3224c032c04900c906061da818082e335f402481711b8a09846c841719e4205c2107c2d708d636320e8c77d158d066682a853880b7010c045805903a2229411e858d256e016c00c85770c960664107952f16b9083e0458059114a00642bb8365183e2d720e8c043047a163414e82a5256e46fc045805b003215dc722864b0546066457785b706ee0a6c166820f03a21d741a442cd85a626244d2897d2a1242bc60c9345045e27f214dcaef0032072c579419985460662107d1bf0032192c24a419982d6050c0218019033246fc95b86e50c9607444b482d31f9d074637280190f264e9448e8a0d13a20d7c2f485d50a1a2fbc38990508333059c0218019256e066472285770ad225c48b44011809200440208780802310840e8860b0592108402f865909c2083c0e885cb216e006472280111456255c36281a32aa654c44db81db0dee0aa414d914f0e763f3a0e8c4e1041e28ac27d81d10842006432c8af8841f10842e593d500be006485b816d041e0d8c04991b5090611d423d892d0aba0b3c49e8d22841f28ac27d842100be42dc32c860b12aa07a6305836509d247a44c883830551072e14e8d2e82270064382409980922622003c0990092001a04cc00702260b341538651117e026406b803f2a3a287204cc007054e22fc27895530ef61b8432881e902260b3404c879f21ae559c3e683f3039607b4082929e800f1dec8a282cd000e299c04cc55b0225001e089855b000e00fc152877b059207a4166909f25d60414a598099054e18640928581132617ba003c42b03d2044c16680070ab64baa003c0070ef645144d284050819082e1ad835d01e9001e0f482cd000e4bac85b820a800f07a4089853d01521dec1668555228a2b044f78007054e060c4e784a105a60804930420b8ef60b240f482cd054a451424e8b11054e0a843d280cf0c32085ca7341e98abe044e4f582a70b22012445840c78752031a076c55d0f3d03360668ab2815f1dec05780ed131219544d2863709d61e7a076c20f01da0b4c1e6880b10fe02bc08995530f3e0b3450e8a430d32472439a41138bb60b3491f86cf191d02be07681130dfa07a4105877b228a0fcc37e80492aa60c142ad938d08aa20b41028025015d0c163bd9145009218e4178420b8ef645141f980492aa618e432489f904161264416855b1b3e1392105c5cb077d015602a84ba83d303b410782d3079a044c37e86ff0e9a1dec8a280490c9227e431c898d101e20140f487350a7a082c45988f517ee2f5c424942a841703b408986ff041507a637f81e904170d941648a2883d31d3431c889b0ef619244fc91450092554c1669129146e0f840f480d72aee15948e48e4519cd044e3bd9145009218e416681ff02261ae41b280d72a3a01fc020895c82271dec8a2864913f218e44c6804922d20fcc28a81ff0d76044c1059553054e48644d1832b28424b22105c2cd1c8a15dc0b58c368227054c3bd9145059a0efc24f80d70aee0ea439940ed8ef619244fc80ed0c7245142d088cd0bea1f841df807f01ad03b632489f90f3e0c142fd85f50c6220a43cf875509d5033616680ed0efa044c5a3914500920334837843b022a1f841f940cd994a03b43be82cd168e45142ed8b91019a2c841648bc512063484618883b0f1e203c07b87b512d24e02066c2cd022619244fc80cd08d903b610782d3079a203c423820b073632ac10783bb193e0b345a3898320de10ec29e80ed07e656cc5458bfe87770b345a3906f03ea153c54b439b8416083c16983cd101e20143da8cab0c9227e41668ca50776281c4508b4702aa0ad41ee8b2103060e6c1fc812b12d24bea1fcd20507f255da1cdc2cd1c8a42dc1cd847507f310b428e84b92252138433b8b1287bb03348ac43bb84161fac1dd8a9b019b0b34066956b168d0eee10a81430c9227e4105820f05a60f34405887f105e32ac1668c9f11424afc33b8b47019a18e41dd91731b250eee29e83dd109e13d2105c2cd02272acc2568c8c820327241e2820f156103ce2af89e0815738c42d38dff055217843468e0d2ade38b203cc079015625ec0a18112815700645ed80790156177c079407998ba) (ReplayFast.packedGroup 6 0x1df415283e9039604a41b79125080607ee36f919083971df40a181b90cbe12720dcc143042a0a9c0e9818d226a06e40e5877d093a4514ab693a908e9072e153814306ca063c1648a290ee615dc89a8666837308540a182a703a60b9c89a818d0372554c8e4879f08aa55da0dcc0932249063e0a18215031e148a0d6c7c5080619f417e4119896204620d4c2c10621062612a83708263340c579411989660fe2085c1890a29040e29381ac818b0754448401f85d20bac00f934c81830cb454840b386a612ea03dc5fd00f6035c041842102ce56fc60c866f0d461e3414a862480f70b2410f85fd0862255c0ba81a31066108460c866f0e9a01ec19681a480f7471437b837c807320a42154021807200842154039804201ec4148174804301ec0108421232220a44ab4021810e01b403d85450c72008423e86491162262432a89a501821d8c2118955018a085404b85d90222059402588a50f7219dc95a80d5091e1e6401c80a905420a9c3109277016611740dc8f0b095a19b4132836881670e5c0e58ffa8073042c1a6819f08161b9c320803908be0e4414f81390a7a0f4416880b3063e1fbc3f6884710160f1c32d8a1b042215e2059c1310f5220943cd84b70422040c0598f10820703d45ce8b950d9903162118955131218e4458808700f6151408181190346255c8579577138a03142928447089206d406e8dab28d21bdc746950909de116c14f81a90991031603d85450ac6069c27284dd123e19dc25c8a0f018904660818989018218e4458808700f600840b681fb03ea04620fdc639010e00840b681650f72040c2118955134a1954458807b0a8a22942478ee709ba049c1d541038846269431c88b1010e008423e864908b2040c3d8848f009611d495a82a70542052ca5a80db200233643138ff707a63e22081c6390042021c367814f004a269464c81fb084625544c480c1059222c403d85452aee10f408181a30c2a0cec37b838f0d4a10bc34f82a705423194179469f88b2116c14f8125099324747e741a98352268222dc6491fce3e0c0928eef1a023892217c12516a90e3e5488d51071e0df219dc2a3053a0e3495b80db15222cc20fdc42312aa262406082c9134a18e4043807b0a8a00840fd8c990d9e00940a7833b2aee10f408186150dee3f82081c087114a05b4025879313d2230495a81cf02060aa219dc639004207ec21189a51162123c23a82a70296036c7fd41fb8846262406089a50c7222c4043807b0a8a008419d81ed03f6123c34f86db1dce333423b903a867755dc4e28783141e3f84452816d023306542b188c081d33ad41328e6a80ef03dc03b8827096d02b62c784ad0cc501ee0a28639004201ec09e833a80f701ec3bd8145028618e401080e9015a559c06940e9828604642b140ad8c72008403d877b0286247c277842f015a03a47fe442f90a204663b48449156d03a60a1858e815b1324056804101ad02b614f807b0ef61d0c31c8021015a03a4abb8639004201ec3a1877b053e02b4264886d01ad02b60a18895005e0464a37407b8c721954024807b015a010422d407b8c72195402485fd0bee151401088bf00f620ac0a1842f01ae058406d80e31b6520ae31c88290ca913260a2816902c618e4010813d0f7102b62a286390caa00842fe807b0bee0a7c415816b02c605a4056842506ca206c24784c8905718e452b80d690530124025481b822e1ee240cc69d09d1200e00a91aa8c9735a42358dda88bb3db422e8f64864b192c19289f68fff0b041b847fb800e041405e87f6806b287c01a47f7885625ea0e5c10d23fe286a00cc0190395037606e8dcc819b00640664101803204020a5c01902951fce00c894e88d30064234451f8032147a186c01906190bfe00c82fe8fcb00644f742fd80320bf2243c019090d048e00c81228277037409d42278032089a140c01905011f7e06e89388c57037431547d981ba20f23eac01910f5156600c855882ef03740bb4599803216623e9c0191601023600c808c8f8b006491f452f81ba14ba086c01902191ee606e8b0c8f63037457347a581ba2542217c0dd085d1e8e00c941483e303740f8479581ba2b5a3c9c0dd157d1e3e00c8a52851f0064147478d81ba1fda3c5c0190ff51e2600c87888ed703743e2476181ba35aa201c0190805199600c86648ebf03744d1444381ba110a3adc0dd13c91d6600c89008e4f0064393474b8032291a2eec0dd0bb90f0e06e83c289430064250474180321ec239fc0dd124d1cf600c89668e7703743dc43b380320eca399c019138d190606e86408e63006445d472580321d7a386c0dd0e191c8600c87588aef00642bb452981ba14a22bac0190ae9132606e84c88d630374358471f8032380a283c0190a0d1c6600c8b528e2b00643a0444b81ba112a382c0191a851c0e06e88d48ddf03746e846e980322a4a371c01914951b8600c8d148db7006447e466f81ba19ba36bc0dd1ab51b4606e8d928d9f037448a46c781ba367a362c01929651aee00c873a8d3f037438f469b80322b22346c01918811a2e00c88c48d1300645b0467b81ba24fa33cc0dd11cd19d600c87a48cdb006452f4663803225d2330c01914e904ce00c81328cb30064533464b8032200a31ec01913fd18c600c88ce8c530064520462581ba24c2311c0dd119906c606e81b08c3f))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc03780070d760cdc06b81f3017a0a940bc80070d76371c7aa85e11df50cde6e3841b1ff50cb610080cd18c10ade4b18400853726d4a7442999b8e09c47ff41f385324d4c0f99125000e03c4153829b01b62694482429b81ae03c415b82a703e6481414c80071b8e0a9401c84e1053618e43e6846f262d0ade0f9829909c907ce06b87f1052a02fc0a18045054a0a641a68007027a1da421589890d760a9ca708dc7053618e436882b503e60ada14dcfff0f8a19d41388afa8533035c1a6800725e20a640a1829508561fc426c84d71a52338c8e486bb11fe371c14d8ffe853310ac3f880d7224a03c400392f1069a0a9c4c486bb29c2371c7ff8299183223fc14dc2711df50a6615392f1000e1aeca7089a501ae0d941a682c9054225541c694e7145223fa143c7eb00e61e2a11ac9d1067507ce8fd802b010906662b1804b032a06620dec46b113e42e20cdc4d3009505fe42c930e8137026c069409d8966127a017c9cd22860a2c1b8401189c20dbc4518011024e4404339816502da4d84942819b026a02741c083eb005e1c9c61b81bc80230dbc09391010ce6228c6a98335065a00442dc817f06e20a2c01482a9007e1d5a0bfc8a306de0cb400885b91aa644043398363139a012c1b680010c3e1b7c27e81770f0e4f2a0bbc5290e0e2b0c4a5415183be0bb20a7c36303b504d69d3837082274894109403d9b7e07cc018803b9fce3bbc0248fe9007a3894a84803b090611d409a90b3029e1efc38990831f9e0a7c7c18113277504d677785a5053626c47468fcf0082058409e816710da05dc2c381cb27b500ee0248fe91fce3bbc32482c90ca2194c01d81350b4a0a6c4d884bf1d1a3f3c5678b6927b6010409e8167137a087c2b4858729de14ba01ec0491fd23bbc7f382a7007a3f3c04b89b10e26000c38886bb0042147a01dc03b216626d43e18f83214e0a7c8558fce807b120c22c804905420a9c01e8fe882270aac1b8403d9f063f3c309886506e20aac3e840319b7e07cc005c00b007a3f947f3864f083201e2005c03d1fca3bbc08981250ab21d2c0188041007e15bc7468e2508b61f1c14f87ad0f3a002c7e7411382261d1c285861f05922554901859300fe2852089c50b0f3e255403f403d807a3bbc08981512a123f9c712817f053e08d47c1417f807a3bbc0898151050e0aa20a8c1510005044e7f28fe70c9e102c77783c11e9604942f6880d10be216c71287c9214e0a847c183372806344423381131d1900f622c8eef1fce05fc092803d1c4a08d47c18287aade108a11aceef1fca193c19b886121064eec1558ac4807b01747f2864f08b200fc1508f83007a059c05f84230532183a01ece8d007a08d44da417f9fca3f9c22c8eef0782102c4068e250c9e0a847c183370c2605fc431921f05561a0c7ed85ed0fd23d2a0f9cdbf011f3f9c1528e252a1207cc047864f237e3f920f9c5ad0b4e07ca047c2a3053a3f3c7c18613011e42b4430886921061e7414392d3182a0d9c7cf86571d190e3e1388f6a86fb33044378cc886d70d4c277807909ce03f43ba854686d324f41b84359923255b21a9c65b10460d4c32d4355813e22921a9c8eb00421ba219dc68906762f8a173c1430f6e0b9c0a084148677159c25284b517ce00845f5432186b22d2a18bc4050966129425a8b0716160084587423d8ae60fbc34a88b90df61be4386897a828308f40a042298c7208a200dc5b30035087e3a1821e837b00840de431180420fca184c3ad08850bae37f888c852b050c3c441eb83d60c22134c391079d090e18b824284ab0ecc35f423d82d6213210fc74f0aad079e2cd87a483b3010411e41cb8d5242920dec05b04d106e6153836a801b0c5c006414f8b5e42cc2c291ea80df06e40a780bd06ca06f4041808708421d6c02582dd06e2120c068926701ce01ba0dec1b922920d920dcc14f042a050c1b1860106e21eec4a981b92b36456433585e6837302f4088804b0905053e07680bd042a050c30581b906c60dc436e800512a606f48ac959b029e285a0decab50906187c068806f147203bc32283df0dc106e60a1805b05460a94703418f881603b40c7897a8323191432183fe831f050c20580ed0aba25ec8e4865e831b1afc076c04701da03c60a18772808f011c2a980ed03160d941d38047037e229407880ef14520eb430f857700b6050c134855d105a4c3c5b540f18316085402381bf07d6187c45282c901e103b6023818b037e085407688a50ad20b2408a85a28317011c000877d042a050c0c587590126187c463849d03222f3a0c5c00101db011c076877d0286045431c9145093244940f341298aba011a000c0470aba0002079d19100bf100c3e284a10b3e26ac17e4001808e050c10a80f300be001c0de80010252053c0aa84070b2a2b4c50b412980be4564267879e80bf03cc0a182152326355c516924f00b6017c1b285d3025221e44c84129842a34a427f84070b2a0d52079c3650f3e18e40a182150252231c93e8d57031a245c24d861b01e64c3c60f8b6a8253011c0a982150eb24562023c18f03720c840a188b7039608541b1804703b2197c065879f059218e40c589890da255dc3f4868120cd011e0c881d9000e456c45b8129008e554c852870b090a13a41b786b908060fcc32f90668397050c0dc88b7064207640c7821506ca) (ReplayFast.packedGroup 6 0xf3440387db059200c408491a502d6031c08687e90e1e1524252803b05a9043621382d4821300c400e80070c92031c7498eaf1d623aac6fa82a3053e169c85886111cae39cc4308ae904ca221c40a91b909d9031e277802706a60d3443b858f073e32f4063409d8752477c428403b8062008421489d5172500c6018801d00762adc3cf40318062194400e803b0fa61e7c1fb957703da4a7a01dc829004d00c601380bd0139009e01380d700da00ec01085270e8200c2013c03b0042009a083c06d0079026628680f4803b00740108099007502de01081dc8133007431c80992ada02da07cc63912aa0cd424c80cd83ea069205bc099003a0d3405b82c9004200ac0ee80cd01cb338c01081dd0c7222c44c4802b027e30cc4cc875f24462a6c2b18a5a819b001c3f3864b04e24fca05bc01d004202640158639000e22c415180ed015a3ffc6e382cb0f1e208204cc01d0c72008400380ed01321df411486230bea1b542fd86f5075e1dac40182a88133007401090a52aa6026492c8ad90b6a46ac2e685c90e7e1b5c00b90a109d10266329801d00424294aa980ed017a00ac31c8007013205a40b180b7019a0ad41b981451035033636384db05e214c448840b7803a4e341b982048133554c05e920509320b6429284e509c20aa42b187fd09f6226a044c007041d00ee01580d6804f035c03681ab007900763cf801d01ae009c4c4801d01ca00b60368030804f007401386010e8200ec06b801d8592001c066836502a6007487782150e56027c3768450803b03341b28153000e18b401382a9072200741a68099089e114481889dd0b26162c2cd8025013e204c10288a5040e1e7c05b84d1021204342b1872d11361a7419c842902660ec432c85db27be041c01688e10e3d00b60038649005a06dc044867f037a03e4182410d8f3e10a405e84de816f03341b28099089e2774228809f114a0094003862d004e0aa400e8d2923d21ae460f83bd0a2e4c5c1248a5b0cb1026606680070c5a009c154801d016e0ea42a886fd2182422404c8138816f03341b280070c5a009c154801d075e309443582e3067209243cf80070c5a009c1548391029602dc086414b86aa0372086c6590266001c16382d70e1e11ac271810c819b001c3168027055203340a5817f075e1c243cf804b123221620bfc53f0297001c3168027055203341b1877d089e531c22889dd11da166c012809f10ba081435682b3075d0336003862d004e0aa41d690ef01da050c10a81d31a9a066c066844f206205fc27940cd800e1bb201cc4c71b8d0076013862d000e0aa41648a090a4207ac0a58335124600742c983e512b20ebc0e39134803b0b24504862d02960cd44918007004e0aa431d8453002a007404f92010eb622c41d74027819a009c01c879e804f474c2c58453004e0d520d5c00701261d02066c0cd01ad052e12c8b8904ad04964aa8428819b03340158989011e0396a9e8740819b001c06b80930e82023a04ec04b0057001c04e802b2a12131401584a905a501fe0d582d4805700ac04e879f0c7201fa015c0e5019a00ac020809d12ae1e7c30f8ce72aed0396066800b0056010404e84c500da164c972803d16c60ef427e40cd8f3e18e426280cd0b96554c3ef40cd813a077402d895502490276005802b0082187c2bb879f0c720274066848f114a039405e88b1134a05fc22a938d03e503965b584fd09c2339c27d83e4819b187c0158041013a03340fd861f00161e7c0a5809d019a18e41a688b1131210344cf8c1913310336003809303a102763cf8639000e0274049956c813b1f4c0a5879f0c72016c0729521027e033404e8c8a819b052c1a9834d21a2202443a84370eee002c277802b0082143427380af09fa033461a867709862c4c9118c868297001c22f802b0082187c003814b012607eeaa980bd19cd07ce29884dc82971e7c31c800b0056010402d861f000e247c9f988b103a21f9c0ee8563262214b413288a50b8a2b4c4ac409784ca3d8a023c007055100ae04580590ba246443cf400b81da025a003c02b03e600fc005805b0e8e001c2ac82fd0296011c25081fb017a0a9c24387e507463dd20fdc14b03e6002c01582a702d6016c00884028297002c0a5802b0f8a001c17e84a103f6100c15393d283f707cc005802b012e128400382fd007e156402d8747054e012424389a107461f920a5c1f3001600ac02d82a708061fc402483fb02d60042015c1f3007e002c045805903f5002e43882a703e6020c00585f70bfa0e5c04b8021000e194402482a50ca60a8401581a3114624d419d871901b627447e7402b86ae07ca005c2a7072e0eac00581f30106025c010800713122694152814b0056000c1138efa8057020c05f80dd00562d1421193b908e10eae0f9808300420d5e01f816702c2170c16485750c1d002e0f98083072e00fc0058adf02ce02fc358400b83e60e5c4d284230106052c4c4853d00162554857400b83e633cc005432588de2712005c2a503e60e5c04b8021000e0d5c192800a86af0a944c481f3012e084c0038fff1186268433b8fcf12c20d5c2319412872f20a44c481f3114e008401f800700962b4c09d80830812108a0f9c1f3072e20a406b4397854e0b241cb80d703e6240c8a38335017a0a9439b8402872f0a9c1cb40cd98c21ddc066439781ae)) (q (ReplayFast.packedGroup 6 0x15d423a848f081a001c00e861f059200040188365001615dc0b28989069600ec2ba8639116211d42478c1f069a23fc003801d0c3e0b24000803106ca002c2bb816513120d2c01d857508ea123c23e829f004e411c00a88171ed60fb4811403b82da007453c8379114a19a41d784f70339009e0b2803106ca26241a58001053e002c109816d02d615dc1a68391003a001c23e863911620ebc19691c908ea0b941bc853d0a9e123c60f8055045e19dc01381e5065e04b4a724027a96a192400a8683004e16f411586cd0bd5009e04b8f08802b52d400e84590c92218c85689951da50006018801d000e022400080150076017c31c88b11312054c01390af06961aec1a682c9055201dc30f88fb184611d41c0848f183e3dd447f4077802a017c31c88b10076009c35d8fff0002001ca738dc7083a1cc405540278286009a01dc0770076000400e800708ea01fc1648a45055101fe00080150b720074003847512fa262404480310c7210f417b920903161aec1a6807f183e1034363836f00a901fe29491fa80ef00544c4808900620074003809315a6256402f8639093247ec0af820308f5017e01880150126007400387c5080619d41af82fd09420e8423d8a130a7a017a01dc015011200c419a833f007601dc164807f01270ff4458407f803a001c569930f07ae096a03bc98900620074003863911622b4c4ac849908f6080c1df403b92aa01dc00a801d08062aec21e863912fa022419f83350002001c933849903da0aa401d849123261aec4614077802a25f40448335000200c4451895500761f1425093d305f900ee08d8639028a1b4200ac01512aa00740038031002a172c8e38475085a194c328800101120aa41649301017600ec06b834d189201bc35d8dc700ee01fc19c83370d760bfc02a80f71c3901fe1a1813880ef1ae41a191e8807700c400a85cb000e000404492e50ba614cc0f49128802b00c485280890092007400384752aa6194400a861f0aee285460f85cf028a30da00ac0310ca20074003847500020aa405295530ebe2852000c0890062007422c80070c92016c0009553214a22cc2da8ad9235604dc301836d069a45e405e8015002e13a409c84750a564284177842d00de11f405d86bb1b8e1044521832d05fe01dc0498054804f0074003944080030074003847508f600043bd897d0aaa00ec4d44001811200c40a982c90002446ca3480272569000602d807f0062000435d94e11ffe0074003847b0a7a0274040856512d61b043c8409d80620cb402d86bb1b8e00740038475085a284c17f80f701271e4433e8416811300c41b28665020e035a03fc05b01ad00ee00a92b4806300c401d956c80d7347c6a28292808f13ac00e403b8c6a18dc01885e926a500c63288031000e124a018c049006200ec00e88ef05c2188c0239211075d011e00e80070a5611d400a80a52356011a01dc77d0b6216740038093003a035c36a806a806318e4018803b022a126201dc6390efa00748a2800708ea10f42ce85b10062188c30485f50bf60b842ef86f508f65184ab180492592004c03391ab008e071c270816912d900c63be801d228a01242fd87e103e210f4188402b800e192416b8d8d090207f40de857f1ae1009e00981e6803b0074003845f015a009c03f8031000e00ec01580870106008416480b701120aa434588a50f26430c43b92031ee90226164803b005600840418087004e05b40b58089003a02743bd86950c2e2844396872306ca04e426e870307721d54283409d804e00ec01580b709de01fc0418087015a00c400e83af134a108c0cc8955013a367205bc027059200ec01580210106021c1a980ad011200c4003814112820eb41d380d50f460e449ba80b706c6269401388590c5e19843f98241049902de0108031004e0d9456983b9289d00ee16480310856001c056803100fe00ec16b80c7016e039201dc07f015a02dc0138353007600c41a6801d047e14840f587e90a0a456421384e701fa2f044478633190635041b1899881cb03dc27340c780fe02b46c3800700660d4c01894b5004e0d3400e86491bb237546b48ddb04ca242c30890b10d0a232c430839f102a0f146e3933f100e0a7c3ed8da72372221a05bc031296a00ec00e80070c92102c015803316f61d9451280b71bb200ec018840b0056104c4aa8a34816f107c03988f9205d022604480ad816e1962044c031015a031c03f801d01122aec092879e818f02b4013807f00620d3400e9353018e125c07240c7806210ac3cf40ad8056012c013407f804e01fc01592b7009501fe03f80310856127203fc07f004e00c400e80070e8a1df43bd836519c610ac0768153015a07744ad84e70f3e0a8c7ff8dc704d634a428b8ee901ee2aec709407f800e007422f403b8076007400382de8077009c01d835300620d3421b8359027d00ee013834d000e00ec03f87330a7a0b9c013834d00fe1ccc29e803104761c5203fc027069a0d4c01d8021026600c400384370a7a262403f912905ce08ec28b407f80760084122802706a60d3493f8677018e00ec0138353069a001c084403b8076009c1a9834d01da01fc277403b86a61ddc0138353069a001c01d80ed021310dc29e82e6807700ec063c4ef018e009c1a98031069a10dca0682d50a7a00844cb84688077009c1a9834d0426) (q (ReplayFast.packedGroup 6 0x2ce00080b280eb000403a417f80020a3a0bbc001081d057e0008b2681930004064415d80021e5a0a5c00128f50526000873c827f000448640578002015a09dc00104a904de000876682670004392412d80021c82061c0010185038600080e082530004382412580021ba208cc0010a1d045600086e2821b0004370410980020462082c001112503f6000868c81f3000435f40f38002178a076c0010c790016000800481cb000431840df8002052206bc0011681034e00086288197000414440c780021eca05dc0010be502de00082dc815f000415840ad80023e12055c0011b4102960008af2813b00042b8409b800245c204cc0010c09025e000860a812b00043bf409380022bd2047c00117b9022e00084ba8113000424a408580022c3a03fc001182501ee0008c2680ef000463e406b800231ea030c00107c1017e0008c1c80ab000463b404b80023012023c00118fd00ee00083828063000460b402f80022b6a013c00106e1007e19a801e804b0a9c00e4021800225ea00ec01b008a033c00e803f01961fec0ba401d8036033c022803f002e0a94892802f0002526c013401b800208f415282a1003a00842ad855f0b42034c30c8095004a00c413687250076006c8b8403b806600ec13980471fd20c54777404786be082c4f98a0a80770e640b9403380021a6a018c4d902e90096010855b052a00842af855b0542009400e8031009200043fb4031800200842ad82a5004f0dbc34d40258002034c04a85a10c3215f49ba8d9904da1c92010c00100421cd402486910d32164400e82a1047a00941b8836502a6009c15f818904a6001c33d85dd013610f42158af2804f00049028724804b00842c882a1047a0a5409e80bf0ed200041b88db106c900860008735009249242c8801d054208f4184837102ea04f488e8757251e4e1c90490710dee109c9cd82171f9d0076150801d004202fc388855b0b2249240128001010618643b489570e4a52949048cf2804b0004010855b24921c4400e80bf054208f404180dd02d605b430c84dd294a04841b882bf027100860008483003a0a8411e82a506e200842af83250b4215f408280030382186456f802709a614449ba80251111009e451819701010096110867a804300041b88591004204bc3ab872501a607b4925402180021cd402e8adf0c32243c2be810526ea0bcc34d401d8002022c3a3805912f600042ad85910e49002e95a8734800f075c31081848003001c00e9219003a000400384751426009c0258031001610ac043808308461e540198025088a00848b385c70b7200ec0474021801600740008021189e513a01dc0010096002c211844d0ded00ce000800b1312008409d93b8806321c40004027803a001c000847b0016008443884d3004e00ae569944e804f002c4c49128802b175c1f380848017002c024801d0002001c23a921900f61804164815701ae020c3ca8a9122ea194c32887171c5614ba005c8290003002c018801d000e00541b2833d000213a4164823280030b2400a801d0252084c005803106ca0cd41a6823f00020e443f489a5004e1d8c3bd83af01f2069461284a10cea1f140fa80f30fd60a1c2804027934a000400a800b0fd20074094803106ca0cd41a68391000e2c448a2865507b6018431a8027075e0694612955508ee03ca013c031002a26941b2800b067a011a00ac00b000200c400e80d70aee0174164808b04b605742c080410b12165429a822e8017002c06b800b00da00f400a8001072200c400e800705a6026423d84b30a7a458429c4015802a00c4013823513a233dc1af8032804f002c7f0401580da002c01e800b0062274467b86f7244e1424500400b8016000400e8007002a009c328889b08f5009e3bd800b003a00c41b295530e9a473c301401580620d940138201001601bc0a980bd069a00041c8801d000e0ebc1968015121211d423d8639085a10ec29e82ff0056172435c833924b223fc02a81a502f607d424c85d31a4e4614489867d0256151c58f402b80620d94005806f0002054c1d7890909d1009e005803106ca01bc0a98001003a001c0e283af1212005423a847b085a10ec29e8639000207141d782130bb600c41b2834d0722194c274898f0d3a06940bd802b0102009c19d402b8426176c0158317006612cca1e839a806712cc1dd402b878a203c4028027005647d42598348805712cc23240278a1a4f7a00ac03106ca00040a9800b00de0ebc48482130bb60d341c884a10f8a06b43b883c9101621fc40c86ca8017000415180ed006600ac0958001002a0a7c005834d003a472429e80268057002c000803106ca005414f834d0426054c4c4834b05a200ac240800705ae363400e84590c9207f48568861210644e41b389bf075d00ae018820100020e4407a8b4f09e22de4a4b80af10160684196402780620804902802700563aa407a8b4f09e22de433e80af065900ce00a803106ca007400091c9296a054c4c4834b053e002c1a68459000e192450884d3075e140c1b388ff1b1a0b5c06f8480804f00c410080010722007400385b9006619d42788b79004e18e424c80af29c605dc1d74033800e00cca5a801d08b219246c682d7090201ac14d81bd0632361a013d0d516f10056671800b82ca15dc005861f00620d94000801d000e2624164834b0076) (ReplayFast.packedGroup 6 0x5d421283f5004e28e432290cb00ca070c10f809503fe0d040d24085823a027a03dc09b016e1b5a03bc05b014901c6098802680d704bc0134061815a0a7409f82c480bf0a843b08671061624a2023c097000a34845b4403b81c638ba016c02d00c2102c0138019008e0d842868437096612c408480a50042150c8f1803a808f102c07c402d8816025c023840b031e0084016832080ab056c4b740478032082c0184019824a02cc0388077003212d4035401980be036c03b8211015e04a425a8085129a011c02a811d0de2006404f8a9109c2469c25c807b23820edc353814d107220140458855105e0354317931309f1027e09e876901ba360a045c05503062a4427091a7097201ec8e0814d21250066094805f0d2e1a3c00c83c280ef022c19580770c1a04a203bc07706a5022e04580df0809022e092819f01b6198c02f80db015e0e6c059808b025225341ee80e10a3a1bc42a081d51122468438d864d0cee042c21a8d2106c6027c0ab86e482170edc353885481c31bc42a0808b076a0e740ea88011122433c8d082d10c9a469c42a86a70869036e02f80b30fb20492042c12502220c5a03bc4ab011501c6094860d02490196032809a80bf04a406d8077024a037c04280310c1a01ac2a1805f00e2011a06fc1110249036e25a83bb00620494094860d02220cac202854300be01c41cd40c5a4ce009a059c10b096202ca053c00d0e8e024a04ed2db004d024e2608026812303bc32281170ddd023e2d284cb0e0102260f78030810341740184061896212cc030407f850a00c203ac8a30061017e37883a5018a44fa018c09d006100960128d3c806744bc0249512806301fc02f86bd01be0434019860d022200c4049811d0112038403a808081130fc404840818a8610dc19d407f80be1dbc35e80df021a00cc3068111258a00c404980e1272a212c40880db0675017e19d807f010208f402f803301120e8c08a4089810201fc11e805f01be00cc09b91d480ff0434019807f01121f64040408986761ddc1c88089130a01fc1d4808f075a024c19d80df0066211c3da80a70ad62f4c90c407f8722037c01980890422017c03f812d026f203c306811101260754018412d830a0cea03fc05f06760e4406f810d006602244a691d500fe203c42387b50222024c1d7854d041a06cc28c844100610456088809281b72ee405840a78ede4e548f98030813f469c357851b05ca03bc0f183c3010e17fc215409d896a0274040810d0066037c3ec860d0ada0ddc19d8111022a198c1a7409d8066043406f809d096a00cc06f860d06ee027c2a181110229027e019809f0ab612d42b086a10d7a1c7c826864f014e211443f86c90cee1c441c880da814f460c19d409f896a00cc06f860d06ee15b4378830d0ac21a8435e871f013e029c38980dba2c20cea053c4b50d7a1c7c81f409fa07e1db4327864d0d92214c44181e1108e0f6204ec3f1276e02464a480dd084901c6012921880b7336c013400d801a016a025ca39004d010e2e186c4803303bc013400da56e0a7415182a500860034388804b00e202440b2816b23a646ac272858b0a9e444404f8027013a4f8c3de812f0032285204ec027012a0d9401180190139027e38891d309ca153c88891d30b161c4415286bd012a009c1b28023246200640738a148123010c152800d009601c438886e7235616dc048813d18e10246152800d0106012c03880dd087e02443ca8474812307bc06f40719606195ca4d404b8106010c3c98395071a2c0c3a7804b2a26010c0418b03009600343778711054a1b9c8d5807101a603b41d280de80e31b0c04e404b9b3204b2006c2a505461b9c041829d0086029c0b584e5001a4a1430c8562801b029c0b591d30b160a94151829d01b6027c27081970dce440409b800d0fba3ffc800864f009500360cb815f0122088c1488d89001a01c20afc2db10ed0036006871304863862048cfc11cfa3efc0488fb6813f027c6734137814e05ac27091010546061a06dd1d30b1a162c041816b09c205b40b28043114a04843c984bd16ba24cc06d8755117a052206dd12708be061c0af40a7832e0a9415186e701060a7402186e5014e0e548e98589026e07bc4ab80810d86065490481c901b609b40a441958eba036a09bc2a3053a029c8e985890086020c1ca81970dca0a94373812b027a1e540b381a30eaa21f401380db025a1b0c3ee8751010231ac2778137141e0654a24925f06f9068e0b080830f2a0a8c14e80a723a616240cb83470392108c0d180192671068e894958309aa02320aac0e7004d029e152804316060374053886d03b2195c2c4858d0c5652745b4858304ee42ba053cb0301ba1b9c27284e10346255c0ef80a70a4a13440aa848b0eba449c07241d18b3202c20e3c9211d4907162ae84dc83830b0415f91570d560dfa0dec2ab004d06de27a84b500f106b62f28472826b04d406380b1096a10e42364135820602c40638135096a14e209ac0b1017604d41d191db101e0e8c05884b50c1a07541ae4135816212d429d4001800204d20d5c00106d506860008368833b00043ff410b8002042a0c4c001031104c60008130833700041304079800201e200cc0010031048e0008122833300044a141978002120a058c0010161062e00087d4811b000404640d9800203620c2c0010e5d)))) (q (q (ReplayFast.packedGroup 6 0x18c2394057804e00640298031023608b402b804902f201dc205803b0196082c40f83a9010202540d44081800636fc2f08f4a80ef015c001808a80af000c215805300ae135c84d866927b64e1c1bd84d90a6e000c1d38a110cee00c411694b5004e0aac00c82a7266e0a7c08d812b07220b440fb939b00f206dc3ba8077057e0b0423f82070796202c3f6831f06b6051409d4077800608b46be823715ba2e2c3df824f11b5015e001842b00a600c400c86e504163f84013811b00ae0afc16081a9067e0d040dd80770752025203bd101075e226c26d4057800608b46be922729c50156018800313a60c3c4c5405380a6015405e80030856015414f805721ee01da02bc055004e014c02b89df0102216202bc05500a60a7c19a805b0db2009c05e8a1111a6263c88083af038a1e7a029c2a700aa00c402b822d02f202a4029840b015e4c142f0804d26b2020a057c40b0062015c0018427038e43cc3c28082815300c402b827104c6009c0e382f90105014e02a803100ae02a40e380530f0a020c3a484e0815302bc04b40839ede0c64732405380aa00c40e3822d000600d40bc82370f7e1f2c02b80a921e6020c18c8e431ede014c128832303b640e414f83d5021e1ebc7cd4083806202a487981c7045a000c01a8179046e1efc02b8ea71d52020c73240a980060dd2041c7cb00a616fc128832303b63a7c14f82831ce1015e0018d770632377202ac00302e90106001822d00a900fe1168040800319dc3348001016203d43b680270106021c0b2816d069a00c4036801906ca43dc464821d0672037430e82a92a4e035405480fb144e152a000c66902ca05b40588363004e1a5402b86d90da600fc96c83850552000405484a3059d02ce02e8030815f0d8c6a940a78416006203fc04b0ce90176116848c80b300b427880b102ca05b4013818d094e2e1c02580ef0c8a017445e8617005702541bf4029858a009a001c003018e000c0e8800301f1003e51c80a48007000c03f81068007009c0b68003045a003c0148087010601641b290f7067200ac15d85130c3900ae007822d000600a402c836502d605b4154802b023e0de4a4d402b8552009c02c90f719b60d94043827f024e549c6078049142200aa02cc02702d60d8c0ed803f0552518c4ef88a505862164270403f857602e44524029801e00fc007803102d608b402c80290021016604b800f21ee01642bb802726ea0a2c4ca4059801e15dc44e802702da000c116827d055200fc1b2802926ea28441bc82c300b100a604b8577113a009c0b585b903be280c0148059812a29ca01fc57702d60d8c0a8400f806205940b5816d069a000c116800f2b5e02bc33b804900b2029c1a580b5007e1a7413e82a90722030400c802d0202202c43f8027007e09f466d807902960aac05d84a70c8e3252053c16d02d6003cad7802d00b201e4018834d003201b411f80a70722040440587cf04f2193c4784059806202bc024802702d6000c11680db007e02dc260403f845a016414f87f904ca00fc18980b2807f3a4c17d803e80b328bc02c82650689036e018800f015e01240138165000608b413e82a9016e012c8f4928d289d03060748bc71f9502ee9dd87d70f3a11ac47440b78106185c15f88a502821e4c1d740b5845a02d2057c16b0cb9003e018822d02d646141b2802702ca05b4001822d0d2a003c03582a9119205fc15d828b057a03743f1894680d70d9402b80870d2a1b64013816502d605b414f83af03821e4c0d081af12464254452874f01ce222422b84d308f20392007c3650d2a1b64024802702ca05ac0b6800300d602b428590c7057e070445281bf001e1372056c04b014901ae0188027045a130405740599e5609947bf404180820c4c1f140419a1e3a4a01fc0411465000e035806d00b200f401f808302ca000c018805900d601b401e88a701ba05ac0b680ad0092009c05b82bf024234a404fc09f09b902de035806d007a05ac0568049054e02ba059c3011e7502be11687aa815b01ac036803d054e08b40b5848d0061000e00185dd004e03bc072409f884611bc5114085878a4da40914059a16e01643a380270266020632280a480d709bc03582a71ffe0c1c018407f80320d6c018406b869a01ac01d89d1003101ae01f878100cf031405240639b7e03dc472404184ca398201dc03b0082021201dc041084a012401d806301020a9405640638076009c019948d009224dc03f811b235a018c03582e90d5e027a031c247098100ee03f80af235a012449b8033004e010401d8063098241c446f804508c2225488095670495018e013823d00d622540228327124a0744063403b80d2018c033809d007502be02480af00fd02b6024807f0bfe02b4057d1ad010102b60138033291a24dc32b84c1055201ac0bf85d5013f046c225833105d101fe0ba80418092003421081970082030403f404180620034020808302ce05843ca8475054e170c44a905c810b109488e8cff02ea012449b808519fe039401391c907121a4a042c049126e00cc2fc85ff07ea1f34042809f0ef217c446f8147004d027e4a680330206027c21984490ac651740d2408b811600840528cff02ea026c6908049239224dc26a84ff0931026e14f80708117025c0ba8425023216d404580bb01b203948e484d5049626e2045d11d244a) (q (ReplayFast.packedGroup 6 0xd41a680090036000c116814302d2058c671808510161fd402986950db21b4c023828d055a309434388f280a7050c013836501520afc0ce833d04a6081404081ce809f017401a40478036469c1a68009000602a411f9071084e20d46428333185500de01b80bd014100de01b8034807f28e4072403982a648c40ce8189067a19e40e740358012031a00ac01b2b8e00d405e82711465002600482a700a2013c00482a7017e03440678053002a006c001822d0062018c05e85ff003e00e41b782630de605a411c4015847a006c001822d004e00c448e8737007e371c05e86d302d2011c00a842680a7002406780bf05420a9c0278027036a006c001822d00620d9439b803f017a05a4213809100ce0cf400a40098012014a02bc20b00ea3894a14910b00ad0026027801b000608b4018800900d2009c260805f017a007c059803880d30a7c034819900d2018c0278031004e02f405085ff0daa006c3ec828d039a181c170875305024ea46764069801200c400d8003045a01a40478099817a007c01c826301261bca047c0690062013ca0780a480d300c400d802706ca018c05e807b00de1624050816900d20194129875101070ebc040c1450e7501a6018829f004e018c05e80a106ca054c00d923101d6039c3b44067a46203ac10c4063809e017e001842a806f006c6c28271006d017600d80031ae609c402e40098062013c001842b0816006c00180bd1ae6017c0048062809f019c02782a700a301dc018404f80ce0144153823d0062013c06780bf0542006c001822d004e01a4134804d1b8e02f413186f302b20202034c031003608b4041405180ce0a9c02780d10542006c04b802d009a00c4134917b01fd013e06882a70162013c11e891d00a212d4278405180060cda027c031069a00b427880d115ba082404b80b105420a9c00d80030032009c1cf8085094e371c7ff880f170e16ac9338cdb260a01a40278051037206045b7408b8092023a033c06700a700c4029822d0036023c26c847a80cf019c00d822d0062022c04c40b384c61bca04cc09900ce02d411e81b7045a0aa4001802709820a2c95580b2816b00c404c822d00ce0aa40018097004e130414587a101fe02ce0238dc6815f006c2f082711e85029600d803e813308b4033801b0062020e041808b817a1cda033c29f0116025c05e80270062028404c80668143006c32e409983ee33d4ab1408b853e009c03381f70132020c00d8475085a04440be8079075e0734045409981060a7c013806703ee006c1b282b723d21ae4322800301e201e423d847505ee226c216808b896a0bfa041c00319c5020693380a480ef01dc17d8de080ef006c7d483071f3d01d600d8fe705ea3efa029c0530036165c7cf40638036269a02fc01b1819017600d8fbd0606412202bcf8327763f9a029c2f506023a32023c0310036011c7ff82fb1f79011e01880470f0a00c400d808305f63cf2023c01b0006538420f82fb1f7500de00d8003014100d600d80031b8e0c4c17d8d74803f2fb400dc031003601240138053045a00d400f80cb006e0ae40178075028623d46e7928500ca0aa40228351017e158c0d388ac806f006c01a801f006201240138053000608b401b8047023607e466d8143055201143ab801d0192062c420401f8036009c02b801f0036014c013822d09820ae40188049000601d401d8033008a072c63288f5223a0a5a02bc053047a006c018801906b60124013822d006e011c095811b03f20aa466d80450286348402a875703b6084c26d817b01920f1429e880f15ee034a023c003045a34d47498319108100de001822d04ce0c540b84035803600d40248053012e02c4018822d00c601740fc82a90b320a5201ac01b004e014c01a8037003f1adc00f89ad0c0e041201bc053004e006c01a8049047a01bc48e80031b8e08b40bc8037081601da01bc0530036012402380b2806b00c40248003045a04d4019911d0396478447a401b8062006c0298003003200d401b90f3003e43dc0c9823d009a0e7c1d0842727362c82026c003053100de0548035845a006ca5a805300061e8401a83650d7a08f448e8dc71ffe538401b9305091201342dd825d011500d600180530f42009c116801b296a0c8c19a8363005a015c334803502d20874154801d123a022a01ac053006208b40018035046e1efc3e580810115015e0298031045a52d404c401b804e014c001822d003200c402b811b015e20749c3828b274e0aa426c804500be006c88e8583071a24a44f3912f017e082c0d38fe2815f00c400c8003045a1b941058dbf015e09cc18a82cc815f05cc3d3911d0732453448e40998132022a054c0a904c60e3a054c0031a65026618a80031bba17847b7408b800601dc6e3408186260204752408380061f02040ce65237635da031c063006101de2f08f5480c726c46eb900280af00c42bd8e8d06263f3a02ac27f0409014e029811b0006015444e8739004e0a7c02b8b6903b6518c1b285952252081487a82c305c2109c038405780aa009c029811b00ae018c0658169028a09fc53c406380aa0cd46904057800610ac02a8027066a003a02ac053054e00c400c8057103a2da471785950b1a0ea402a806300760262031c40b045a05e437281c90416020202ac0310006072c3728055041601e40db8fe90cfa) (ReplayFast.packedGroup 6 0x1c0bb91ad053a02ac0b78028800f00c400780090076001a004c00f017a0024018816b001a00ac00840098016050c00780130016006c00a801d054202f42e091ad00b6011409e80510192002200ec00f017a004c00d85c1001646b40298008802b003c00d85ff0bf2004c00591ad0126067414a82e1017e181c2ef8169002a241a00dc00f0016004c018816906ca46b40b1892b002a008c150805b017a007400d80fd003d008e007800b002600c48d680bd055207e439b4015804a1da2009c00b0286002c009800f0daa0e44095834d00620064042880b0fda00d416885ff002a0a040238205070e010c52184d50d6a023200ac5ff0bf21b5410d82e10c0e0eba009c391001604ac1a68031001e0064042880b0fda00d4168829f06ca05a403d81630b12004c0278155009a1da2009c06500aa0094041400b801e00c400591ab002e004c01180bd005e0d8c902912521960054174818680970d8c684402f8546002e0078023006202f400540238062003c0119205224a00bc0bb80ab029100be05e836f005e032c05e801516060bba011c031001e02f4151918521ee0e44168834d0032434440587ed0046012c50180fc804f0b4401a401b8036009a02bc061004d01563a8802680a70c9c01340518eae009a027d231004d000e00193ee809b03ac01340478586009a021c63f004d01060018ef4807f000c776403780063bda01ac0030635009612980268047000c18e401f80063c1a007c42b0002041c018800f00320d6c09a400f806210ac00080a7020d001e001801904163bba000c00300620004003800d0aee05ac007802d06c6009c48d818f0dbe007c008823d29220c9c68b401f800600b41b1800d123641c4056400f8002003c0188019003e0e8401281b6803f000c0008079000e00643ba800d069a0f1c77d80030002003c003818d00da0d3440587cf04ea08fc056400f800e00c4007801f0d2a00e200fc00f000e009c000816b0aee003401880230022007c01a9374803f01e417580ff003d008e001800706ca0d3400c800100f2003c10994d710161f3c013806d006e1c8c394802300fe012c13d85e50f8900de003800f001a00c40b58a032309003e0018007000201e4006803112d200dc0078363004e05940b680390db207040564039801a05ac005c363001500de001800112d2001c03c800d001e000c003803106ca000403c80190eea0d344b483c710161f3c0db802702d60594006806d053e00dc8c2804f047e09d402c4037800601e400c8775069a0f1c40587ed05a243dc18e804b0cfa1f1200fc003001d001e00387a10002007c010c3630135007e0788006801713840ed9184800f001c010801f19c6000415290ff0b16051409e802700aa0a74005803706c601c2005c17b234a0514095800b0e2214f40d5938d08bd007e00188b50006001c0008079007208f400f4039800200c401b803501fe0022010c021004e001c8929205007200b49cd819106c641c40a44039804e0a741528001006200e41b18130807301e401b928f01fe3ffc255921901e500de03c89691ffe03e425a81ac806b009c00e82248043000c00388b5240a44940008031004200d4004801501fd00d600e80928043000c0008079003f25a4007c38b1e09001e0018391000200c41a68019004e0a9c042829f10161fb4003812b02c604f40a2831b00aa09fc168800f0e3a04c2007c1450ed21cec05183af11ba0082003c003069a0e4400c8085101221d440587ed004e0a8c0008031116a01e40038677063a0b4400f869511a621640db83af0dd61c24007401f8cee01e49029125069a0e4400c8085101221d414f802706ca054c01c92310d3206740db83af034a025470d86eb001f1fac895400785460004018918509c2053c01390f7001d000600f842b004e0034003816b0062004400c80350542007466d803700023dd41d080ec806f000c5184035800610ac0b2816d004e003446480dd02d600c415482bb023e28c200fc42b02ca05b4013800d000e232406e808702d61eec04982bf117a177409081b1013e010a003c42b003e012c003811101c9001e001842b0062007c025829f054e0e440438165003205ac1a6808510161fb40158677063a0b44003836300d5001e001834d00320e44042880b0fda19dc18e82d1054e009c1b28139251a48c402787550d66039c13f8699000e2224266921908a100ae043816d004e05ac00684e104be461200fc2a702d605b43dd80270a160afc45e80b7114a05043c983af1136139200dc01907420e7c06b85a9160a24f46674015804e0a2c1c6874f0139002677d80038062005400d822d011600c400a8003054e01da001c01500a200ac001822d053e52d46718009003e00c400a801b000636fc17a82ae801300c400a8009170a04d401382ab00ae0062015c0150081007e05884af00f9005601880350012006c001822d0056005414a80990012005414a80030286338c02682fb003e08b415482310036000c00c8027064e0e4c1cf84c105161a540ae80af1b6d00ae01b8047004e01bc0b48163005600fc36e86d5057e0674170837f0bde066a01fc009007d00ae0b1816900de00aa027c3af24622424066402b812e0d94013829f009e0afc0ce8065067a00aa027c01b000628e48f4923101d6179a023c04f006e009c00c82a70722))) (q (ReplayFast.packedGroup 3 0x46ac8d688570112005c1764003801e000c00480310002001c00c8011088608f461680f906b600fa008c00f00060024018829f072200640038079000200cc912911d19fe05d4089812b23b2202c3f680110d2a0ca449b819b005100461c8801901f206941ad80268007000c007c06d00620004003801901f20d6c01e400b86b603e2004c009000e025a004c02d000e01e400082d30082193c01b4001800201240038097006200e40008007001246b4902805680130004003809706c600c402480050012002c5b487368017012c01840098002001c0108096800f003c004803b000e041c21080c501b1001e00780090076) (q (ReplayFast.packedGroup 2 0xc00682a3054a0a740048443000a00c404b8019037a3f3c1cf80c31fde389c0058f86800b000c15180010012001c11e8005036e003c018400580060a8c00c823d001a000422180091b7e001c00294e1123a01cc2d4400f80320e847e7400b801a37a46df4009800e00c40058018800b16d40248005027e) (ReplayFast.packedGroup 0 0x70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34641 : (runProg 6 (evenMask 217) (s34641,get4 s34641 0) p34641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h76 h84 h86 h88 h90 h96 h98 h104 h106 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34641 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R (R (R Z7695 u34 34) u98 98) u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4586,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R Z5553 u90 90),Z1812,Z1812⟩,⟨Z2690,(R (R Z6907 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨Z174,Z3861,Z174,Z174⟩,⟨Z1038,(R Z4817 u90 90),Z1038,Z1038⟩,⟨(R u40 Z1980 40),(R Z5752 u96 96),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2983,Z7101,Z2983,Z2983⟩⟩,⟨⟨(R u88 Z385 88),Z4154,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1296,Z5135,Z1296,Z1296⟩,⟨(R Z2237 u108 108),Z6168,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z7244,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4404 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R (R Z5266 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z6751,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z7422,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4640,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1854,(R Z5587 u96 96),Z1854,Z1854⟩,⟨(R Z2750 u118 118),Z6968,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4854 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5780,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3024 63),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4202 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1314,Z5156,Z1314,Z1314⟩,⟨(R Z2319 u47 47),(R (R Z6410 u34 34) u98 98),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3209,Z7287,Z3209,Z3209⟩⟩,⟨⟨Z676,Z4450,Z676,Z676⟩,⟨Z1513,(R Z5287 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2538 113),(R Z6777 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7569,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u65 Z63 65)⟩,⟨Z922,Z4726,Z922,Z922⟩,⟨Z1905,(R Z5654 u96 96),Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R (R (R Z6999 u34 34) u98 98) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,(R Z4006 u96 96),Z284,Z284⟩,⟨(R u88 Z1162 88),Z4878,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2107 u42 42),Z5809,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,(R (R Z7178 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z496 76),(R Z4250 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1382,Z5191,Z1382,Z1382⟩,⟨(R u48 Z2351 48),(R (R Z6545 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7328,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z708,Z4506,Z708,Z708⟩,⟨Z1618,Z5464,Z1618,Z1618⟩,⟨(R u49 Z2606 49),Z6826,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3489,(R (R Z7596 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,(R (R Z4773 u84 84) u96 96),Z972,Z972⟩,⟨Z1932,(R Z5716 u96 96),Z1932,Z1932⟩,⟨(R u49 Z2932 49),Z7055,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R Z5065 u84 84),Z1260,Z1260⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6018,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3119,Z7218,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z593 76),Z4362,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1412,(R Z5237 u84 84),Z1412,Z1412⟩,⟨Z2394,Z6714,Z2394,Z2394⟩,⟨(R u127 Z3263 127),Z7352,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4546 u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1773,(R Z5531 u90 90),Z1773,Z1773⟩,⟨Z2656,Z6873,Z2656,Z2656⟩,⟨Z3542,(R (R (R Z7647 u34 34) u98 98) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7701,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4598,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5558 u90 90),Z1817,Z1817⟩,⟨(R Z2697 u84 84),Z6919,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u76 Z185 76),Z3868,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1049,(R Z4823 u90 90),Z1049,Z1049⟩,⟨Z1990,Z5758,Z1990,Z1990⟩,⟨(R Z2990 u42 42),Z7106,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z401 u104 104),Z4168,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1300,(R Z5139 u96 96),Z1300,Z1300⟩,⟨(R u48 Z2247 48),(R (R Z6196 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3166 127),(R (R Z7248 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4418 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,(R Z5271 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6759 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R (R Z7434 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R (R Z7742 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4648,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5606 u96 96),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2777 u22 22),(R Z6980 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z247,Z3923,Z247,Z247⟩,⟨(R (R u86 Z1127 86) u118 118),Z4859,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5787,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3045 127),(R (R Z7136 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,(R Z4216 u84 84),Z455,Z455⟩,⟨Z1356,Z5162,Z1356,Z1356⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,⟨Z3216,(R Z7292 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z688,Z4466,Z688,Z688⟩,⟨(R u86 Z1535 86),(R Z5300 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2543 49),Z6790,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,(R (R Z7578 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R (R Z7767 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z926,(R Z4751 u84 84),Z926,Z926⟩,⟨Z1912,Z5663,Z1912,Z1912⟩,⟨Z2859,(R Z7036 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z289 86),Z4014,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4889,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2113 106),Z5816,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3092,(R Z7186 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1392,(R (R Z5222 u84 84) u90 90),Z1392,Z1392⟩,⟨(R u48 Z2362 48),(R (R Z6554 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3251 127),Z7332,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4514 u96 96),Z714,Z714⟩,⟨Z1629,(R Z5509 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2622 113),(R Z6834 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R Z7626 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R Z4778 u84 84),Z979,Z979⟩,⟨(R u40 Z1939 40),(R Z5722 u96 96),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2947 113),Z7065,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5090,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,(R (R Z6064 u34 34) u98 98),Z2191,Z2191⟩,⟨(R Z3123 u108 108),(R Z7225 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4371 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1452,(R Z5245 u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6721 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7358 u34 34) u98 98),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4554,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R (R Z5536 u90 90) u96 96),Z1786,Z1786⟩,⟨Z2667,(R Z6881 u118 118),Z2667,Z2667⟩,⟨Z3561,(R (R Z7651 u34 34) u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7724 u108 108),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4604,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1825 40),(R Z5565 u90 90),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2706 49),(R Z6927 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),Z4829,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2022,Z5763,Z2022,Z2022⟩,⟨(R u106 Z2997 106),Z7117,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4180,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1304,(R Z5146 u96 96),Z1304,Z1304⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨Z3194,(R (R Z7253 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),(R Z4426 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R Z5276 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6763,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R (R Z7445 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R (R (R Z7746 u34 34) u98 98) u118 118),Z35⟩,⟨Z879,Z4686,Z879,Z879⟩,⟨Z1886,Z5616,Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R Z6990 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3980,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1145,Z4866,Z1145,Z1145⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5793,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3056 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4224 u84 84),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1364,Z5169,Z1364,Z1364⟩,⟨Z2339,Z6492,Z2339,Z2339⟩,⟨(R Z3225 u118 118),(R (R Z7297 u34 34) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z694,Z4474,Z694,Z694⟩,⟨Z1553,(R Z5305 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6812,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z7586 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R Z7847 u108 108),(R u1 Z90 1)⟩,⟨Z941,Z4758,Z941,Z941⟩,⟨Z1919,Z5678,Z1919,Z1919⟩,⟨(R u88 Z2892 88),Z7041,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z293 86),Z4026,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1235,Z4901,Z1235,Z1235⟩,⟨Z2135,Z5860,Z2135,Z2135⟩,⟨Z3099,Z7191,Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4330,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1396,(R (R Z5226 u84 84) u90 90),Z1396,Z1396⟩,⟨(R u106 Z2380 106),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),(R Z7341 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z718,(R Z4522 u96 96),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6838,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7638 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z153,Z3842,Z153,Z153⟩,⟨Z986,(R Z4783 u84 84),Z986,Z986⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5729 u96 96),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,⟨Z1287,(R Z5106 u90 90),Z1287,Z1287⟩,⟨Z2198,Z6108,Z2198,Z2198⟩,⟨(R u63 Z3127 63),(R Z7233 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4382 u90 90),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1469,(R Z5252 u84 84),Z1469,Z1469⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6731,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 Z3271 63),(R Z7389 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4566,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,(R Z5542 u90 90),Z1796,Z1796⟩,⟨Z2672,Z6885,Z2672,Z2672⟩,⟨Z3572,Z7686,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7730 u118 118),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4618,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1835 40),(R Z5579 u90 90),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2739 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1069,(R Z4849 u96 96),Z1069,Z1069⟩,⟨(R Z2028 u104 104),Z5774,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3008 106),Z7127,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,Z5151,Z1308,Z1308⟩,⟨Z2312,Z6292,Z2312,Z2312⟩,⟨Z3199,(R Z7283 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4434,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1506,(R Z5282 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2533 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R (R (R Z7451 u34 34) u98 98) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R (R Z7758 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z888,Z4700,Z888,Z888⟩,⟨Z1897,Z5624,Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R (R Z6995 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3994 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u88 Z1156 88),Z4871,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z5804,Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z7173,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4242 u84 84),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1371,Z5180,Z1371,Z1371⟩,⟨Z2345,(R (R Z6534 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z7320,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,Z4482,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5418 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6816 u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3460,(R (R Z7591 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z965 u84 84),Z4765,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1924,(R Z5709 u96 96),Z1924,Z1924⟩,⟨(R u49 Z2920 49),Z7050,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4038,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,(R Z5061 u84 84),Z1254,Z1254⟩,⟨(R u106 Z2181 106),Z5964,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3110,Z7201,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4346,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R (R Z5232 u84 84) u90 90),Z1403,Z1403⟩,⟨Z2384,Z6600,Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R Z7348 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,(R Z4534 u96 96),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5523 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z6845 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3525,Z7642,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3849,Z164,Z164⟩,⟨(R Z995 u24 24),(R Z4813 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z5741 u96 96),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2972,Z7095,Z2972,Z2972⟩⟩,⟨⟨(R u40 Z368 40),(R Z4146 u96 96),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1292,(R Z5114 u90 90),Z1292,Z1292⟩,⟨(R Z2215 u47 47),(R (R Z6130 u34 34) u98 98),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3151 127),Z7237,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4390 u90 90),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1479,(R (R Z5258 u84 84) u96 96),Z1479,Z1479⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6745,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3291 127),(R Z7395 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4578,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1800,(R Z5548 u90 90),Z1800,Z1800⟩,⟨Z2681,Z6901,Z2681,Z2681⟩,⟨Z3579,(R (R Z7691 u34 34) u98 98),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R (R Z7696 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4588,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1813,(R Z5554 u90 90),Z1813,Z1813⟩,⟨Z2694,(R Z6912 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u76 Z176 76),Z3863,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1044 u22 22),(R Z4818 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z1981 40),Z5753,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z2986 u42 42),(R Z7102 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z390,Z4156,Z390,Z390⟩,⟨Z1297,Z5136,Z1297,Z1297⟩,⟨(R Z2238 u108 108),Z6184,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z7245,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4412 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R (R Z5267 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z6752,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R Z7424 u34 34) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3682,(R (R Z7738 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4642,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5598 u96 96),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2767,(R Z6969 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3895,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4856 u96 96),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5781,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z7133 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5157,Z1341,Z1341⟩,⟨(R Z2321 u47 47),(R (R Z6412 u34 34) u98 98),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3210,Z7289,Z3210,Z3210⟩⟩,⟨⟨Z679,Z4452,Z679,Z679⟩,⟨Z1516,(R Z5289 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6778,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7572,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7763 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z923,Z4728,Z923,Z923⟩,⟨Z1906,(R Z5655 u96 96),Z1906,Z1906⟩,⟨(R u127 Z2850 127),(R (R Z7000 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4008 u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u88 Z1165 88),Z4880,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2108 u42 42),Z5810,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R Z7183 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4252 u84 84),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1388,Z5192,Z1388,Z1388⟩,⟨(R u48 Z2352 48),(R (R Z6546 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3248 127),Z7329,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,Z4508,Z709,Z709⟩,⟨Z1619,Z5467,Z1619,Z1619⟩,⟨(R u49 Z2608 49),(R Z6827 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,Z7604,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z973,(R Z4774 u84 84),Z973,Z973⟩,⟨Z1933,(R Z5717 u96 96),Z1933,Z1933⟩,⟨(R u113 Z2940 113),Z7056,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4048,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z5070 u84 84),Z1273,Z1273⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6036,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3120 u108 108),Z7221,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),Z4364,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),(R Z5238 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2398 u112 112),Z6715,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3264,(R (R Z7353 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R Z4548 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1774,(R (R Z5532 u90 90) u96 96),Z1774,Z1774⟩,⟨Z2664,(R Z6875 u108 108),Z2664,Z2664⟩,⟨Z3553,(R (R Z7648 u34 34) u98 98),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7706,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4600,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,(R Z5560 u90 90),Z1818,Z1818⟩,⟨(R Z2698 u84 84),Z6920,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3873,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1051 86),(R Z4824 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2003 u47 47),Z5759,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2991 u42 42),Z7107,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z406,Z4170,Z406,Z406⟩,⟨Z1301,(R Z5140 u96 96),Z1301,Z1301⟩,⟨(R u48 Z2248 48),Z6200,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3175,(R (R Z7249 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4420 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R Z5272 u84 84),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6760,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7436,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4674,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5608,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2778 u22 22),(R (R Z6982 u34 34) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z249,Z3927,Z249,Z249⟩,⟨Z1129,Z4860,Z1129,Z1129⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5788,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3049 127),(R Z7147 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R Z4218 u84 84),Z459,Z459⟩,⟨Z1357,Z5163,Z1357,Z1357⟩,⟨Z2329,(R (R Z6454 u34 34) u98 98),Z2329,Z2329⟩,⟨Z3219,Z7294,Z3219,Z3219⟩⟩,⟨⟨Z690,Z4468,Z690,Z690⟩,⟨Z1536,(R Z5301 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6792,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R Z7583 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3764,(R (R (R Z7768 u34 34) u98 98) u118 118),(R Z87 u98 98)⟩,⟨Z934,(R Z4754 u90 90),Z934,Z934⟩,⟨Z1913,Z5669,Z1913,Z1913⟩,⟨Z2860,Z7037,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z290 86),Z4016,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u88 Z1218 88),Z4895,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),Z5830,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3093,Z7187,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),Z4322,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,(R (R Z5223 u84 84) u90 90),Z1393,Z1393⟩,⟨(R u48 Z2363 48),(R (R Z6556 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3252 127),(R (R Z7333 u34 34) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,(R Z4516 u96 96),Z715,Z715⟩,⟨(R Z1630 u24 24),(R (R Z5510 u90 90) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),Z6835,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R Z7630 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨Z980,(R Z4779 u84 84),Z980,Z980⟩,⟨(R u40 Z1940 40),(R Z5723 u96 96),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2952 113),(R Z7066 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4134 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),(R Z5103 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2192,(R Z6096 u118 118),Z2192,Z2192⟩,⟨Z3124,Z7226,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z605 76),(R Z4374 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1464,(R Z5246 u84 84),Z1464,Z1464⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6726 u108 108),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3268 63),(R (R Z7359 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4556,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R (R Z5539 u90 90) u96 96),Z1787,Z1787⟩,⟨Z2668,Z6882,Z2668,Z2668⟩,⟨Z3563,(R Z7679 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7726 u108 108),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4612,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1826,(R Z5574 u90 90),Z1826,Z1826⟩,⟨(R u49 Z2707 49),Z6928,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),Z4836,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2024 u104 104),Z5765,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3002,(R (R Z7118 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z423 1),Z4182,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1305,(R Z5147 u96 96),Z1305,Z1305⟩,⟨Z2300,(R (R Z6254 u34 34) u98 98),Z2300,Z2300⟩,⟨Z3195,(R (R Z7254 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),(R Z4428 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1501,(R Z5277 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z6764,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R (R Z7447 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3730,(R (R Z7747 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z885 u22 22),Z4688,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1891,Z5617,Z1891,Z1891⟩,⟨(R u63 Z2826 63),Z6991,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3982 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1150 u24 24),Z4867,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5794,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3057 127),(R Z7166 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4232 u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1366,Z5170,Z1366,Z1366⟩,⟨Z2342,(R (R Z6494 u34 34) u98 98),Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R Z7302 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z695,Z4476,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6813 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7587,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7848 u108 108) u118 118),(R u1 Z91 1)⟩,⟨Z960,Z4759,Z960,Z960⟩,⟨Z1920,Z5679,Z1920,Z1920⟩,⟨(R u88 Z2903 88),Z7042,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z295,Z4028,Z295,Z295⟩,⟨Z1236,Z4902,Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z5867,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3101,(R (R Z7192 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4334,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1398,(R (R Z5227 u84 84) u90 90),Z1398,Z1398⟩,⟨(R u106 Z2381 106),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3256 127),Z7342,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z719,(R Z4524 u96 96),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6839 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3843,Z160,Z160⟩,⟨Z990,(R Z4802 u96 96),Z990,Z990⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5730 u96 96),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2958 113),(R Z7077 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,⟨Z1289,(R Z5109 u90 90),Z1289,Z1289⟩,⟨Z2199,Z6120,Z2199,Z2199⟩,⟨(R u63 Z3128 63),Z7234,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4384 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1470,(R Z5255 u84 84),Z1470,Z1470⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6732,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7390 u108 108) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4568,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,(R Z5543 u90 90),Z1797,Z1797⟩,⟨Z2673,(R (R Z6891 u34 34) u98 98),Z2673,Z2673⟩,⟨Z3574,(R Z7687 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7731,(R u65 Z23 65)⟩,⟨Z811,Z4620,Z811,Z811⟩,⟨(R u40 Z1836 40),(R Z5584 u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2743 113),(R Z6941 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,(R Z4850 u96 96),Z1075,Z1075⟩,⟨Z2029,Z5776,Z2029,Z2029⟩,⟨(R Z3013 u90 90),(R (R Z7128 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4194 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z5152,Z1309,Z1309⟩,⟨(R Z2316 u47 47),(R (R Z6310 u34 34) u98 98),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3200,(R Z7284 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4436,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1507,(R Z5283 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z6774 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R (R Z7452 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R (R (R Z7759 u34 34) u98 98) u108 108),(R u1 Z41 1)⟩,⟨(R Z889 u22 22),Z4704,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1899,Z5645,Z1899,Z1899⟩,⟨(R u127 Z2841 127),(R (R (R Z6996 u34 34) u98 98) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3996 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u88 Z1158 88),Z4873,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2095,Z5805,Z2095,Z2095⟩,⟨Z3068,Z7175,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z486 76),(R Z4244 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1375,Z5185,Z1375,Z1375⟩,⟨Z2347,(R (R Z6536 u34 34) u98 98),Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z7321,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z703,Z4492,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6817,Z2594,Z2594⟩,⟨Z3462,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z966 u84 84),Z4767,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1926 40),(R Z5711 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2921 49),(R Z7051 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4040,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1256,(R (R Z5062 u84 84) u96 96),Z1256,Z1256⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5968,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3112,Z7215,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),Z4350,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1405,(R (R Z5234 u84 84) u90 90),Z1405,Z1405⟩,⟨(R u106 Z2391 106),(R Z6624 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3260 127),Z7349,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,(R Z4536 u96 96),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5526 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2647,Z2647⟩,⟨Z3536,(R (R Z7643 u34 34) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3854,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z996 u24 24),(R Z4814 u90 90),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R Z5744 u96 96),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨Z2976,Z7096,Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),(R Z4148 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1293,(R Z5127 u96 96),Z1293,Z1293⟩,⟨Z2229,(R (R Z6132 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R (R Z7238 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R Z4392 u90 90),Z618,Z618⟩,⟨Z1480,(R (R Z5259 u84 84) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z6747,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7396,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4580,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z5549 u90 90),Z1808,Z1808⟩,⟨Z2684,Z6904,Z2684,Z2684⟩,⟨Z3589,(R (R (R Z7692 u34 34) u98 98) u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7697,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4590,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z5556 u90 90),Z1814,Z1814⟩,⟨(R Z2695 u84 84),Z6914,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u76 Z178 76),Z3864,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1046 u22 22),(R Z4820 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z1983 40),Z5755,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2987,Z7104,Z2987,Z2987⟩⟩,⟨⟨(R u88 Z391 88),Z4158,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1298,Z5137,Z1298,Z1298⟩,⟨(R Z2240 u108 108),Z6192,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7246 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4414 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R Z5268 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6753,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7426,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R (R (R Z7739 u34 34) u98 98) u118 118),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4644,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5599 u96 96),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2775 u22 22),(R (R Z6972 u34 34) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3903,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4857 u96 96),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5782,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3031 63),(R (R Z7134 u34 34) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4210 u84 84) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5159,Z1343,Z1343⟩,⟨Z2326,Z6428,Z2326,Z2326⟩,⟨Z3213,(R Z7290 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z680,Z4458,Z680,Z680⟩,⟨Z1519,(R Z5290 u84 84),Z1519,Z1519⟩,⟨Z2541,Z6781,Z2541,Z2541⟩,⟨Z3397,Z7575,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R (R (R Z7764 u34 34) u98 98) u118 118),(R u65 Z66 65)⟩,⟨Z924,Z4731,Z924,Z924⟩,⟨Z1907,(R Z5661 u96 96),Z1907,Z1907⟩,⟨(R u127 Z2852 127),(R Z7011 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4010,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1181,Z4881,Z1181,Z1181⟩,⟨(R u106 Z2110 106),Z5814,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,Z7184,Z3087,Z3087⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4314 u90 90),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1389,(R Z5210 u84 84),Z1389,Z1389⟩,⟨Z2356,(R (R Z6548 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R Z7330 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4510,Z712,Z712⟩,⟨(R Z1627 u24 24),Z5472,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z6828,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,Z7622,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z974,(R Z4775 u84 84),Z974,Z974⟩,⟨Z1934,(R Z5719 u96 96),Z1934,Z1934⟩,⟨(R u113 Z2943 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4122 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,(R Z5071 u84 84),Z1274,Z1274⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6052,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R Z3121 u108 108),(R Z7222 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),Z4366,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5241 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6718,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7354 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4550 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,(R (R Z5533 u90 90) u96 96),Z1782,Z1782⟩,⟨Z2665,(R Z6877 u108 108),Z2665,Z2665⟩,⟨Z3557,(R (R Z7649 u34 34) u98 98),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7707 u108 108),(R u1 Z14 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4602,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1823 40),(R Z5563 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2699 u84 84),Z6921,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨(R u86 Z1052 86),(R Z4825 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,Z5760,Z2015,Z2015⟩,⟨Z2992,(R (R Z7108 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z5143 u96 96),Z1302,Z1302⟩,⟨(R u48 Z2259 48),Z6212,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3177,(R (R Z7251 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,(R Z5274 u84 84),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6761,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7440,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R (R Z7744 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z864,Z4676,Z864,Z864⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨(R Z2779 u22 22),Z6983,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z262,Z3939,Z262,Z262⟩,⟨Z1141,Z4863,Z1141,Z1141⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5790,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3050 127),(R Z7163 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z476,(R Z4220 u84 84),Z476,Z476⟩,⟨Z1362,Z5164,Z1362,Z1362⟩,⟨Z2330,(R (R Z6456 u34 34) u98 98),Z2330,Z2330⟩,⟨Z3222,Z7295,Z3222,Z3222⟩⟩,⟨⟨Z692,(R Z4470 u96 96),Z692,Z692⟩,⟨(R u86 Z1546 86),(R Z5302 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2546 49),Z6806,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z7584,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R (R Z7844 u108 108) u118 118),Z88⟩,⟨Z935,Z4756,Z935,Z935⟩,⟨Z1917,Z5671,Z1917,Z1917⟩,⟨(R u40 Z2862 40),Z7038,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z291,Z4018,Z291,Z291⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4896,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2116 106),Z5835,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3094,Z7189,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),(R Z4326 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1394,Z1394⟩,⟨(R u48 Z2364 48),(R (R Z6558 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3253 127),Z7339,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,(R Z4518 u96 96),Z716,Z716⟩,⟨(R Z1631 u24 24),(R Z5511 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),Z6836,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R Z7632 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z984,(R Z4781 u84 84),Z984,Z984⟩,⟨Z1944,(R Z5724 u96 96),Z1944,Z1944⟩,⟨(R u113 Z2953 113),Z7067,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4135 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),(R (R Z5104 u90 90) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2193,Z6100,Z2193,Z2193⟩,⟨(R u63 Z3125 63),Z7227,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4376 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1465,(R (R Z5247 u84 84) u96 96),Z1465,Z1465⟩,⟨(R u48 Z2466 48),Z6728,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 Z3269 63),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4558,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R (R Z5540 u90 90) u96 96),Z1788,Z1788⟩,⟨Z2670,(R Z6883 u118 118),Z2670,Z2670⟩,⟨Z3566,Z7684,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7727,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4614,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1827,(R Z5575 u90 90),Z1827,Z1827⟩,⟨(R u49 Z2719 49),Z6929,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1059 86),(R Z4838 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2025 u104 104),Z5766,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3003 106),(R Z7123 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4184,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1306,Z5148,Z1306,Z1306⟩,⟨Z2303,(R (R Z6256 u34 34) u98 98),Z2303,Z2303⟩,⟨Z3196,(R (R (R Z7255 u34 34) u98 98) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4430,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5279 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6767,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R (R Z7448 u34 34) u98 98) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u1 Z37 1)⟩,⟨(R Z886 u22 22),Z4690,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1894,Z5620,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R (R Z6992 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3990,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1153 u24 24),Z4868,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5795,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3061 127),(R Z7170 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4234 u84 84),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1369,Z5171,Z1369,Z1369⟩,⟨Z2343,(R (R Z6496 u34 34) u98 98),Z2343,Z2343⟩,⟨(R Z3228 u118 118),Z7304,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z696,Z4478,Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z6814,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3456,(R (R Z7588 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7852 u118 118),(R u1 Z92 1)⟩,⟨Z961,Z4760,Z961,Z961⟩,⟨Z1922,Z5707,Z1922,Z1922⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7043 u34 34) u98 98),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,⟨Z1238,Z4903,Z1238,Z1238⟩,⟨(R u106 Z2169 106),Z5872,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3106,(R Z7197 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4338,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1399,(R (R Z5229 u84 84) u90 90),Z1399,Z1399⟩,⟨Z2382,(R (R Z6566 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u127 Z3257 127),(R (R Z7343 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,(R Z4530 u96 96),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5521 u90 90) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6840 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,Z7640,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3847,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z991 u24 24),Z4804,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5731 u96 96),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2961,Z7079,Z2961,Z2961⟩⟩,⟨⟨(R u40 Z357 40),Z4142,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1290,(R Z5112 u90 90),Z1290,Z1290⟩,⟨(R Z2210 u47 47),Z6124,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3137 63),Z7235,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4386 u90 90),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1471,(R Z5256 u84 84),Z1471,Z1471⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6735,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨(R u63 Z3273 63),Z7392,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4570,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,(R Z5545 u90 90),Z1798,Z1798⟩,⟨Z2678,(R Z6896 u108 108),Z2678,Z2678⟩,⟨Z3575,(R (R Z7688 u34 34) u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R (R Z7733 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1837 40),(R Z5585 u90 90),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2744 113),Z6960,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4851 u96 96),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5777,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3018,(R (R Z7129 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4198 u84 84) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,Z5154,Z1310,Z1310⟩,⟨(R Z2317 u47 47),(R (R Z6312 u34 34) u98 98),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3201,(R (R Z7285 u108 108) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨Z1510,(R Z5284 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6775,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R (R (R Z7760 u34 34) u98 98) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4706,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1900,Z5650,Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R (R Z6997 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z282,Z3998,Z282,Z282⟩,⟨(R u88 Z1159 88),Z4874,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2096,Z5806,Z2096,Z2096⟩,⟨Z3071,Z7176,Z3071,Z3071⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4246 u84 84),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨Z2348,(R (R Z6538 u34 34) u98 98),Z2348,Z2348⟩,⟨(R u63 Z3240 63),(R (R Z7322 u34 34) u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z706,Z4494,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5431,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6818,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7594 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z967 u84 84),(R (R Z4770 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1927 40),(R Z5714 u96 96),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2927 49),Z7052,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4042,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1257,(R Z5063 u84 84),Z1257,Z1257⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5990 u34 34) u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3115,Z7216,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),Z4358,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1407,(R Z5235 u84 84),Z1407,Z1407⟩,⟨(R u106 Z2392 106),Z6672,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3261 127),Z7350,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4542 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5529 u90 90),Z1765,Z1765⟩,⟨Z2652,(R (R Z6847 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3538,(R (R Z7644 u34 34) u98 98),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3858,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1023,(R (R Z4815 u90 90) u96 96),Z1023,Z1023⟩,⟨Z1977,(R Z5750 u96 96),Z1977,Z1977⟩,⟨Z2978,(R (R Z7097 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z380,Z4150,Z380,Z380⟩,⟨Z1294,Z5128,Z1294,Z1294⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z7240,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4400 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,(R (R Z5260 u84 84) u96 96),Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6748,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R Z7397 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4582,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z5550 u90 90),Z1809,Z1809⟩,⟨Z2685,Z6905,Z2685,Z2685⟩,⟨Z3591,(R (R Z7693 u34 34) u98 98),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,Z7699,(R u1 Z7 1)⟩,⟨Z758,Z4592,Z758,Z758⟩,⟨Z1815,(R Z5557 u90 90),Z1815,Z1815⟩,⟨(R Z2696 u84 84),Z6916,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u76 Z182 76),Z3866,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1048 u22 22),(R Z4821 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1989,Z5756,Z1989,Z1989⟩,⟨(R Z2989 u42 42),(R Z7105 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4166,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1299,(R Z5138 u96 96),Z1299,Z1299⟩,⟨Z2241,(R (R Z6194 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7247,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4416 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1494,(R Z5269 u84 84),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R (R Z6754 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7431,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R (R Z7740 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4646,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5605 u96 96),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2776 u22 22),Z6979,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z244,(R Z3907 u84 84),Z244,Z244⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4858 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2040 40),Z5786,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4214 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨Z2327,(R Z6432 u108 108),Z2327,Z2327⟩,⟨Z3215,Z7291,Z3215,Z3215⟩⟩,⟨⟨Z682,Z4462,Z682,Z682⟩,⟨(R u86 Z1534 86),(R Z5291 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2542 49),(R (R Z6783 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z7577,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R (R (R Z7766 u34 34) u98 98) u118 118),(R u65 Z67 65)⟩,⟨Z925,Z4732,Z925,Z925⟩,⟨Z1911,(R Z5662 u96 96),Z1911,Z1911⟩,⟨Z2855,(R (R Z7029 u108 108) u118 118),Z2855,Z2855⟩⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4882,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2112 106),Z5815,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3091,Z7185,Z3091,Z3091⟩⟩,⟨⟨(R u106 Z503 106),(R Z4316 u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,(R Z5212 u84 84),Z1390,Z1390⟩,⟨Z2358,(R (R (R Z6552 u34 34) u98 98) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7331,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,Z4512,Z713,Z713⟩,⟨(R Z1628 u24 24),Z5473,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z6829 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,(R Z7623 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z978,(R Z4776 u84 84),Z978,Z978⟩,⟨(R u40 Z1938 40),(R Z5720 u96 96),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2946 113),(R Z7063 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4124 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5072 u84 84),Z1280,Z1280⟩,⟨Z2189,(R (R Z6062 u34 34) u98 98),Z2189,Z2189⟩,⟨(R Z3122 u108 108),Z7224,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4370 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1447,(R Z5244 u84 84),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6719,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7357 u34 34) u98 98) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4552 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1784,(R (R Z5534 u90 90) u96 96),Z1784,Z1784⟩,⟨Z2666,Z6878,Z2666,Z2666⟩,⟨Z3559,(R (R (R Z7650 u34 34) u98 98) u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z7708,(R u1 Z16 1)⟩,⟨(R u15 Z766 15),Z4603,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1824 40),(R Z5564 u90 90),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2700,(R (R Z6922 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),(R Z4827 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2016,Z5762,Z2016,Z2016⟩,⟨(R u106 Z2994 106),Z7115,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1303,(R Z5145 u96 96),Z1303,Z1303⟩,⟨(R (R Z2266 u12 12) u42 42),Z6232,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3184,(R (R (R Z7252 u34 34) u98 98) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),Z4424,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R Z5275 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z6762 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R (R Z7444 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7745 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z878,Z4684,Z878,Z878⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨Z2806,Z6988,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u22 22),Z3978,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1142,Z4865,Z1142,Z1142⟩,⟨(R u40 Z2046 40),Z5791,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3051 127),(R Z7164 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4222 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1363,Z5166,Z1363,Z1363⟩,⟨Z2338,Z6472,Z2338,Z2338⟩,⟨(R Z3224 u118 118),Z7296,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z693,(R Z4472 u96 96),Z693,Z693⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5304 u84 84),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R (R Z6808 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z7585,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R (R Z7846 u108 108) u118 118),(R u1 Z89 1)⟩,⟨Z940,(R Z4757 u96 96),Z940,Z940⟩,⟨Z1918,Z5675,Z1918,Z1918⟩,⟨(R u40 Z2871 40),Z7040,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z292 86),Z4020,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4897,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2119 106),Z5836,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3096,Z7190,Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4328 u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1395,(R (R Z5225 u84 84) u90 90),Z1395,Z1395⟩,⟨(R u106 Z2379 106),(R (R Z6560 u34 34) u98 98),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3254 127),Z7340,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,(R Z4520 u96 96),Z717,Z717⟩,⟨Z1659,(R Z5515 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6837 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R (R Z7633 u34 34) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z147,Z3830,Z147,Z147⟩,⟨Z985,(R Z4782 u84 84),Z985,Z985⟩,⟨Z1959,(R Z5726 u96 96),Z1959,Z1959⟩,⟨(R u113 Z2955 113),Z7069,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4136 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),(R Z5105 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2197,Z6104,Z2197,Z2197⟩,⟨(R u63 Z3126 63),(R (R Z7228 u34 34) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4378 u90 90) u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1467,(R Z5248 u84 84),Z1467,Z1467⟩,⟨(R u48 Z2467 48),Z6730,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7361 u34 34) u98 98),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4560,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R (R Z5541 u90 90) u96 96),Z1789,Z1789⟩,⟨Z2671,Z6884,Z2671,Z2671⟩,⟨Z3569,(R Z7685 u118 118),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7729,(R u65 Z21 65)⟩,⟨(R u79 Z786 79),Z4616,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R Z5578 u90 90),Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z6931,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,Z4848,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z5767,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3005 106),Z7125,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5149,Z1307,Z1307⟩,⟨Z2304,Z6260,Z2304,Z2304⟩,⟨Z3197,(R (R Z7256 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4432,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R Z5280 u84 84),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6768,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7450 u34 34) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R (R Z7757 u34 34) u98 98) u118 118),(R u1 Z38 1)⟩,⟨(R Z887 u22 22),Z4692,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1896,Z5623,Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R (R Z6993 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3992,Z275,Z275⟩,⟨(R Z1154 u24 24),Z4870,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2053 40),Z5802,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3062 127),(R Z7172 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4236 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1370,Z5178,Z1370,Z1370⟩,⟨Z2344,Z6532,Z2344,Z2344⟩,⟨(R Z3229 u118 118),Z7306,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z697,Z4480,Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5312 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6815,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R (R Z7589 u34 34) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z964 u84 84),Z4763,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z5708 u96 96),Z1923,Z1923⟩,⟨Z2912,(R Z7048 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1247,(R (R Z5059 u84 84) u90 90),Z1247,Z1247⟩,⟨(R u106 Z2172 106),(R (R Z5914 u34 34) u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3108,Z7199,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R (R Z5230 u84 84) u90 90),Z1401,Z1401⟩,⟨Z2383,(R (R Z6568 u34 34) u98 98),Z2383,Z2383⟩,⟨(R u127 Z3258 127),Z7345,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,(R Z4532 u96 96),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5522 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7641 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3848,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z992 u24 24),Z4805,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5740 u96 96),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2965,Z7081,Z2965,Z2965⟩⟩,⟨⟨(R u40 Z366 40),Z4144,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1291,(R Z5113 u90 90),Z1291,Z1291⟩,⟨(R Z2214 u47 47),Z6128,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3140 63),(R Z7236 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4388 u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1478,(R Z5257 u84 84),Z1478,Z1478⟩,⟨(R u48 (R u40 Z2472 40) 48),(R (R Z6738 u34 34) u98 98),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7393 u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4572,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,(R Z5546 u90 90),Z1799,Z1799⟩,⟨Z2679,Z6898,Z2679,Z2679⟩,⟨Z3578,(R (R Z7689 u34 34) u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R (R Z7735 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4638,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1838,(R Z5586 u90 90),Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R (R Z6961 u34 34) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4853 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2034 40),Z5778,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3019 63),(R (R Z7131 u34 34) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4199 u84 84) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,Z5155,Z1311,Z1311⟩,⟨(R Z2318 u47 47),Z6408,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3203,(R Z7286 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨Z1512,(R Z5286 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2537 113),Z6776,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R Z7568 u34 34) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R (R (R Z7761 u34 34) u98 98) u108 108) u118 118),(R u65 Z62 65)⟩,⟨Z917,Z4722,Z917,Z917⟩,⟨Z1901,(R Z5653 u96 96),Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R (R Z6998 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4002,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u88 Z1161 88),Z4875,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2105 u42 42),Z5808,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3074,Z7177,Z3074,Z3074⟩⟩,⟨⟨(R u106 Z492 106),(R Z4248 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1381,Z5190,Z1381,Z1381⟩,⟨(R u48 Z2350 48),(R (R Z6540 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3241 63),(R Z7327 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,Z4502,Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5443 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6819 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R (R Z7595 u34 34) u98 98) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z969,(R Z4772 u84 84),Z969,Z969⟩,⟨(R u40 Z1928 40),(R Z5715 u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2930 49),Z7053,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4044,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R Z5064 u84 84),Z1259,Z1259⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5992 u34 34) u98 98),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z7217 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,(R (R Z5236 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u106 Z2393 106),(R Z6688 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3262 127),(R Z7351 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4544 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,(R Z5530 u90 90),Z1770,Z1770⟩,⟨Z2654,Z6855,Z2654,Z2654⟩,⟨Z3540,(R (R Z7646 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3860,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1037,(R Z4816 u90 90),Z1037,Z1037⟩,⟨(R u40 Z1978 40),(R Z5751 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2980,Z7098,Z2980,Z2980⟩⟩,⟨⟨(R u88 Z382 88),Z4152,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1295,Z5129,Z1295,Z1295⟩,⟨(R Z2236 u108 108),Z6148,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7243 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4402 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1483,(R (R Z5265 u84 84) u96 96),Z1483,Z1483⟩,⟨(R u49 Z2511 49),Z6749,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7420,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z753 79),Z4584,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,(R Z5551 u90 90),Z1810,Z1810⟩,⟨Z2687,Z6906,Z2687,Z2687⟩,⟨Z3593,(R (R Z7694 u34 34) u98 98),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34641 ok34641)
