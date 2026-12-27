import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s40499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16175079617) (lf 57349) (lf 57349)) (node (lf 104464276209814) (lf 783713206245113886) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738222026781) (lf 936847138313863182) (lf 35738222026781) (lf 35738222026781)) (node (lf 794705) (lf 8707745985290935238668) (lf 794705) (lf 794705))) (node (node (lf 40133852209159) (lf 3506473) (lf 40133852209159) (lf 40133852209159)) (node (lf 15503515783) (lf 125353990226020) (lf 15503515783) (lf 15503515783)) (node (lf 4362575921) (lf 12013928496) (lf 4362575921) (lf 4362575921)) (node (lf 1925227) (lf 7231817312605183361044) (lf 1925227) (lf 1925227))) (node (node (lf 936828446616682632) (lf 3342685) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015240155279) (lf 9297933719155262193694) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747535) (lf 5239505895649074839560) (lf 7449747535) (lf 7449747535)) (node (lf 62129722499121) (lf 8117450182627737239578) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 125353990381668) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 16577003528) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 8117450172732132589576) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 8781587024572645507120) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 1297089473536049180) (lf 92368641392680) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 68723570810909) (lf 846758097833058324) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 8707529813608332689422) (lf 1876069) (lf 1876069))) (node (node (lf 756688309946753158) (lf 3473719) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11342766217) (lf 6346436649659320827928) (lf 11342766217) (lf 11342766217)) (node (lf 11953868501719538221060) (lf 15972810803) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68726792478821) (lf 114359142055956) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 8412526040109193527340) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756686) (lf 6936615357632695353352) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974481) (lf 7231916400593078714404) (lf 1974481) (lf 1974481))) (node (node (lf 1946378261) (lf 1080958476085461003) (lf 1946378261) (lf 1946378261)) (node (lf 93696104730989123072213014) (lf 1112518859460280328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 761947) (lf 7674485122781442850828) (lf 761947) (lf 761947)) (node (lf 16980598971) (lf 8781641085360360095824) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 963865987433283630) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472861) (lf 806234503587856410) (lf 139101174472861) (lf 139101174472861)) (node (lf 125909316706469) (lf 8117306060842591354894) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 3227973) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350157) (lf 8412426952121298173980) (lf 33538393350157) (lf 33538393350157)) (node (lf 180324806459400) (lf 1071953476324278320) (lf 180324806459400) (lf 180324806459400)) (node (lf 132507057823917) (lf 8781532965983954173972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 9297996781644673400884) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698586323) (lf 84671522357256) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 8707854084876131860516) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 1080989264223535204) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515577) (lf 882803942651101196) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 6493947545257412608012) (lf 51133398294557) (lf 51133398294557)) (lf 16980599005))) (node (node (node (lf 1006706695) (lf 3277083) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 1080966174814896186) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 792723697793630244) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 8117414147233648443406) (lf 1892579) (lf 1892579))) (node (node (lf 6420178585566483398790) (lf 3244369) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884109) (lf 9297969746852769595420) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794187) (lf 1071964475467087940) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 107762474844186) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 2023475) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 103363220307976) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 129755526299716) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282651824268) (lf 1134990678645768216) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12416524441) (lf 806229005224329230) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 103363488743436) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2089087)))) (node (node (node (node (lf 548869) (lf 139654084690112) (lf 548869) (lf 548869)) (node (lf 2080612377) (lf 1008893187614048286) (lf 2080612377) (lf 2080612377)) (node (lf 68723570860085) (lf 1062947927880466446) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305041) (lf 8781587004781436207116) (lf 15101305041) (lf 15101305041))) (node (node (lf 9740205143286557491204) (lf 3178801) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26940786663433) (lf 1135039057157390448) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575613) (lf 13154312260) (lf 12953575613) (lf 12953575613)) (node (lf 7449960547) (lf 8781343814799604269076) (lf 7449960547) (lf 7449960547))) (node (node (lf 936845489248239752) (lf 3318163) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 131404458745999) (lf 8412670147600688250910) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 6493884492663606050824) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107185) (lf 8707800036183045177370) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590957988797898440714) (lf 1026904287253135384) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996881045) (lf 846751504722788360) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761431) (lf 8707800026287440527368) (lf 1761431) (lf 1761431)) (node (lf 206716307161144) (lf 8117450201319434911804) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 837764098355052588) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899516968988) (lf 1112496870032703508) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64328745918533) (lf 6493947546356924235790) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 221195) (lf 3440955) (lf 221195) (lf 221195)) (node (lf 101716168319113) (lf 6641602569237720039448) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358554316997) (lf 882802291974373424) (lf 125358554316997) (lf 125358554316997)) (node (lf 68727060930605) (lf 7231916391796985692180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 864785691287486508) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 8707502788712033533960) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007733) (lf 8781442902787499622436) (lf 1007733) (lf 1007733))) (node (node (lf 33537051025429) (lf 1080962874132037643) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515671) (lf 806222408020246540) (lf 1515671) (lf 1515671)) (node (lf 745555) (lf 5682263784414951669772) (lf 745555) (lf 745555)) (lf 16846250171))) (node (node (node (lf 9463472261) (lf 3178773) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608580) (lf 95667176276014) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905906333) (lf 846775146571595802) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 103363622961166) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582794) (lf 3375433) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59927477723173) (lf 7084306414808068325404) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 990895278289027123) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 8707854076080038838292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 8855446060660679245876) (lf 132503030833321) (lf 132503030833321)) (node (lf 981902380739747986) (lf 8117261021547782684680) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056403) (lf 107763951239216) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230805) (lf 131949449314315) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639541) (lf 936825696293617676) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 8117261023746805940236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067049149))) (node (node (node (lf 2617368583) (lf 3211553) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113757855876) (lf 1026926277821235264) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575599) (lf 936838887815667748) (lf 12953575599) (lf 12953575599)) (node (lf 16040911075) (lf 8117450176030667472910) (lf 16040911075) (lf 16040911075))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1062952877965025420) (lf 1008892084880998428) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832771277) (lf 990906275217506384) (lf 14832771277) (lf 14832771277)) (node (lf 140203907735727) (lf 130852219371546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825410069) (lf 3539325) (lf 3825410069) (lf 3825410069)) (node (lf 1482931) (lf 666607515064238088) (lf 1482931) (lf 1482931)) (node (lf 117112149942421) (lf 129751499767816) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 130855843250256) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563215) (lf 783712106733486108) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558541550665754) (lf 1112479277443743758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523620383) (lf 129751768203276) (lf 8523620383) (lf 8523620383)) (lf 17114816751)))) (node (node (node (node (lf 548871) (lf 3227907) (lf 548871) (lf 548871)) (node (lf 6509813785) (lf 774711504548495400) (lf 6509813785) (lf 6509813785)) (node (lf 35738221977645) (lf 806234503185203220) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778806307) (lf 5682263785514463297550) (lf 6778806307) (lf 6778806307))) (node (node (lf 92919001325703) (lf 3309873) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920724719606218145828) (lf 6198808653873847435288) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559217) (lf 13959618640) (lf 12953559217) (lf 12953559217)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812127763) (lf 3342691) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731410574) (lf 8855211866882985787432) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1958095) (lf 8117197971152999383048) (lf 1958095) (lf 1958095)) (node (lf 16175194321) (lf 96768029491236) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008776339) (lf 783712101566103580) (lf 102815008776339) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 936847137911209992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255833) (lf 8781713103371979554824) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 8781641074365243818044) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 729663413244969092) (lf 3244301) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1351717) (lf 1026915282704957484) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 1112503467102568468) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134568224772871192612) (lf 8117261024846317568014) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1155085) (lf 3309885) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 9297933715856727310360) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276964839556) (lf 1112503468981616688) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13429788193594314407980) (lf 8781442893991406600212) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11216124835161333678124) (lf 1080958476085690412) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8855446076609906966672) (lf 81372987424776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007699) (lf 8781496945983028166692) (lf 1007699) (lf 1007699))) (node (node (lf 1946329101) (lf 1026926277485690944) (lf 1946329101) (lf 1946329101)) (node (lf 1466519) (lf 806234502648332300) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 6936642381429482881036) (lf 16846135515) (lf 16846135515)) (lf 68727732019293))) (node (node (node (lf 10000375941) (lf 3326229) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 98965710766132) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 990876586591281178) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079461) (lf 129751902421006) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593097067773902854) (lf 3539273) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318390243469) (lf 7084324429206577840156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695949) (lf 1062952878165819452) (lf 1695949) (lf 1695949)) (node (lf 9298226494919463764140) (lf 6493992588950267789338) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659603) (lf 3424633) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607889) (lf 8855446063959214129210) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 6493992579054663139336) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 130853695766576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386137229) (lf 774702708455473176) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825541145) (lf 1112510063635562508) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 6493992581253686394892) (lf 123709890928797) (lf 123709890928797)) (lf 16980484317))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 3154436131) (lf 125353990062152) (lf 3154436131) (lf 3154436131)) (node (lf 12819325087) (lf 990890335318802468) (lf 12819325087) (lf 12819325087)) (node (lf 16175128745) (lf 8707800029585975410702) (lf 16175128745) (lf 16175128745))) (node (node (lf 97316511015049) (lf 3408215) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637904994319) (lf 6346436652957855711262) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 1112519963803762768) (lf 15906480325) (lf 15906480325)) (node (lf 8855513644349823500462) (lf 8117360110635189665818) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84122774184073) (lf 3441023) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 806229004821676040) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 8117360100739585015816) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 8707709976285125509168) (lf 16443547829) (lf 16443547829))) (node (node (lf 516127) (lf 85771571232796) (lf 516127) (lf 516127)) (node (lf 855787295844221082) (lf 1112485874513608718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357932333449294) (lf 8117360102938608271372) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 17114833137)))) (node (node (node (node (lf 548883) (lf 3358983) (lf 548883) (lf 548883)) (node (lf 6510092317) (lf 864783497096069160) (lf 6510092317) (lf 6510092317)) (node (lf 68723839311917) (lf 9933086740) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789603) (lf 6936642382528994508814) (lf 15369789603) (lf 15369789603))) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 8264843990133075312664) (lf 92919941079177) (lf 92919941079177)) (node (lf 680003) (lf 14764925020) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 8781388850795878055956) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 8265006128515753967656) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192777) (lf 5682236760618164142088) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177905) (lf 120957285662756) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043618172539944263818) (lf 1080956277062172683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9002857884217955877012) (lf 990890333439754248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14363033752) (lf 78074720927756) (lf 14363033752) (lf 14363033752)) (node (lf 8255266875) (lf 8707854102468317904964) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 810743600102408238) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 1062947928283119636) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789637) (lf 6493992582353198022670) (lf 15369789637) (lf 15369789637))) (node (node (lf 9887652997285959254020) (lf 3522881) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 15436791942) (lf 1062946277069520944) (lf 15436791942) (lf 15436791942)) (node (lf 139104127639781) (lf 8781496937186935144468) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516339658901) (lf 3441009) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526737) (lf 1080958476622889004) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 8781532974780047196196) (lf 2023669) (lf 2023669))) (node (node (lf 6241361933) (lf 1026938372113596502) (lf 6241361933) (lf 6241361933)) (node (lf 1368215) (lf 806241099718197260) (lf 1368215) (lf 1368215)) (node (lf 1126020867820241050) (lf 8707529812508821061644) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 14020088513050675347548))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 1135006071808557108) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 11006271524) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8117360104038119899150) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3293515) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 7084333436405832597532) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 990899682174271556) (lf 1794255) (lf 1794255)) (node (lf 62129856929839) (lf 8707601877799440515098) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671546515) (lf 3539321) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 1080987063388209224) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308438262509879364) (lf 8117306057544056471560) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131093) (lf 129754989428796) (lf 8121131093) (lf 8121131093))) (node (node (lf 846763051944411276) (lf 1008889889079164952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622761) (lf 1071933685114978316) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 8117306059743079727116) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104664527037))) (node (node (node (lf 1171591) (lf 3375401) (lf 1171591) (lf 1171591)) (node (lf 15503532199) (lf 1080987065535823968) (lf 15503532199) (lf 15503532199)) (node (lf 17114325151) (lf 1062939679999754276) (lf 17114325151) (lf 17114325151)) (node (lf 131956832239784) (lf 8781713106670514438158) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 114908697043081) (lf 3195229) (lf 114908697043081) (lf 114908697043081)) (node (lf 11142112670088899641358) (lf 6420241643651337650206) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15906480269) (lf 1071977664975962163) (lf 15906480269) (lf 15906480269)) (node (lf 1974385) (lf 8117414153830718210074) (lf 1974385) (lf 1974385))) (node (node (lf 10268876937) (lf 85771571191836) (lf 10268876937) (lf 10268876937)) (node (lf 93091568025198314593337380) (lf 806234502379896840) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 8117414143935113560072) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040503) (lf 8707746005082144538672) (lf 1040503) (lf 1040503))) (node (node (lf 87421577519247) (lf 1134992877669023772) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998078618) (lf 882803942785318926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913288357932064948254) (lf 8117414146134136815628) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 17114734785))))) (node (node (node (node (node (lf 90117) (lf 139654890127584) (lf 90117) (lf 90117)) (node (lf 104464276209806) (lf 810734804009386014) (lf 104464276209806) (lf 104464276209806)) (node (lf 68723839311931) (lf 1112503466699915278) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321745) (lf 8781532961585907662860) (lf 6510321745) (lf 6510321745))) (node (node (lf 40133852209157) (lf 3522857) (lf 40133852209157) (lf 40133852209157)) (node (lf 8486285992611741450374) (lf 1144039659342381156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543153) (lf 12616958003) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 7674539170375017906196) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638247921714299016) (lf 3162463) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131404458762415) (lf 7084333437505344225310) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465167) (lf 5460866824533992112136) (lf 5436465167) (lf 5436465167)) (node (lf 1657386792662171696) (lf 8707745992987516633114) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 85231410240267290920763402) (lf 131951059927051) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916265447573) (lf 806241099449761800) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540295949585891350) (lf 8707745983091911983112) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2023639) (lf 8707854091473201627184) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 1297089473536049176) (lf 1134999474738790440) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 95507501207548606221221916) (lf 846775146168942612) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 59930162520133) (lf 8781316789903305113614) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 756688309946753156) (lf 3522871) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716705222821) (lf 6641584554839210524696) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940559313576148996) (lf 15973376110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792478765) (lf 120956211920916) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 9297969755648862617644) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 7231763262812585050120) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974449) (lf 7674638258362913259556) (lf 1974449) (lf 1974449))) (node (node (lf 1946378253) (lf 1080958476085649452) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 1071931485487259656) (lf 1515699) (lf 1515699)) (node (lf 6241869907) (lf 8117206980551277395980) (lf 6241869907) (lf 6241869907)) (node (lf 17114816747) (lf 8781713142954398154832) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1008901983707070510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103915996946589) (lf 10335182874) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443613413) (lf 8707601871202370748430) (lf 16443613413) (lf 16443613413))) (node (node (lf 6346382602072256233604) (lf 3260741) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59927477755949) (lf 8855148809891132719132) (lf 59927477755949) (lf 59927477755949)) (node (lf 180325276262408) (lf 1112519961656279088) (lf 180325276262408) (lf 180325276262408)) (node (lf 139104396091565) (lf 8117504222524730900500) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822122132367603810436) (lf 3424627) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849681) (lf 7822284277342989189172) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916691) (lf 6936669400828223897608) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 8781641061171104284708) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 125353654681700) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 882782500765073420) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 6936669403027247153164) (lf 68725718605853) (lf 68725718605853)) (lf 16980598973))) (node (node (node (lf 1543577607) (lf 3293467) (lf 1543577607) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 102264246042682) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 846775147242684452) (lf 8523341871) (lf 8523341871)) (node (lf 1958119) (lf 8707709957593427836942) (lf 1958119) (lf 1958119))) (node (node (lf 7600770206283894702214) (lf 3260753) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 846773498580074636) (lf 7084387479601361141788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925259) (lf 1071964471440556100) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 114359544709146) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 483379) (lf 135804450734131) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 107761266884616) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 130855037943876) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 711654512695427100) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 1112473779885522958) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9298167940976408625308) (lf 107761535320076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523833455)))) (node (node (node (node (lf 90119) (lf 138554573062336) (lf 90119) (lf 90119)) (node (lf 4362330141) (lf 1080950781652107294) (lf 4362330141) (lf 4362330141)) (node (lf 33539064438813) (lf 1062927585371848718) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843409) (lf 8707854071681992327180) (lf 1843409) (lf 1843409))) (node (node (lf 9740205152082650513412) (lf 3211569) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 138548129792120) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575601) (lf 16577495108) (lf 12953575601) (lf 12953575601)) (node (lf 8255299691) (lf 90169885884436) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 855780697969049742) (lf 8855446048566051340318) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712335) (lf 6936606350433440595976) (lf 1712335) (lf 1712335)) (node (lf 1974511) (lf 8781587012478017601562) (lf 1974511) (lf 1974511))) (node (node (lf 87421711769747) (lf 1080947480969019403) (lf 87421711769747) (lf 87421711769747)) (node (lf 134702859460773) (lf 1112492471180820488) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134423) (lf 8781587002582412951560) (lf 14430134423) (lf 14430134423)) (node (lf 8523849851) (lf 8707746011679214305340) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204363) (lf 3326217) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 864785696119324716) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 936830091722645524) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918501) (lf 6936669404126758780942) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1155211) (lf 3522875) (lf 1155211) (lf 1155211)) (node (lf 12416524453) (lf 6862963498122637312024) (lf 12416524453) (lf 12416524453)) (node (lf 116561924366468) (lf 1112496871911751728) (lf 116561924366468) (lf 116561924366468)) (node (lf 68726792429613) (lf 7674638249566820237332) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 8855301941074556616748) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670284) (lf 8781289765007005958152) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958563) (lf 7231970443788607258660) (lf 958563) (lf 958563))) (node (node (lf 51129237069845) (lf 1026922978950807610) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023609) (lf 806225706555179020) (lf 2023609) (lf 2023609)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707)) (lf 16846119099))) (node (node (node (lf 10000343173) (lf 3195157) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 1135002773273673774) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 882803943590625306) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547813) (lf 107761669537806) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3408201) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 647179) (lf 990895284127760444) (lf 647179) (lf 647179)) (node (lf 9298240007368016167084) (lf 8781641052375011262484) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 9298167918430513791028) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 8707556831907562078216) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 114361021104176) (lf 2056371) (lf 2056371))) (node (node (lf 103914386186381) (lf 702645114417414168) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 1112503466565697548) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 8707556834106585333772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980549869))) (node (node (node (lf 9666265043505212620807) (lf 3277089) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 2751782947) (lf 1080969473349779520) (lf 2751782947) (lf 2751782947)) (node (lf 12953575583) (lf 936847139790258212) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 8707745986390446866446) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3391829) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062952877763625100) (lf 8412724189696705167388) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906513101) (lf 1112510068198965328) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 6936768489915630878746) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31337759285257) (lf 3359103) (lf 31337759285257) (lf 31337759285257)) (node (lf 1532083) (lf 806225706286743560) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 130851011411976) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 129757136912476) (lf 16980549845) (lf 16980549845))) (node (node (lf 253975) (lf 810733704497758236) (lf 253975) (lf 253975)) (node (lf 11585104751532957909018) (lf 9529876494) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523571287) (lf 130851279847436) (lf 8523571287) (lf 8523571287)) (lf 17114816703)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 6510092319) (lf 783718703803252776) (lf 6510092319) (lf 6510092319)) (node (lf 35738221977629) (lf 1112479277846396948) (lf 35738221977629) (lf 35738221977629)) (node (lf 106993846205060452603936802) (lf 6051198666989325418510) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 92918464454789) (lf 3375413) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920724715757726105608) (lf 6346382606463792283672) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953526449) (lf 16577593424) (lf 12953526449) (lf 12953526449)) (node (lf 16040943843) (lf 7674584206371291693076) (lf 16040943843) (lf 16040943843))) (node (node (lf 5570256915) (lf 3391845) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715618958) (lf 7084360464600666636328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695887) (lf 8707493781512778776584) (lf 1695887) (lf 1695887)) (node (lf 132507191877809) (lf 103365099356196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073901723) (lf 1026906486276390940) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759972) (lf 936823497270362120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 5460875833932270125068) (lf 15101239449) (lf 15101239449)) (node (lf 8523833451) (lf 8781713131959281877052) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 1080958478233501740) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399599773) (lf 990873288056397844) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604253569890156580) (lf 8707556835206096961550) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1206980094170578948) (lf 3350935) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879653513) (lf 8265006119719660945432) (lf 11879653513) (lf 11879653513)) (node (lf 15436792014) (lf 990888681219186736) (lf 15436792014) (lf 15436792014)) (node (lf 13429788191944845590572) (lf 7231970434992514236436) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678120) (lf 8855392013067104190508) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1080987069898670224) (lf 6493920521460625080328) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007667) (lf 7674728330355460833316) (lf 1007667) (lf 1007667))) (node (node (lf 4093878293) (lf 123151745351747) (lf 4093878293) (lf 4093878293)) (node (lf 1564839) (lf 738667312688955404) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 7231790286609372577804) (lf 14832853147) (lf 14832853147)) (lf 68727731888189))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 1026919680751468596) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 990890334647713818) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497435301) (lf 130851414065166) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593105863866925062) (lf 3162443) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577765) (lf 7822194192156302082076) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794253) (lf 1062952874139287612) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 7231862351899992031258) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 7084346957107568115856) (lf 9298167921729048674362) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 64327672045637) (lf 6936714436824497684488) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 107764756545596) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 783709907710230552) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639529) (lf 1062947927746248716) (lf 8120639529) (lf 8120639529)) (node (lf 123709890863261) (lf 6936714439023520940044) (lf 123709890863261) (lf 123709890863261)) (lf 16980484285))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 131951059927112) (lf 11342766243) (lf 11342766243)) (node (lf 17114325179) (lf 990882085961695268) (lf 17114325179) (lf 17114325179)) (node (lf 16175112361) (lf 8781587005880947834894) (lf 16175112361) (lf 16175112361))) (node (node (lf 114908697059465) (lf 3424599) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060943) (lf 6420223629252828135454) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758931085) (lf 1062970465587003443) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762365821102) (lf 8707655920994969059354) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286613) (lf 693629117391912968) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295802005) (lf 8707655911099364409352) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 8781496952580097933360) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080595983) (lf 1008892088102420508) (lf 2080595983) (lf 2080595983)) (node (lf 1126004373065261234) (lf 846754799298174990) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913153246644708950046) (lf 8707655913298387664908) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 17114833121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092313) (lf 92368640999464) (lf 6510092313) (lf 6510092313)) (node (lf 68723839311901) (lf 16577101844) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772475619) (lf 7231790287708884205582) (lf 15772475619) (lf 15772475619))) (node (node (lf 684626317392527492) (lf 3359031) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11342766245) (lf 6346391613663047041048) (lf 11342766245) (lf 11342766245)) (node (lf 811075) (lf 15838576691) (lf 811075) (lf 811075)) (node (lf 62129722712165) (lf 96766955749396) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 7084333445201925619756) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078771784) (lf 6051171642093026263048) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175177937) (lf 129753378816036) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043618171440365453450) (lf 864785690951942188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466995) (lf 990866692798906376) (lf 466995) (lf 466995)) (node (lf 15034138776) (lf 6493893502061884063756) (lf 15034138776) (lf 15034138776)) (node (lf 17114833147) (lf 8781641078763290329156) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 837765197866680366) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 1112518860265586708) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789605) (lf 6936714440123032567822) (lf 15369789605) (lf 15369789605))) (node (node (lf 86321394720901) (lf 3547567) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538393350181) (lf 6420178592157042720796) (lf 33538393350181) (lf 33538393350181)) (node (lf 126458200178822) (lf 1112518862144634928) (lf 126458200178822) (lf 126458200178822)) (node (lf 130307900350637) (lf 7674728321559367811092) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 8855446057362144362542) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 8117233999950018412552) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 8117504231320823922724) (lf 2056437) (lf 2056437))) (node (node (lf 6241624093) (lf 1026943869671735392) (lf 6241624093) (lf 6241624093)) (node (lf 2023591) (lf 846753699786547212) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 8781316788803793485836) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516))) (node (node (node (lf 13221798021) (lf 3162395) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 864793392700719162) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523358271) (lf 12013830180) (lf 8523358271) (lf 8523358271)) (node (lf 1612353545167495266) (lf 8707655914397899292686) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 113810124972175) (lf 3342667) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 6862999529118679597084) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 1062957276212330564) (lf 1925327) (lf 1925327)) (node (lf 69826572574767) (lf 8781388854094412939290) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 8855464099248444571744) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12544308438262509879316) (lf 8707601867903835865096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 130854501072956) (lf 8121131061) (lf 8121131061))) (node (node (lf 990878240020267148) (lf 1026904287588679704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416622745) (lf 1112519959240359948) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8707601870102859120652) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139104664395965))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 123154966970464) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 1112518861339328548) (lf 1581121) (lf 1581121)) (node (lf 15436906664) (lf 6051225691885624573972) (lf 15436906664) (lf 15436906664))) (node (node (lf 114910844559501) (lf 3244381) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142328850567662002214) (lf 6641602572536254922782) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8707854109071898083468) (lf 1071977669606621276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946257) (lf 8707709964190497603610) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393365) (lf 86871083409438) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 9127223304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 8707709954294892953608) (lf 134705007206549) (lf 134705007206549)) (node (lf 974951) (lf 8781532981377116962864) (lf 974951) (lf 974951))) (node (node (lf 105014032031887) (lf 1144000076923781148) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 882783600276701198) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 8781496932788888633356) (lf 1843297) (lf 1843297)) (lf 17114603713))))) (node (node (node (node (node (lf 155653) (lf 139654890127552) (lf 155653) (lf 155653)) (node (lf 104464276177038) (lf 837756401773658142) (lf 104464276177038) (lf 104464276177038)) (node (lf 33539064504365) (lf 990890333842407438) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305041) (lf 8117504218126684389388) (lf 15101305041) (lf 15101305041))) (node (node (lf 40134926082057) (lf 3408175) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 1080990364070707302) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 12617932860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315742819) (lf 8117261028144852451348) (lf 7315742819) (lf 7315742819))) (node (node (lf 936845489248256140) (lf 3211615) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403519221903) (lf 8855220868584682405918) (lf 131403519221903) (lf 131403519221903)) (node (lf 909391) (lf 5682227753418909384712) (lf 909391) (lf 909391)) (node (lf 16175194349) (lf 8781532969282489057306) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590831888008332066826) (lf 131951059927107) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 846751500763291656) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 8781532959386884407304) (lf 1761491) (lf 1761491)) (node (lf 206716307161204) (lf 8781641067768174051376) (lf 206716307161204) (lf 206716307161204)))) (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 1297089473536032792) (lf 783720902826508332) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 95509714830349899919622172) (lf 846758101792555028) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930162520101) (lf 6051225688587089690638) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 106507) (lf 3359035) (lf 106507) (lf 106507)) (node (lf 97318121808009) (lf 8412471985918548705304) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910645915652) (lf 846773490995847216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 129752305074196) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46730922074131) (lf 3260781) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416605737) (lf 7084387488397454164012) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 7674485120582419595272) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 8117360116132747804708) (lf 16174948529) (lf 16174948529))) (node (node (lf 4093878299) (lf 1026916381881040942) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 1071955126732570632) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 8707502790911056789516) (lf 8255152219) (lf 8255152219)) (node (lf 17114816731) (lf 8781713149551467921500) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630683653) (lf 3358995) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 1026916382216585262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905971885) (lf 12013748250) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906676933) (lf 8781388847497343172622) (lf 15906676933) (lf 15906676933))) (node (node (lf 7526974222789667537028) (lf 3293509) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926672416781) (lf 711654511084814364) (lf 59926672416781) (lf 59926672416781)) (node (lf 1477224663142137864) (lf 882808893070671932) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104127590573) (lf 8707800032884510294036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3473779) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 8265006135112823734324) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698602707) (lf 7231817306008113594376) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 8781713118765142343716) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 1135032459752079460) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639465) (lf 936825693676134412) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 7231817308207136849932) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180253))) (node (node (node (lf 2617319431) (lf 3326235) (lf 2617319431) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 1135009370343440442) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 882803944261713956) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 8781496933888400261134) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842263877932630150) (lf 3293521) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1062952877965025444) (lf 9297996768450533867548) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1053962173398220938) (lf 1112519962998456388) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 110621361578709332299202606) (lf 120956614574106) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1677910025) (lf 3441021) (lf 1677910025) (lf 1677910025)) (node (lf 417827) (lf 806221308240166920) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 114358336749576) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564533) (lf 120960238452816) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080595983) (lf 756690508969213980) (lf 2080595983) (lf 2080595983)) (node (lf 1531963) (lf 738668407637180430) (lf 1531963) (lf 1531963)) (node (lf 6510305311) (lf 114358605185036) (lf 6510305311) (lf 6510305311)) (lf 8523735103)))) (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 6509813789) (lf 86871083253790) (lf 6509813789) (lf 6509813789)) (node (lf 68723570860077) (lf 1112519959374577678) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 8781641047976964751372) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740205152083657170950) (lf 3244337) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 31338833158153) (lf 139647641436280) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 13959299123) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960235) (lf 6493992585651732906004) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176731410598) (lf 1008893186003435550) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040730831) (lf 7231754255613330292744) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 8707854079378573721626) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008792731) (lf 1080947480969371672) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702859460757) (lf 882803942382665736) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255893) (lf 8707854069482969071624) (lf 15101255893) (lf 15101255893)) (node (lf 8389615723) (lf 8781532987974186729532) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 94567664255020) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472891) (lf 936847138716516372) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 7231817309306648477710) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1171595) (lf 3195197) (lf 1171595) (lf 1171595)) (node (lf 11342749833) (lf 7084324427007554584600) (lf 11342749833) (lf 11342749833)) (node (lf 125358017388676) (lf 936845484885434416) (lf 125358017388676) (lf 125358017388676)) (node (lf 13429788193594314408036) (lf 8117360107336654782484) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681343016) (lf 9298023798844391161900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1008921229322190992) (lf 5682263782215928414216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 8117414159328276348964) (lf 958547) (lf 958547))) (node (node (lf 33537051025421) (lf 105557948629003) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564851) (lf 806229005090111500) (lf 1564851) (lf 1564851)) (node (lf 745499) (lf 81373255860236) (lf 745499) (lf 745499)) (lf 9372081034554964132026))) (node (node (node (lf 11074084997) (lf 3227925) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063587) (lf 837768496401563700) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 936847139119169562) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 6641602571436743295004) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 1112510066856788028) (lf 876635) (lf 876635)) (node (lf 8855504637150434525356) (lf 8781713109969049321492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080579607) (lf 3375481) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833297) (lf 8265006138411358617658) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995625029) (lf 8781343808202534502408) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 120958090969136) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230797) (lf 711652313672171544) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 990868890009886732) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 8781343810401557757964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980549853))) (node (node (node (lf 9597689991) (lf 3293473) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 1135012668878323776) (lf 3154452519) (lf 3154452519)) (node (lf 17114341567) (lf 936838890433151012) (lf 17114341567) (lf 17114341567)) (node (lf 16175128805) (lf 8781532962685419290638) (lf 16175128805) (lf 16175128805))) (node (node (lf 97316511015053) (lf 3490133) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709976289488437388) (lf 1008892086491807772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432077) (lf 1062963873282097232) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017742) (lf 7231916395095520575514) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825410057) (lf 3383707) (lf 3825410057) (lf 3825410057)) (node (lf 1466531) (lf 666607519627640840) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 7231916385199915925512) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 130856648556636) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228112399) (lf 837755302262030364) (lf 4228112399) (lf 4228112399)) (node (lf 105016045559963) (lf 12013649934) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523571231) (lf 7231916387398939181068) (lf 8523571231) (lf 8523571231)) (lf 17114718399)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 4362313753) (lf 810740301567524904) (lf 4362313753) (lf 4362313753)) (node (lf 68723839311925) (lf 9932529684) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 81373390077966) (lf 15504023779) (lf 15504023779))) (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920724719606218145800) (lf 7084252369413516525592) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869299194305118384) (lf 14764703795) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16846282987) (lf 8117306064141126238228) (lf 16846282987) (lf 16846282987))) (node (node (lf 82814444134824463330082835) (lf 3457381) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176664227982) (lf 8855247895680004816936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 8781280757807751200776) (lf 16040714383) (lf 16040714383)) (node (lf 1974509) (lf 107763145932836) (lf 1974509) (lf 1974509))) (node (node (lf 6862900449933387776138) (lf 1026907585788018718) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9002857885867424759956) (lf 1112503466297262088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034138836) (lf 5682236762817187397644) (lf 15034138836) (lf 15034138836)) (node (lf 8523833435) (lf 8117504248913009967172) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 872488965) (lf 3293453) (lf 872488965) (lf 872488965)) (node (lf 55528088969251) (lf 94567664648236) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021037) (lf 990890334245060628) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382180388) (lf 8781343811501069385742) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1206988890263601156) (lf 3375425) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416524425) (lf 8855392002071987912728) (lf 12416524425) (lf 12416524425)) (node (lf 14362984582) (lf 990888683031461936) (lf 14362984582) (lf 14362984582)) (node (lf 13429788193594314358828) (lf 8117414150532183326740) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333661736) (lf 8412724198492798189612) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898653840) (lf 6936642379230459625480) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811059) (lf 8117450188125295378468) (lf 811059) (lf 811059))) (node (node (lf 6241361941) (lf 131948912115723) (lf 6241361941) (lf 6241361941)) (node (lf 1564823) (lf 12013633548) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 7674512144379207122956) (lf 14698569883) (lf 14698569883)) (lf 68727329366109))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 1080962876280012852) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1062947928685772826) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 7231916388498450808846) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961593105864873598986) (lf 3195211) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103915728511117) (lf 8264916049926136627228) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925325) (lf 1112518862949941308) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 7674584209669826576410) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3473785) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320616) (lf 8855446067257749012544) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 51132995510293) (lf 7231862342004387381256) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 114361826410556) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730837) (lf 837753103238774808) (lf 121508719730837) (lf 121508719730837)) (node (lf 8120639513) (lf 1071933684510515212) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 7231862344203410636812) (lf 139103322218653) (lf 139103322218653)) (lf 16980353213))) (node (node (node (lf 10134610055) (lf 3309861) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 9664659528) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 1062939679261089828) (lf 12819226783) (lf 12819226783)) (node (lf 16108011748) (lf 8707854072781503954958) (lf 16108011748) (lf 16108011748))) (node (node (lf 114910844559503) (lf 3539287) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026049777679) (lf 7084306415907579953182) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611405) (lf 1062970470351863900) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762097385646) (lf 8781442897289941483546) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893321) (lf 3539327) (lf 10268893321) (lf 10268893321)) (node (lf 33538661720085) (lf 1112473779482869768) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416725) (lf 8781442887394336833544) (lf 16443416725) (lf 16443416725)) (node (lf 1135041811574325428) (lf 7674728336952530599984) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2080563215) (lf 1080949682140479516) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150620029082) (lf 846775145766289422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357932333449246) (lf 8781442889593360089100) (lf 12913288357932333449246) (lf 12913288357932333449246)) (lf 17114833089)))) (node (node (node (node (lf 1106053) (lf 3424519) (lf 1106053) (lf 1106053)) (node (lf 1297071879068287000) (lf 1026913083681701928) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 33538661785629) (lf 792714901700608020) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007331) (lf 7674512145478718750734) (lf 15504007331) (lf 15504007331))) (node (node (lf 756683911430455428) (lf 3408183) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 6641539518842936737816) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 15839158380) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 103364025614356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 6862999537914772619308) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513262256791076936) (lf 78074452492296) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16175177905) (lf 130852890460196) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043618172539877081226) (lf 94562832187403) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 417831) (lf 1112510063367127048) (lf 417831) (lf 417831)) (node (lf 15034122392) (lf 6936615359831718608908) (lf 15034122392) (lf 15034122392)) (node (lf 16980599019) (lf 8781713136357328388164) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 864786795630952494) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472885) (lf 1071955127537877012) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681093) (lf 7231862345302922264590) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 6641539521041959993372) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 1071953475719815216) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 8117450179329202356244) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626117) (lf 3482023) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524493969) (lf 7084387492795500675124) (lf 97318524493969) (lf 97318524493969)) (node (lf 5704933395) (lf 8707529810309797806088) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 8707800041680603316260) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 1080987063388209163) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023575) (lf 846775145632071692) (lf 2023575) (lf 2023575)) (node (lf 53332555817045) (lf 6051225687487578062860) (lf 53332555817045) (lf 53332555817045)) (lf 14020088513050675216444))) (node (node (node (lf 7231862348606289805445) (lf 3195163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 102264245649466) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341791) (lf 11006828580) (lf 4228341791) (lf 4228341791)) (node (lf 1612353544697692198) (lf 8781442890692871716878) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 96217938911367) (lf 3178833) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 7084360458003596869660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 1112518863486812228) (lf 1695883) (lf 1695883)) (node (lf 69826438324271) (lf 96767358402586) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827363070096) (lf 1080987063925211232) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544308434414017740820) (lf 8781388844198808289288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 114362363281476) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282651873428) (lf 1080947483117223960) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526441) (lf 666610813599121422) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 8781388846397831544844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 3424553) (lf 1368199) (lf 1368199)) (node (lf 11745419399) (lf 1135030261064368224) (lf 11745419399) (lf 11745419399)) (node (lf 4362592305) (lf 1071955128611618852) (lf 4362592305) (lf 4362592305)) (node (lf 16108011688) (lf 84672327663636) (lf 16108011688) (lf 16108011688))) (node (node (lf 114910844559497) (lf 3277149) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524477583) (lf 7084324430306089467934) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1071977665580089436) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 8781496940485470027802) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416393353) (lf 86871082819614) (lf 12416393353) (lf 12416393353)) (node (lf 93091568007182266614972436) (lf 12013600776) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 8781496930589865377800) (lf 134704470204565) (lf 134704470204565)) (node (lf 974935) (lf 8117504237917893689392) (lf 974935) (lf 974935))) (node (node (lf 855771350710796430) (lf 756691608480841758) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026805) (lf 1112496869630050318) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 7674728317161321299980) (lf 6510321745) (lf 6510321745)) (lf 16980517089))))) (node (node (node (node (node (lf 286725) (lf 139654889996480) (lf 286725) (lf 286725)) (node (lf 855771350710796430) (lf 864777999537930270) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504349) (lf 1062927584633184270) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843421) (lf 8707800028486463782924) (lf 1843421) (lf 1843421))) (node (node (lf 9740061028098481635332) (lf 3457327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 131951059992688) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 13154803780) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255283307) (lf 8707556838504631844884) (lf 8255283307) (lf 8255283307))) (node (node (lf 936845489248256136) (lf 3277151) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131403384938639) (lf 8855301933377975222302) (lf 131403384938639) (lf 131403384938639)) (node (lf 647183) (lf 76974940848136) (lf 647183) (lf 647183)) (node (lf 16175194349) (lf 8117504225823265783834) (lf 16175194349) (lf 16175194349))) (node (node (lf 85232590957989897477251082) (lf 9664659523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702591025301) (lf 846775145363636232) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 8117504215927661133832) (lf 14430134423) (lf 14430134423)) (node (lf 1693419988264583224) (lf 8781713125362212110384) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1204359) (lf 3260681) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 810742500590780460) (lf 6644080675) (lf 6644080675)) (node (lf 95509714816837451367415836) (lf 882803943187972116) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 55531981545509) (lf 84671925010446) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 122891) (lf 3391803) (lf 122891) (lf 122891)) (node (lf 11879653541) (lf 8855193843688383250456) (lf 11879653541) (lf 11879653541)) (node (lf 125907840311429) (lf 882802288551682096) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129722662957) (lf 130851816718356) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672361) (lf 9297996777246626889772) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 8117206978352254140424) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174948529) (lf 8707655926492527198244) (lf 16174948529) (lf 16174948529))) (node (node (lf 6241361947) (lf 1026919680415924276) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 1071931486091722760) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 8781289767206029213708) (lf 6241869851) (lf 6241869851)) (lf 17114816699))) (node (node (node (lf 4630814725) (lf 3391763) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 1080959577745129518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971869) (lf 792718200235491354) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676901) (lf 96766553096206) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538124849165) (lf 6346436651858344083484) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 1112496872717058108) (lf 745551) (lf 745551)) (node (lf 139104127393965) (lf 8781587009179482718228) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318390276241) (lf 9298023803242437673012) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 7674539163777948139528) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 103365904662576) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186389) (lf 1144039659006836836) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825639449) (lf 936847138179645452) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 7674539165976971395084) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180221))) (node (node (node (lf 1543626759) (lf 3178785) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 105562780532800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575611) (lf 1112496871106445348) (lf 12953575611) (lf 12953575611)) (node (lf 1892519) (lf 7674728318260832927758) (lf 1892519) (lf 1892519))) (node (node (lf 7600842271574581174410) (lf 3342673) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1062946280693858444) (lf 9298023790048298139676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027432133) (lf 990906279244038224) (lf 14027432133) (lf 14027432133)) (node (lf 110621361574202983892762670) (lf 129752707727386) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1677893641) (lf 3473789) (lf 1677893641) (lf 1677893641)) (node (lf 417811) (lf 806222407751811080) (lf 417811) (lf 417811)) (node (lf 121510330785941) (lf 120955406614536) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 129756331606096) (lf 7852433461) (lf 7852433461))) (node (node (lf 253979) (lf 774704907478728732) (lf 253979) (lf 253979)) (node (lf 11585104751533025091634) (lf 806234502782550030) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523620439) (lf 120955675049996) (lf 8523620439) (lf 8523620439)) (lf 14093884496544902529086)))) (node (node (node (node (lf 286727) (lf 3195139) (lf 286727) (lf 286727)) (node (lf 4362330137) (lf 1134993977180651550) (lf 4362330137) (lf 4362330137)) (node (lf 68723570860061) (lf 806229005626982420) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181475939) (lf 8781713105571002810380) (lf 7181475939) (lf 7181475939))) (node (node (lf 9740205152083657170948) (lf 3260721) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339370061833) (lf 5829873772398985314328) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559225) (lf 13960110160) (lf 12953559225) (lf 12953559225)) (node (lf 15906726115) (lf 6936714443421567451156) (lf 15906726115) (lf 15906726115))) (node (node (lf 5570207763) (lf 3228003) (lf 5570207763) (lf 5570207763)) (node (lf 1071953480082833550) (lf 7084324435803647606824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448463) (lf 7674476113383164837896) (lf 14027448463) (lf 14027448463)) (node (lf 16175194289) (lf 8781713113267584204826) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194837147) (lf 774704902311346204) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702322458773) (lf 936823494652878856) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150809) (lf 8781641045777941495816) (lf 14430150809) (lf 14430150809)) (node (lf 8389615707) (lf 8707854098070271393852) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 1017911383462019235) (lf 1008900884195442732) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 103916399665325) (lf 936830094340128788) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418382426148) (lf 7674539167076483022862) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1269899) (lf 3277117) (lf 1269899) (lf 1269899)) (node (lf 101716705222793) (lf 8855211858086892765208) (lf 101716705222793) (lf 101716705222793)) (node (lf 125358554259588) (lf 936847140595564592) (lf 125358554259588) (lf 125358554259588)) (node (lf 13429734148749317144620) (lf 8707655917696434176020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840616371656237074) (lf 3260783) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124826914795126824) (lf 1008900880974020652) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080978823360118928) (lf 6051198663690790535176) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958515) (lf 8707709969688055742500) (lf 958515) (lf 958515))) (node (node (lf 51129237069837) (lf 1008911876090232843) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 738667308125552652) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 6493920523659648335884) (lf 14832853203) (lf 14832853203)) (lf 2072701))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 864790094165835828) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401632412) (lf 1112503467505221658) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079493) (lf 120955809267726) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961448981879698046982) (lf 3490121) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915728511141) (lf 6862963500321660567580) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175328519692063621130) (lf 1062952873400696883) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368015970476) (lf 90170288537626) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838675991) (lf 3408249) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 9298023806540972556346) (lf 106114751733905) (lf 106114751733905)) (node (lf 51132995624981) (lf 90169080578056) (lf 51132995624981) (lf 51132995624981)) (node (lf 1728691) (lf 129754184122416) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730843) (lf 756688309945958424) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 990890333708189708) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 90169349013516) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980549821))) (node (node (node (lf 10134560903) (lf 3326241) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 123154966773832) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 990882084149420068) (lf 12819325103) (lf 12819325103)) (node (lf 15504023721) (lf 8117504219226196017166) (lf 15504023721) (lf 15504023721))) (node (node (lf 114908697059469) (lf 3359063) (lf 114908697059469) (lf 114908697059469)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 1071971072536854608) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762366017710) (lf 7674638252865355120666) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428896601853558792) (lf 3408255) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466515) (lf 693629112828510216) (lf 1466515) (lf 1466515)) (node (lf 14832803989) (lf 7674638242969750470664) (lf 14832803989) (lf 14832803989)) (node (lf 16443547861) (lf 130857722298476) (lf 16443547861) (lf 16443547861))) (node (node (lf 253967) (lf 864776900026302492) (lf 253967) (lf 253967)) (node (lf 138001394393243) (lf 16577052686) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523538463) (lf 7674638245168773726220) (lf 8523538463) (lf 8523538463)) (lf 1148555360443678910)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 6509797401) (lf 837761899331797032) (lf 6509797401) (lf 6509797401)) (node (lf 35738221912093) (lf 12013699092) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772459235) (lf 6493920524759159963662) (lf 15772459235) (lf 15772459235))) (node (node (lf 92919001391241) (lf 3424565) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 702645109585575960) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 14765416540) (lf 565315) (lf 565315)) (node (lf 1126030764565946594) (lf 8707601874500905631764) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10134659219) (lf 3506533) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 7084387486198430908456) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 5460875831733246869512) (lf 1712209) (lf 1712209)) (node (lf 16175177937) (lf 114360215797796) (lf 16175177937) (lf 16175177937))) (node (node (lf 8043492070650799079562) (lf 1026913083346157608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002839869819446395028) (lf 990866690986631176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159665344664) (lf 6051171644292049518604) (lf 123159665344664) (lf 123159665344664)) (node (lf 8523833403) (lf 8781587035567761784900) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 1135001673762045996) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 990873289868673044) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676963) (lf 90169483231246) (lf 15906676963) (lf 15906676963))) (node (node (lf 1206988891270258698) (lf 3440961) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6789194545579406164104) (lf 1080947481506611224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15436726406) (lf 1062946276330856496) (lf 15436726406) (lf 15436726406)) (node (lf 139104396091627) (lf 8707709960891962720276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670547) (lf 3375473) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 8855446056262632734764) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 7231790284410349322248) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 8707745998485074772004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878285) (lf 1026937272601968724) (lf 4093878285) (lf 4093878285)) (node (lf 2023615) (lf 16577036300) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 8117234002149041668108) (lf 16846119067) (lf 16846119067)) (lf 68726792364093))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 98965711159348) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 1071955127940530202) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 7674638246268285353998) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 87420906365063) (lf 3260747) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812916909) (lf 8855211860285916020764) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679499) (lf 936856486645727300) (lf 1679499) (lf 1679499)) (node (lf 69826572574827) (lf 8117306067439661121562) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429659287) (lf 3506553) (lf 14429659287) (lf 14429659287)) (node (lf 8855234388183685070992) (lf 9298167925027583557696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135043605) (lf 7674584199774221926408) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131109) (lf 120958896275516) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730829) (lf 864774701003046936) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 1071955127001006092) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 7674584201973245181964) (lf 139103053717661) (lf 139103053717661)) (lf 139104664527069))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 138548129792072) (lf 11342766215) (lf 11342766215)) (node (lf 17114325167) (lf 1062947929356861476) (lf 17114325167) (lf 17114325167)) (node (lf 131956832239784) (lf 8781641049076476379150) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 97316510998665) (lf 3178845) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585039) (lf 8855193846986918133790) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832738445) (lf 1062970466325332060) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 7231970438291049119770) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715094446217) (lf 85771570872331) (lf 101715094446217) (lf 101715094446217)) (node (lf 64325524299797) (lf 738665109102297096) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206597) (lf 7231970428395444469768) (lf 134705007206597) (lf 134705007206597)) (node (lf 991351) (lf 8117450194722365145136) (lf 991351) (lf 991351))) (node (node (lf 4228112399) (lf 85771571626012) (lf 4228112399) (lf 4228112399)) (node (lf 1126003273486450842) (lf 882783596854009870) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12913288357932333383710) (lf 7231970430594467725324) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 17114734817)))) (node (node (node (node (lf 1138821) (lf 3490055) (lf 1138821) (lf 1138821)) (node (lf 1297089471254331416) (lf 1080956279210246184) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 68723570810925) (lf 792714906264010772) (lf 68723570810925) (lf 68723570810925)) (node (lf 1053968771944571042) (lf 8117234003248553295886) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 756688309476966532) (lf 3424567) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879653543) (lf 6862900447727854010392) (lf 11879653543) (lf 11879653543)) (node (lf 55531042054213) (lf 15838666860) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129722712109) (lf 107762072190996) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161240211) (lf 3178861) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 7084360466799689891884) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884099144) (lf 6493893499862860808200) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507057660081) (lf 6936768495413189017636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 1026915282369413164) (lf 1286173) (lf 1286173)) (node (lf 417815) (lf 1062947927477813256) (lf 417815) (lf 417815)) (node (lf 1794139) (lf 7231763265011608305676) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8707854109065387671632) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 3260687) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 95667175882798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557073053) (lf 738675004706947098) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681061) (lf 7674584203072756809742) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 95118293082253) (lf 3195205) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416805) (lf 8264852999531353325596) (lf 59926672416805) (lf 59926672416805)) (node (lf 180325276262468) (lf 1071955129416925232) (lf 180325276262468) (lf 180325276262468)) (node (lf 139104396091621) (lf 8707745989688981749780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783057) (lf 8264979113515059462196) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150867) (lf 8781316786604770230280) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 8781587017975575740452) (lf 2007219) (lf 2007219))) (node (node (lf 51129237020685) (lf 1080987063388209219) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653869361316282518) (lf 882782497342382092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605909) (lf 84671790792716) (lf 68725718605909) (lf 68725718605909)) (lf 16980599021))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 1026922979286351930) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 16577232932) (lf 8523341883) (lf 8523341883)) (node (lf 16040911075) (lf 7231970431693979353102) (lf 16040911075) (lf 16040911075))) (node (node (lf 113811198828687) (lf 3211601) (lf 113811198828687) (lf 113811198828687)) (node (lf 130303739076749) (lf 8855247889082935050268) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925339) (lf 1071964470836232243) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834702) (lf 103364428267546) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 9372026976508780085344) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 96766150443016) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 120959433146436) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282651873420) (lf 83572548370456) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 806225706689396750) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 96766418878476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9335178535360133824700))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 1080989264559079524) (lf 15503581351) (lf 15503581351)) (node (lf 4362575929) (lf 11811577904) (lf 4362575929) (lf 4362575929)) (node (lf 16107995304) (lf 6493947549655459119124) (lf 16107995304) (lf 16107995304))) (node (node (lf 792713258540826760) (lf 3293533) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221927) (lf 8855211861385427648542) (lf 131403519221927) (lf 131403519221927)) (node (lf 663631) (lf 1112519964609069148) (lf 663631) (lf 663631)) (node (lf 62129856716849) (lf 7674728324857902694426) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828746454143238280) (lf 105562781081664) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568025196665124454420) (lf 9127780360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089207) (lf 8707800048277673082928) (lf 2089207) (lf 2089207))) (node (node (lf 87421510402190) (lf 774706006990356510) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738222026797) (lf 936826793187762190) (lf 35738222026797) (lf 35738222026797)) (node (lf 794717) (lf 8117450174931155845132) (lf 794717) (lf 794717)) (lf 16980385985))))))
set_option maxRecDepth 524288 in
private def p40499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b247ec8fd1262230a887c7b70d614436036804b0131442e3f683090de5440e2359103040944261ef90e902fd431624090c487eb0dac23883f4a20f06dc0d281bb1b91249626484c70f6e2492882c36b07e9440e1d48494a20315bc2ec50ff86e2051a87ec86b0439216e42d812d12b6212287dc481066143e629f8750924b249435850f7817e282a4a0c9410e6d43d602881c502320522879c15308ea07f2878c02904c543be0d281b31d0543b62e490eba176237a490c92112ba237a425c54b0bc1023e4ae884a811b023c000808ca1d30ed424a50e7906621ac11250e581f214b2871c131109b252c42648f392a623ca870c27506190fce1b583f2a1bf02b403680f301c54376390852aa1b7087486cc85b12b6219a86bc06d01d63fa286ac06d009203ac04e50d38c0e177a868c8e710df22cc43750cf89ca1a4e34a86930ea142e605690b8a19b120411050cb8512022a864c04f0959431e3858a32a18b0ba451548eb870a0efa42ac85511d5430e0b081428e7b1cf43a387de8f431e841f948ad92ba22b2860c3df092942fe1b88248a0ab0e140a344cb8996131c82a50bd85d228ca457c931115d20de459883690d724c443550bb92ba23e2492c9251fbe172a85cc0e701d201b408450b7815601b407580e2a16b06ec2e550b389e6015432684aca16302bc08c8b16a15f00d405a50ad897a0a2c29183352157224447250a989aa1344331870f0de1429e154809ea14b0dc413250a3806a022a825c1a321020434825486192622182850c0790969427e027809e8f9f1f0c3e78750a13b01cc25b509b89aa134438586630dd9426684680b4a12f15cc0a150958f6e0b340e186b11f6a02da849c92711fd424626b908f86de0db4018508d9f6a1ac2845c28b047d42263d786b091232424448508791ce240428e84c70b91411e0209046805700ac01084f90195421615a8177013d420e02c84ef0af212aa840c0a5007a06c4059507f8c06148a83ec03d01723ed435749279212249a1f8c4f301950e4e02d84ae849f0dac217839507260fc402b824f20f704640185079809e12ba83bc78b0ef21b6c3f3507586d204e41ed8394a0d30dac83448399072256c41050738ade178246dc8db099d41c645f88dea0df010405a906d8a3a41ae41b88b311cd41a623883f0a06b02b481a482592962092833c7150d914196185827f0dd940ce05680ab20660412831c83b20b325744904529815602b4294497ba0b225ec3909032a0c33ddc25e8d70a0bf06e477843e986c60fa24bfc10512fd41761d483a503f94166305897ba0b202bc05681ff12f5416e45a896b92da25aa4bdc0ab015a25ea82cc0af015a079c0f78e2892f704144bd50578b5a07cc0c25055821a0612829d0450169414641d88bf92ba22fa827c56b09554136386852aa0970614824cfb91059411e05984a1208b20dc45988c6a0870ee40fe50419206256c46e503f916a22964b688a507cd22e645c88bb12d140f60bc809a912f254c44b503b92da22923c4c7770f1140d62349034a07336cc0d18e80a06f18dc3a85019a0320dea81ac27506760c2a819c4dd09ae14aa80dc3610eb6406a818c55f0ea1406e3bb83c9203540be23b86f0a03f02ac80f502785223f1e1d08fc710f122662399026902f205c44c437b86c20dea816c96311d514a62948104902b20540b7502b86d210f41eb876d072940861e98777204140a605780ad03fd409e057836b0f4e0fe2812cde7034e36fa811c8b712a3254c4a84815902a255a1ccc369073124fe1b5893ea0430a543c3887f90fe24f44aa501f8d860ba280ec3d30eee0d843ad823720371e1c1bc9019912a253a80bc15308f207f2101c56f029107fe0ff83b50405405610f9013905e40464ae8868a01f205c45c500d8c0a176a42bc95310ad24fe23383f0923b24f448e485592c6215240dc81b127e1cda805c31110a5402642a889592c6225244dc81b11360e8243ec95310f924664b68918927724f449d50078e960efa42cc771072d205640a8858a00b0da41c9439786d20e5a801c179013d40067888f4f0596377a7ffc2cd1e8d0f9e1b183e691df08e4148431192da23ba187c30f07660c42141c22905053ff6461884f9262213a58bc5b3032d0e461b4839096272b245898407162d3fee1b587a107ed3fe61b583f09fef0e847e388b49feb02ac02880c48917124c24583be9fe702ac16f84f900a6031a7f8c9231183252c4604fef89ee01440e980c49f5701547d54fed8156015427980c69fd70b440634887927a221a7f4c0ad01c93f9e1978fe5905e25744454fe3815a038c072809d0136057c23a827987c209e27d9c0ab1f65204e05a8831102623042514fe190663f7e49888fc9fbb125c316804709453f6e4628875921221d27ecc2f301a53ec601f8fb101693f5e286870d0a5d02d605280b49fab1c5c36640d3814e034a7e9c02900463f46159809c9f9f16fc3594fcd8e6e23c47e5c96312813f2637e86ae9f8f25b444d4fc5854a02727e1c663096d3f060b3821e9f7f0ab404e4fbd905a3eee4ad88389f73256c42d4fb790ba257441d4fb5924e242441a4fb389da031a7d8c2431f5f20c4439c94b10e514d628780e48a6714cc268853484f31e0413c83be9f5b14540744fab89e612b27d4c2b1053e0efa7d3c3c307fa12123c2c7770f09) (ReplayFast.packedGroup 6 0x484605a920fa08a128a906c83b105e02d2905c69124131a3c3a852078282050c3b99004a40b1dc41cc52038fa21b3a900c7af0b8d42fe2a5849f217e05128ffc83711b5052e0a5823ea3fb44b43a8869109c9197e382868d0c8e197a8fdc621094547e644f8904a3ef13c4272509780b2425a8f5c4f123d5453e34685110e0a453a8fad17523e720e404351f1805e098a8f5c6532221052e1b88145829600840a2465f8cbe47aa8f7c2bd051642bc88b90a2a3db16d43a851eb89ea1b243eb912d09c91f1627a86430c6e44b42ef85db0f8a40c28f4c46f0f41478e8f180b2a3cf445c05951c18d1a0b4c8e051e5837e15544a451e39062209404451e18a2a42da8efc555025946660279198a3bb1f2c3a851db89ea47663e886c8a3af191486451d58aaa12828e9c6451f55474602d86530961473e7de80b8a39b202c404879b0fdd11ce23987a70fdd40de3219036a39718bc48988d2923b134426d86cc874324741d051c985de0cba8e3c075077d47162b984b0a3871a348e0c7090d9945d62849174a37f218426751bd8c421b328ddc68d0e0a1b328d0d1a123731a4434791b78ac215c43a841898b4e06228dac5a10b9146ce46391b1906e02ca8d7c82d016546b611c84a2a3571c6432386cca353013c8d3c5730955469641780b2a347152c09651a189e21c6432286cca33f01440a4519d80a60b44061519b8a8604828ccc0730135465e08681ab03090fd63d583f4a32b05640ae8030a3273eec068519190c220fc068518f821a06128c6c6f9050a0d6a8c5c6a10b994626013809aa30f198c259518580e600c28c1c121006146062c784b4a2ff452c251517d91ee17228bdd139013145e639182d1054e0d728bbc4f300aa03128bac0611fb145ce3f788048cbf08ac32f42fb84da0bea8b8c5a111b545be289807905de03a28b6c229006145ae2d38186a2d315a43a848ab915625d28b3c1bf007a02e28b2c6b122c713342e551618c8219543a8515f8aaa12928adcfb90b4e456c0c2515d908a25c28adc019108d456608c8196a2af00d4059515589de01642bc84b0a2a73ea41ad51518a22453e33186f0a29b0184068513d858a42ba885c30501cd421628884b48cbf18ec32f861ea0fb018406950578a2601e4074504b8232050a823c0b50002034a813c2ad013d3fae3d3847307e53f8e0f989151f4f0034068496d8d060bcc371496385d2279a157c07911750a7614e82af077d2586289807901c52576030882d1f76034a4adc90f0f7909c6138826b065d254e01a9026929701b47f14949814a411a4a3c0a920952516052907c902701044094943892e44f24a0c515221524f630590dc9257012c84249158152415a486c0ab1fd519763bd865c8cb71dec32d44a1892e1282252c4970949128e24b84a287d70d8c1f547878eee1e1a2c1c77d0b051f9e3bc87e6830702a40c14189815206220c3c0a9030d0616054818481ab029c06a437f86c20dfa1bcc36106f10df61b0837c819f029c06740d1814e034246ac4571f4d02ce05280b2816f029405b40b9814a02e23d0c36b0f4122ee2888fc2915722ec45548839176220a459c95311a921164a98844903b254c40e4877916621da432c8b310c921464598850908722cc421489f92ba227a00dc95d003521c64ae8870901f243440748ed921a23b2467c90d119d244e49e8914919b24f4466491192c6250240cc9631031243e4b189609213258c48948a792c6229a08ac96d022901ae4b6806a9163242445848a192962282408c94b1021211e4ad8846901b256c406490392b624aa46cc95b12051cde4a4873691af251c39b48d592861cda469c9450e6d184e48886129143243c30944cf91ae133a44fc8d5099d227646c84ce908f234c26743a191420e82422c89f0741207e44e83a0822b211408a4819908e0452035c81900d5207640e806a901f207c035401b901e006a408c81100352036406801a87e302ac1f8507788c641da58bc0af162d06660578198832b02bc0ca419b815e066a0cec0af0339038605680e09f5b02b47d640e9815a03a21fcc36b07f10fde1b583f68fdf1dfc3f74197815e065a064c0ab0191032e05580ca818702ac061412186de04821cac369072908be1b6822e81cf02b407340e3815a038a29ac0ad0a69031e05580c6818b02ac06240e58a2a039286fc50f21bd3fbe0558fee9263152c2ed492f925e241e4988906a29722fc41151498cc21d428a3c7231011451628884e4a25b16c4896514389a213642ed428385fa0a0a8a0c2fd077d24ce4848932a27f18e43248750a27b0104165862d102544e60379138a277196433c513980e20efa813d0a301120f4481351379fe21aba415c8b3105544d61658f1281470acc050c0a1003a028a899c4ef0ad6016c255513189d218242984fcb8f6e172a183c3a10e6e3f2c44e426985560efa130c26900460982072c0ad00ee0c1c072512f83f20efa896c5af0ea10ad615a83be91470e8445d88a290bb257442e512b837606947835129805e051a893c3dd092944964a88784a023089447cd01111f109e62ce867f04f219d2891c04d055a09a2890c4ef009e413a88fc4e70955447630485de9b87446c6e181a71bf1446e0d181b91df144661628de0a22f208c417c95d105d4456304852a999b332c66683bea2270b147ac511180b6)) (q (ReplayFast.packedGroup 6 0x12829cdc7810efe1bb29ccc039272f01840455395835a02da90ac07b096d3ede02b81409027125c4094915a42a3edc48a504d8a1a41329c9c6830a02211a9c8c7010a414e3e34e8846a32701848c9882ca71b078c2c085f8a7170b1437e86b0a7133e9c0c25387837e4d6c9c2cfe10b914e0e46f88bf23a94e062d084ff113d4dfe418882f1182237c250851d0a964df62fd85dd8bba134c2f1537b88ea0c32944c1a125114de60d182c5016d4d764178fbb26ba02ca9bbc4ed0a5d4dd60209306a6e7026c04e827524fd40260249008a6e3143c296536f83ae0b54064536d906e24d2846d08d01714dae027894aa6d31edc2e651978b4e465a9b3c86512014d9625088fd0b910a760fc829ca6c741ac29050a3806a018483e80d121460224230814d063209b44a95361870605029afc835108202d49aec00101a14d6e01e81bf01654d6635085caa6af41c42505355835e4d4e02080b2a6a3125c0208555037e02cc41688311066211c4608fdf23161292945c1670342043409688491f763ee4945534f803a009c2d981cd03362c5c06585df08e210d43d0529b8a2a3fa2804c4f925351e7e1be900902dd1b4e3ab87848d971b2c26a86d28f3b1e743cf84e4a69b118c3f3534b803a00a4133534989de13929a3c497097a204a9a2c75b0f0d44162339104a68701e42898fe8a6831e2c3f3533f80e612d42c8809aa67b139c86450238eb2408a83ac76d20e94cee26488e10a3d4ce6281851f25ea034a99bc68d0d9d4cd638b933389d614aa96cc0a703e616b496c80d0a66300fc997c2cb01694cb600080b2a6571c2428a86f0a6530b44065487d90fa2592993c1b925de21da992c4790fdd4c8e2a49208a5e3181c97853218d024c7e3d786cea63b176c2f1859f0f5e211c48f86b0921b014c486529da53a456298dc29126334c4c317531789be1b3298ac5b30bb54c4e484887aa623137c2ed50238f0e408c242530f80a2074c0655227806e489a8b4c55f0ada482a2bec57d22d14c360e29158a6174c248358876a61300d4983c1b901654c162fd85d8a607206428e53018b66066a97fd1931041482636986cd0f3a482297ec2a705a60d7297dc811106112c632684b08acb1a4434785770aca1d4297cd19311b94bde30181e50a064bcc28e52f59086239a979c8dd1f76453243bc6030a39207e43b8928903320ac473401b8036206440f50ff90e2006c122810b21fd44be01a912ea5e31f442ec52efa0d602ca976c6af25d73ed405a52e9a0d602d2973c5a7113d4b9601e80b4a5c7082c19852e1865e0354853cfbb111118760af80310336187413d8471045e0efc0bb90a6a5bf141c0f780d4a5bb199c1df52db804e027a852c62121494b6642188daa0a3414425152d789b2036c8ac52b98ee24ae2462c4a3118a231c43a882b04864b56007808aa33b03b48ce526185de4982969d1f90be54b463d786d0a59f05840a3489d857e1a0c44e910c9fb73f6c12152cd806204d413352cb850a0d5a964c00d010d4b1e1458aa0a58b014427991a6913b249c44e52c3808e18b425252c18b1212d295fc03b094202242a590c2a57b17ec2ce52bb8772081295cc25920094ade85b847521ad4ad62f9858109694ace28890cea5630bcc06a522b833648ac0cb52a9a55212824a5c51300e612dc4a584b4a55f01cc45d4fd98a123f62956c4f7039a0312955c55523aa4aa647e91b4a54f0f243c3487d90fa0a52952c3b90619499e9338b16909f230c463884f10564a86950812ca547177c2ed876b0f3a1d42950c00d01114a7e0869256a53b11c40cd51d5808a475294dc0f725330b640634ff79fee121294bc1ef0bfe491294ac5b70b6a18f631e864f0ea1442e076910aa52742ec8da52919fbe133a947d1b52472210c480528d84f61934117528b80c2132a944c03700c2489c411882110ba3eec265528783ca4532942c05509e6413a941c27b0c3a08ba886c62d1f910a7603680f122820a7488652818be21b5c423510d82ee44327e4c6831f910ad615082b4a4ff05f40ba83bea4fb169c92b85ff1f7245f293dc1e7128d49e62828846a283038c8a08fe8a4ef0f6c1ca527590a22402939c02f021609941b8812aa4e3025c132526f8ace482a8a0c475228149b6026806d01e23f128dac5ff236949ae0e492698232066a933c1fb24cb13940cd87a907e5498e411882f22ad49860f180e8a4bf12ac2568639236d4976085801702920dc4123425184a200c21c9c64d0725496e142867ea4b3181c245880aa4af079c92ac5ad0309479e30385d8a25f06c48f39226a0ab05ec82a48ed83f644ba46bc8ed11ad494e27891a8a4a3016427891a6a49f436410f524d8b4e07948c88184a49705dc89c5249913621e414a524782f605cc1df5245a472087c921c86b107d412e0bc904aa007012c80152418392412a91fc04d0136027c1528104a47b01f41df52398a0e48e2265c1e50996034291dc10d025948e60f780d0a46f046402592338ade48ca91ac04b246705e40a1523181a23ef4059522f8bc248b60cd922b88e21e82914c0610111483e90780b2a44f059c04452258cc619e2911c4f905be014c06551458d1a4512910d04522bd487e4278832a43b199c25c521b909a217a90cc2bd0169475e27891d6a42f02d452882371435485628381f301a9484e0a087730285) (q (ReplayFast.packedGroup 6 0x1e1c4a6896b0fce1194a6342fb88d20bec19f898085f7138c26e80ad20ca0c3a103c9c70f161ebc27184d7015613741778463040e270437986c90db641dc4b78973112a229c487888705f6179c4bd831d1302267c294927105d210fc17389ab134e0fec4c982310ec21ef41f481ab06fd179e1a2899f0d523dba17dc99706420bea103c0af015a20044dd85e90bce26544dc846b02be081a4b4d4b51355205e81d88928a5322644e394c9138a1e2c05582e905ce0fec215842f046226c44d3845b12f60f0c3b083791126205c4b5896926821eec29486fd1381530e237830aa4e302ac1a594c28a530d34055802d003e02b429480ff1376086410d89931312110c93854e18eaa1e1a1bdc76106f5537e22485d529bb02bc05581df132610046e148b991721eeaa6dc8b512d653443f389a50daa0c3aa6cc75b06f1535e1eb94d58eda4012879c0af015a43caa69c2cb1e2d534636d8797269952d605794b4a99f1e441f454cd88de0fe2a65c5032327464c8ab54c9815e10d47fd54c7840e2652997c041265e41149614faf9f5e091aa2bc5a728ae412405b44e18faa177a09fc4e109ae02bc05581d903be04fc2ec5263806a0184931808aa98b0f643b88257072d530e21c82e8a983188490754bba9760612422c06700d22112a5fc4450bc152f605c8427115f22bc41954bb898e03421a4c4e309ae02ac1ec825305c60bac80283490ee21db436454b98fa61b3aa5bc825010d52d62378ff8a9671f743674fb381f23eca81ec04b207952c619a8fe5016d24be49785f0a8cf519c2f954af9086242aa56c3e1077d48ce02592db2465429e06a90a7066152ae0dc80b6a9530cbc1e583309f173e2c1608e00a94f075ca4254a5839a032aa51c2c1038602daa50c03f2431527e3ed8750a93b0a2c15e8334a9370a2c197549986f61d9c3b085cca7e7018c9f9549780f200c27fac1c51fe9525615d9434a9270a2c0435491a2ea0bcca46548f8a0e4a1aa46d0a7065d52160299484a917180c290548980a60b6c063548783f60464932548585b6032a7e0c1b51f81520e23d8452a1b343648cb54818d021b82a3fc51300f2258425a81e30b0217caa3ec3b9056d51ee1ed8390a89f01e4472944f1266133436f547980e60272a3bc30528eb03b49a150eba1d6172aa39c305268507a603381e901a151c60bc80a0a5ff4bfc044529b860a4a6aa37c1e328db11ec11050f1803a43c2a35c50901a551a6285909ca8cf242c42180d0a8cb142c29654638a06018428f8819011551862d381e5030d14d603685349f6701247d9545f89ee07349ee40cf83ca0884434886710ba3eec06a80cf098e00340c2545d87b20e42a2dc1bb219951661c4825ea8af06bc0c254559fc202daa29c6510c7e1d42a28d36326b5513e28988e511ba24cc46c85f70be2078c2c080e909760bbc32c86e4a89b17f4a25c4ff0a414c5e2699316a8931edc341908ca88f09bc32ec60d0cb907b60f6914ca88b145403c8669096d510e28086fb0a41510638b84eb0a5d50fe2739110a87b140428f543b8d061a2c8e5543984c60984115838b0ea150de27c82e1019150d62408334a1cb012407c850b267e4392a19c5a7034e0612a18c04927fd50be0dd85ff285b16847e5542b836e02e2a14c9210d5d509e01d84bd09414dce86b92b726e5509602084a0a84715ac9e652b58b4223647dd85ff247207bc02f92b4a22b13a488a46b789ea137c35b85e0a843142c302852ca83f1ebc356541d858a02d2498c19f1261506e3058532a833191c36550e589da4392a0bc1b92363172c8d88900a82b047c2a45385a70a02e2a09d049016550462468354a81f1f4c365540d891a0a8c1ae540b837250269c280b6a80f13d497854058796088aa01c3230441500627693dca43b01f490e523d80f648f29ffc4f309554c560e69314a7fb025c1f0817ea7f73f8c41642798b3a16540ab82790cfe0e9404b817ea02708948099080a7f30dd415d8acca7ef06b47f1530380c2140c9818088a7eb05e42ce53f380ca226a9f8c2a704c14fbe0178023028d44a602b912904cd21fe148887f0f0d4fb637c8520a68b0df444a9344a7d714e42ad5345929e4d129f4d06d01654f9e0d98ebea7cb068c9a953e380f24f8628984b4a30f14448c353df8b2212d29eec04901894f6e25e851ca7b31c9433f53d78a021bfc28f53d58a0614729e9c00f047d4f460de80b2a79f0b1c05c53cd89de12a29e5c1d502894f263ac8786883b13dc0eb80ca882f28bc28c8a2c8817105c20e840b16792b3e56793c7159a0ff456853c7959e10042038b1e964f0b3459353c580c24bfc045420386d20dbc1014b258cc61bc41858b1d80f212da567cacf163a104c59253c385823ffc7a753c19ee237ca596c7cd10152c9e1638f1a96474f045968b2307fa2c9a9e0d3c1164a102458f53c18806105458e53ab82764eaa9dfc4bd007602229dec04101694eee28180d2a33f0da41b7919ea7731f542ee4fe39f723eec2838fe2a76f218447153b5905e237c28f53b38e0e4cda9d8c6372259483e020920ea75f19a425d53ad80ba00c29d5c773072d3c7e16682cb1e3d3dc69d58f71058e3c9a9d5c2c1057a3cba9d4c2bb1bb54e9e3c593410f7a243c4b753a58a0603529d1c5030a3d4e86838851ea54f1d6c953539f902e25a29cec04120a6) (ReplayFast.packedGroup 6 0x1bd40b0849f247e4d5463745e3a6e2140c2f181b1210220b4419882f0c0207bc7dd886b11be148406a82210df20bbc23d832325e632ca2f1c5030bc6067c0e79353105a20cc4178fbb10d6237c30081ef0a42035411086f905de11ec1918c4725e70b5c97945e38fba13d40d890e30a96181c2f154efa6e23252a76d4eb1919438e020836706c2438c9a954eba6e2539c64a54e981fa14baa73c71729cb142c88a54e38fba4742a6fc6fd0dc1486690c82bd29bb20d443a92caa9b72034a64c06116f5531e15680a0a96b16842f954678d061a9c370545981fa3f4a9b8d3711942142424b80a70b425162408c0a706ce0d944085459a6ea17fc0f7882d1f762364423942d81aa1b742fb5425905a23642fb54218db617da820c5a10bfa1b6436e944d208217daa00c49f23692046408883d1fb14ede16592ca814705e4051538381fa3f429b8c0a71176125c02f81b925f54d860bd93609f8b01347e25245858249129aac2c7048d4c5602f88ba831306bc9aa90490311412e025904a83130d9c1b18188a5f70d9c1b2804125f64d4a817d02f0dd9187625a804b015e04642d9861d162d4bce1598354a55701041b3836126b6155495552d180ae5162910c04124424d6a965c36506c200fc12352ab837e438e8718830926350944989352a53f0d9c1b08555026149e630185c887e301541f8527786ce0d84938c167025542c60e490b0a4cf13cc864508b86ca0d84845521fa43e04aa922c36306c206dc2408422a4774e0c43b523389d218149b8510d857e4432917c4f50fba08048e8c5b3039e17828e2c1b52555449617080c6a1e717fc843c5a1270d3f1607e8fc4a0ef13a4a10452f89d61c7c29750758ce614ba832c0f321be4dec29a504fa08a459a81fd27f013d40d60bc9232a067522c83594aaa053013c7e850238a1612d280fc6f5202f4edc4d5495192a222a27fdc0f928013f6e22d85f69b873ea41ae49c789fe21da4e2c54b27391bd627f86f491d70dfc47549c380c248e24e0c5a10b9526ee3d083f30d221b3a4afc81b12be1ef24dcd2a5040126de0109266936313dc0e981190b6648bc98649ab83424a7a4d3c1c502324afa4d2c5cb0d024b42428c603097a00ec2aa8167036a421c41588512541267e0d0923a932f234c4898632932b142c2974993810e003c121488d90e622324c4c5010df6147a4c0c2ef259525ee2c684b292df1884254496980b24712487c645284522d627888b4916f16842e648b58c8a12b2455c4f10c8a12a2453c507256922660b38a90910f13c48e847fb809e12aa3fcc4ef209d1fc628192f310ed1e5e45e88c711823eec41588e101a6022c190851e87eb13dc98a419383260fd23c5cfdb09451bd6300851c8ddf07bc28385ff0b42519a2f7c50310ed17a628380d08bcf014406545c58e4a14ca294c5a124f1137603680f12535135e0f7924488b7117c3cb83e711561f9a21bc6f509b61bba20dc4f9019510062fe939311ee50b21f4c11903290dfe03e916c869306fc0de8d7885f7441c6e1420b8ee604ec93b42078eae0f4c3c3413f815e04fc4e2820b07f63fec4d582fb133e0ffc103434187aa4f2217dc2fb040f081c4d8431b87a61e2217dc13f138a082c1fd80af1ff626ac1fe89a70802264c83a898905f6086c4dd42fb815e04fc4e2820b07f63fec4d5840129be264a105c20713620bec10589c711320c6a105c13f138a0bec3e18207136202bc1a089ab086e0fe44c98471041626521a0c797040e26c422d82fb207e0dfa18dc9ab07d20dfa17dc13f138a106c17d89c70fe61fc41a442fb8836081c4d880af027e27147fd89ab08ae02b43cb831b13820d04a6d82fa86830c6c4e0841b040e26c4057813f138a3fec4d580ab0652267c17487d129b90c6e057813f138a3fec4d587970836081c4d88457015a407c4cf84d706820c6c45a89a512d60c3c36a87e689af3d1c20dc20713620c5c17d83e9916e25441f4440f8f2e0f9a1f4c9c3079e1e221a4d03313010d061a089bb06360d244d2437f88ae0d044dd837f027e271410c834913262694224831b133d0dfe09f89c508ae23541a089a71376111c10c899285f702bc09f89c51ff626ac22b837f0909081e09f89c50ffe1fd481489bb138e17a44ca413f93861d5409f83e9224a259209fc7af040e0bec4d887fb113226ac1fd8409081e269c09f899287d3081c17d89b113861d543fc89c10ff626ec44c89ab0f2202bc05587bd0f7616ec2e286a91326267c21f81de85f70bec4dd83e9043626221f4c2fb1376081c05780ad0426405c4ca43498436084c4c490f313290bee10388991356115c201837f07d20d02103c20713620bec4d2834907f6100c4b44349840e1ebc40382fb134a271c10389b108b61e2c056837f205226541a088b512d61f9c36a85ef061e26e418b858d136e408c4e1434186fe182c05580ad08350bee4e382071362116c05580ad05f60d041a4860b06fe0fa420dc485062e04144c043e9916e2544a7089c286ff0f3c4e1434188320d044cf4349840e1ebc403434187f610541a489a685f70bec3aa89c285f7265c10389b1063e0f2c4e189c7040e26c422d87af015e02ac3c3880712b2181c807848507f6106c0ef8992840f0bec10389a485f7271c3c580af015a40d4234899705f60d044e1830f06161d541e986d50772)))) (q (q (ReplayFast.packedGroup 6 0x529c6568f5506c60d840209486a94f4eb466454878582070ca5e5461815a42c40e49486999301046648cb3248b0b0492288af01694eb69ba81b90c0620cc7ef89c081bb0374a535319a6c602ca06ec71901b931461c08260986704640ce4b6389a2136c3684b618ee24012425c55f0bc1150e3c1815f077d0a76226818d08a5060e3c0867681bb0374619831707360e74397873506c61a64a3082310c8e0a9c365835706021e845148a1714be4c6447740dd9866037432392fd054e1b2c21e826081bb30cc056829d06be127405880a501ba13d43ee887d0d96136c26f86910d1e1884321884b00be3fa407182fd03c608bc0c18b610bc21d442b3854327590376619829d092e029406e8b6325f6017c07184db0a1e532206ecc3301ba037e248835881bb037406f8c330fa6124436594d906b930ce07a829d1866191c36594b30fa232346288ca0a967191c36582a7060a145434686f30fea0d52619cc3328c3320c0db946118b131462808b7b097a4c2c64a4c33a9660294a6d8c3309ea1f7443e86cb09b6137c31080e900be212a619c497014a2d8c97d805f01d2134426d94b896c70d7c6198c51037216dc98b85b516c640da0c1c36706c601040cf81cf016620b47dc81831885536e06b80db29661f4c24886cb06aa536633784b6a6571a34331932aa96703d414e830101b20cfca6484df0d221f4c36586212966067c0d88c33089e0fe48588c14a967483ca598c8ca99352e426984f5186632343e986cb0c42483ca59c4bd16f530ce628819f037206c48ac8c32a37706dc0dc8cc898a306e40d18c5097e712341ae4bdd8a1e510214ec719048a0a74a648245053a52cc5f981b728c10a7638c94b3053a03c427a807f062e0e6c1ce836306c253b41598bdd06ae0d74348830107e6285c52682952376220c5318a6512b25382a59c7192965535e0a99140a9670914a598beaa99353b45f254b381e20acca24c49106b90a7638c94a7192a0a74a59944909b62f7636780f106c60d8415991ab06ae0d7418091bb0f42293214ed4b3192a1c6414e8bdca557128c83889c697bb09149558bdd092e029415981b925f610b602f9002853b03c49558189056610b436784db053952ce2688c952892529e1228beaa8c30104059883511620d8c1b082c725e6109ca2bc6210f5e1b2aa24d2ab03120a72a15c38904c10a76078806d01c63fa423a835f18862d8414e8c14a08341aca45442d86c60d841ae842d087a2932264c4c920811e2e023878aa7ff0b34a24479f878e1e7a96cc50725b1132e0d084caa49b069c926515b8152456a823c503208d4f1e0d79456a69f13dc9a7440b88164f1a93ec1a724f925b637e896ca12b029484a529f808a4a7a93bc03724ed422e01c908aa7a3069ca3047578eae1e1a9e1c03528554a2e01b928aa72b0b349ca53af87f64f0a78fc2c51e3d3ffe1628ffea26b0b3489a52fd8e324bf2995c305265546ae16991aaa3cb125c8f2411586ce0452450c49b1141184e24d8612a2bf01148af512589f244929d5c3c929b14dc628893aea6df13dc9b7510b8a2a442a8d3c059234d44de89b84a2a61f13dc98752f189ee529a29ac0f30a6946ee21e94d6902301549ff47b987b64eaa2f1c4db0d9d09160208497014e0d9c1b2824529b6204412287b9014e1c642f1862129de13d43ee86cf09be532442545e38e321ee49b886cb0fba3252122c7b90082125c053836506c20914a7784f50fba178c8dd82b905ba02d441a882d10ea24cc7dd92af1942142463f8c5905e6035438a823f0d920a143408679108e196490cc5ed0dcd46ee12288118bc61ee4a7787dd09ea010424b86cb23761b4437c87171942136c34084df0a12204402f84b70cb231fc64682f30dc224b4499882f11ca4d4c290819f0bf6177a408c81118fd178e310864718b231bc63f4245814e486426a84df29de1ee43ee871905ae1b2c310884b00be136c1af8b610bc6310c25b8245039e1872425c041092e0d9c1b2880d25f622f40cf884b0949486638c87b905ae21f4a774c6f80824862630d4f30a3d21f627a94b28bc70d9c1b181a30bc51ee66418041092e029c1b3836510fa0b0405a882d101a1ee4a64487da7a231fa3dcc07318de1ee415692f08f7301fc9e88c830d324dc4a7c8041016a20d4458887507361ccc1ce872f06c60d941b081b7248a109c630823f10fa1ee2a7cc2c718b153de0398fc4a9e741c425153d18082125c053836706ca4f44a7994db8572536aa79d3d1190653bc38c94f318b2191ca7ac7d10d9553ce0208497014e0d9c1b282c729b702d4a6d882ca9e3142ca7453d1a7a253b615994eb8e325376323867ea7a30acc62c871919064bcc9aac6210cfd4bce02082c729ba02d2978d0030489438e2758719056603f4a20835d0a66136c3ff86cea093072491b4ca582a60812637cc47035a320a623d3fb26a5178e0f293532092060a122cc15036203349b88c1529d653b42f18c4700e60104058836706c24d4c8718831109a04ac0b0923f26a620bc46f854b048a127c37a4245a6a620bc46f883310d620b47dd883510ea140c020836506c218040f7852101aa088437c82ef08f60c8c6378245048e0a1415c82c706aa3292637c4f5187e16cc9784c4780e60104058836706ca0d8466493d1037a20d4418882f21c621d442688df0256) (q (ReplayFast.packedGroup 6 0x542e16d92d084d30a6c1345503a916456c46e54fd8a9605842cc54db839a16cc2f051bf8d0626a280ec62f11b9405e80b944a924753f4a81950912463d9a42dc16713560684086885a9393079c2d685f2911303a41778888935302a42d691bf1355266619a90591115248e7a5951d055e144c03c84b70cce198425a85810b0a359449187338e66079c77147338a0a1a0c24b873305860afc78b8ee31eaa02a497892d31ec91cce28286830dfa125c77180a90b5a18bc96988db099e247c7b28865120e1ac439985f30f5e3a842fd950a9247141434186fd0cb2005407482ef061a1b84237892d29b6545485d8ea11eca21ce0da9516802b141434186fd092e02b40f188ed002a0ae416182bf1eaa3c5c978838105563d9413092d30cda26a44cc901d139100560f1803b0a0a1a0c24b951f1e2e0a2c316910d124621cc121801525a654047b2551f83c6141434186fd2a023d942d085ff0be6241485d9059285e1ac47aa87af05b60e04247829caa3b0abc7b4551b823207140a1550189ee07342d99500aa3304640e38fb6aa2f15548da5515839a544e2d98198aa2316342f052d38b4217fc969550f89ee0734a86c6072979542e2b781d30bb954262898079096e199c157810926f5540ea7e95028c5f02a431755038a264dcc6f254fda9fa540aa83c60707e9541631682bf0d5d540e25e851300f212dc33382af26f604246af84bd1ad2144c03c84b70cc20abc2898079096e196425a8d6b0b02161434187010a02144c05686012896239446e893311b21b84177905703c617cc2cf85ad0b4235046b384f7039a540630392a309c94dee4b0937b268553f62899373055e53f46ef8de90e02512c46f8deb29ff416488654fd8a264dcc6ef851326e637a428993731b9e144c03c84b70cce1964157804d055a027c3809373217153ee0e785dca17337ac27f868302f205f4a258dad11be239442e893313561b846df82ef217153e62358494a9df11c40c88200a6e701b4075804926e55386490944aa9b707141f44ad58b222b52599cb370b1a2ccaa14d429289523e60dd85ff285e23e4866488986621b844818888a17323b485c54d9a97a53263e6912ca97b177c2ee856d225952ce0db8220a8c316cca30526b8b6649aaa00c0ad00da013484753e19e0e26ac7614e858602039c235835884bb06c40d181b91d09094612e8250a75b0984815835ca3e300848f8538d9d4247147b2511b93563502883c0b1220e446a979c2c71e2d30ce0f08c3303bd4ba62d381af0b954b2e26984df0d9d01de03b9140a48b1e043c1807909751ade27a86cb0d6e1b428fec0b9208a12828ddcf1d058e3d6a827c2d71fa71f743654fd1a09e4752641c04118ff4ba428f4c5189ea1f74a598bea98871e0425d4beb85ae21f25bbc4f523f922be28982ef0db622ba48bc1b9236922be03c84b5271a415a440c4f50d92137c2ec45e389a2178a407d4f30de91cd669c89ab1a8d1cce4d58ee28e5f13fc317c5ad108d148e0b082850119109e0b39227001a04aa1cfc71928310e761518c50830f16b40f38186873701b4078804b1fa10d9e2e585cf098e127c28e436586d20dac228436386de0dac0cd42458a023a9a0c4c0e303f24502035c24517d603741b182b9008202d441a887500d61ccc15c818880d701ac1b1850f18fe03d438f913086c722bc399804101ba0ae405a8835116222bc1b1836119060d9c3d78427035a323403583650b66310a1b3c8af18fe320c64680dd05a60ae402080b5106a21d403584f518b20d9496584df0c421c64364436581ba0ae402080b5106a21d44078c5925961a641b083650e6a1cbc1ce839b073e091424b80a506ce20b4406862f093e152c41788df116201ac27a80ad06c6148c3d786bd084e22040cf851d0bf6176a291c0dd0572010405a883510ea203c62c92cb105e237c24b80a506ca0d9c416880d048a0e7c1cd839d0e5e1cd41b086990a4618ba440c4fd09c9148e2a584f50bb217ec291480f85a631fa291c621093e147429185010df21b243468ca08c5f010405a8831118220d443a9427094a203c4408917052a08fc31748af80d61f7406e84f50572010405a882d1f720d9c4578c4312cb068c92b48af8082125c052836506ce02d4416880d00be16cc0e791d10bbe16349f0406b915e1ccc457804101ba0ae405a883510ea01ac0c4c2dd17ba0622457c06b18fe207628780f50a5d062662c908b16f501ae03581890e6722bc6414189992a037415c82450d32323402080b5105e237c7e98041016a125c052836506ce20b440683fb073e1ccc1ce872f275a20744b287ba80d7062463f9245048a037415c8041016a325424b80a506ca0d9c416880d105e237c4198fdf05a6320c64691bb00d62ddc7e9c4bd138d2dde5bb92f32802271a035d1bb00be02b41cf839b073a1cbc058807f01e201ac3c389f703c204640258fd3006101ae035894ca48b037416b8c7e915f010492240dd848a03745f54423817222bc21140dd81ba13ac287871b0c1614aa656c119038e32b28f6c119195b015c1c4814897bb03cc5ee4c6f8b6e47b206eccad0c4231bc06e41899886062464a54b389be177a06ec0dd18fd31be637864718b1512e300944a995b1c5465654a7894241c4291548789a6137c3684cc991be5132656c0dd0d961ebca0794f51992) (ReplayFast.packedGroup 6 0x3db2093c8df11ca237447088e72176416445f8891126620944379575024e01e42898307024e1a0c280870100a6125c147899d0c06545cab48edf038a046495f800b0a5126763808f57090254ec177905703c6014c03c80ad211e144c300862f096e088c77286610cce058408c9526860f1a0c01d88bf09461884a13854b0e020b6cab285010076125c75184b70a521964005899d0dc20c64045428f8e023a74ab98ea2824f00ec2518623284e1d8c24b885102ce489c2a8808d0016018c032828f2726325464c8601024e16ac18355758076237c45f84a30c42509c2a595752af2416485d87011eda55cc7ad5579aaca3a9aabac8511ed9555e37a82af1d6e1e7c01d88df117e128c31094270a96239c43788e1104a023c82c88dd0e02125caba95570d0655e49788e9d0c0e0fd430095391cf9555e9788ea72a5a3ba4aab8f5aaaeb4bc427b870100a6059c913800b2af61a0c9c9859f2afa0ae435887af0bc2067c05f957504524deaabec167011a0a1402980cb04c2067c1b88426aaf73d6c24081b30c020892abcd30f03a60ae435887af0c0e1772ab9c6032ad155c62c089c8aadf1204a9d81b32a52087275bc79f1d6e1bd4ab9956f11be22fca13854b11ce21bc0298ea51eb212043008f6b2a7206ecab88ee6aaef3e4c7668fa509021804a9c81bb2ae23c3aab7d5732add541e0d392569d6f1bd43cf88df117e509c2a588e710de2174a8392f10c023adc4d88f592a723b9aa83c9ab2a0e3b9aabac167084e02341b8828504c93ade75b95390c0e0fd4743557390a23daaa99d53328b555c60e2811921860892ab7c8df117e509c01d84a30c42152cab28ea4a99315bc30394c8aadb1f342ec55578c0254e2a64c5dd2992176aaa8c0532aa14fae05495568f3f1e7c6b490b91a9d446e3038b3691af0f6415b48ad8a72235c9f5479f9ad20abc37a84ff2236237c3cf8003115955ae34186b0915b55b424b93811acd1e7e11888df2236239c43788bf115a128425187632ad6359c301923b1ac20b0c240879eaad7128c31084a10a96559469891d51acd446e27f88df20b21c0424b911b00060114ab582c32ada1ac444f87af0b3e34c42b79566a23713dc46f88bf20b2237438084970942152c88d956b058655b46b58d310d62074c4d887af0bc235042cf80a92725446e46f88bf0942152c27b885d20b21c04ab582c32ada1ac43d7911b23cd55b63418d6aaad74bc46b0556985861edc8b2c1bb22c91e7e3db945b03760894214814d0f3d446e2d9911aaacf13dc0e985e0aacb014c16d81d1071205240178266824b04944065269838a49a29b9d3731bbd42e638090b8aac71f941835373855e37a4491937305de1c046f585010d064f5c47289330dc2558632c8b1d8a262c72aadc51326f609fc25b555981521cba9b9cb83226f04249a14b83a48a2e0c7a58b8312465564aad93732aaa3da437e8683226e3c5aaafc0eb2abb01b481e53738a2a012403680ad211e4dca37bc7e10ded47e605491f8aa7b05dca9e51f98b5a47e44e4555b97063792813c04d204d55665c18e0719da03ac024894aaaaf169c9c952a5876a4a92200c5a10801555615690d4a26f011c31682bf226d554e1b4836d04c940767948ed10a361a0c80e555185b65522aa7c6831ea1552e075954aaa9b0014a19554b809213dc9ee80c703ae0b92855c51f21560cbaaa4c1d10185551e42e943282e3012c0b881170285049e23e81f10442049c11142a985520a641df55458c0e1672aa1c57b0ea155060e3819aaa7f1f84402553d870a3edaa9dc2c321f553be0ac94eeaa73079ca705537836643325c1c06d015a2e0c0758049211e252a5c1cb831bd14cee47690b0a1733f74023862d057e230499d913697074abc85c892317063f746e750b98a2650049b990b8a5bb24ac96e84b6a17342e46ef451b89fe180428d553588de0c3285cd0b91bd154ce198952983c645ba9e5c389279553860d290cc91d702b40e490b1023205240fc81fb11d542e6a00804d0a2601b425b86590e024abc15686672172027aa5fd4bf20ae11ac23c8806a97f11dc23488069247248c922c5132489477e0d3803b02ce04348ef510f8586443a92ed10d1ed1463e2d085ff0b8d32be0d0918e98d7169ca944b83918223845c18df517731beca254b8391822384552c7012895248e24e80ad12460ec41d183af0e7e1d345c18ced178e32bc5dc8b9100f2423c029805118d6195c15b8c2d02fe0a2c316816715492ee6056806d0092423a5c1c0ad097a2ee45cf8b8316ca1c041578079174a423c029944b16f253fc46f4bb980da02b4a00908f00922f4c5dc8bb10e020abc31682bf17ae53847e4499390ba21c492e925690bf059c4d5886310be21d44128992936343d40e284f70b664c3ca5f89b09333266435a553185b60e240e88450aa5f0e242265525838a046402982db07125214061814109a605ec98680d72a4954b62b792f1136154ae47b88fb0a522134009812caa53069c2e45527838a014c9098fb702860e142b188ed0ea216dc986550faa1e181c3e087cd20620fd2a92c11900a602b42698031261a08a447654a589ee5292a91c1d71ea9548679f8ed5237e3a4a44ec4971139547e0b0859c8ccb0a84332867caa3b073c30393b8a2fb16842ff81b50aaa45f2a8bc0a90b4e522ca8ad39311b9))) (q (ReplayFast.packedGroup 6 0x5e47c98fbf905e3dca7c9d0811d353dce46f86f4998732cc30ed2ef0de9146e00a80410c3a1c04a0e882f11be146a30ec01500820abc30e86f90dfe13fc300880f20de188415e867f055a3d1230ec0150a2601b425b92450082146c46f882f294202cc0cf8cc318ee42049ba81a31d2e3d0430e8ed89987005428d88df105e01b48138179189d32fe31088129967067c0d181b103723bcc75792371f05313e8408ea4987f01347df4b83857a3c6a4ced34304fe4dea374c5050c5d19de37486eb0ced06ae0d59367232d248e34186e0918747249a148938a96509a444c1e312c1218e2c0908890531bfc7b741ab8b4e15540d585c8904f01e4aad93428fcb0e0c1f147338a2612da22ec68928750d7e3ea880a824f11a4186401592462e0c093835f002a3d2a1becff10d6509e63418528822f079c65940159aca3d9c61f80151aca3d9c08b8f5504f2208c41390bb10d60df4a178f6486fb00ec45f84a10a9621747aa848100a2074ca968ee303ce06947b9925684f335947b38015022e3d5424082c3007609e41be8f65285e06ec3db92a911fe152c458842906e243d477144258bfe50bc0dd901086fb3d540f388f91ec909e67aa82c300a200ec2b781d32a5a3b8c24081e70b5a069483f8161028a050c1b8810b030a218c7dc88b110ce10a486687af26f9045e028803b03a24bc43f28cc3290a230c463805f001a21ac7ef882b212223ac2a58279022e4914a92411791d6152c0e8948500a2424426882db07124bc46278f070bfe463c3d7953108a6119c23d848f06fa05847db899d022e53bc1df827501d10df60e8948509a20234111828503c6542c0748229055e0c3213cd27d1ec900566b28f671f263d542408f6700761ccc00a88231052209c85d88bf112221aca1784a10946339c761854b0c42059c0d98225043a17ec0f1956f12c21be413c401589023d9c161878b007600546158c2f1d8617fca1781bb0f6e23fc48092a9116221bc2a98429084a516c112845d03d605b41be889327e6432c44d401589023d9c1618167238a06cc9138ceb19ce3adc02f8cbf0a260abc7d084b5096e1a0c00a47339eaa3d9c01d88891046209c42e88bf10d612842a58ea10902059c0d989ab044a17ec1fa80790e6522267b38ffd1d41005637e85050b02161432c86610cce0054444507f83ce022410e800d10d2217492b4ffd9eaa120401d81670366489c75b805f0e66181c1fa854b09423ff495047338a260abc785873309693e4e3c58f1725e24e327b9c21d0216430a775c16102893ade0f390db1355330e01d87e52296022c044828502c2267265fce83109e3c1a659c1a5043930fe3c58f16933b07441c4950b005e3eda3c5c03b1fba18b415f828b118e1e2c41592d4909f00ec0b391d50aaa06d442748eb87120744029814502920584017808d050a542a3f2c4a3094218842a595648f3f47547fe91de8e67160439947378ade4f2a1c2c05711d50d7e6f281279706248c9b984ff024e1e7c1af8c3f0de90d7e093879f055e014c6af803b092e02b437a88df11ca237447088e706be42ec45f8933104a21bca1384a30a9618844ce87370fca3a6cab28119038a43d495f919f070a002c9c9859f261a066c0fd83f30e820dfc47647e58d063adcab287e527d650bc77547e58c5e3bc239bc6830df600ec25186230c52509c24b885102ce15449138cb3196a023403c85130016018c0328601096e4e4c32c85ab0dbe1cdc3f285ed280a228a4cecf8510a250bc75895651ee50d7e3cf8127055e357c01d8053092e237c46e88e120b2023c45f8825284e128c2a58621197e1bec341835f198626721afc4f7039a16cc065835f0bc1267634186fb20b23adc4ce859f272602a476e4eb78c5e39fa661c6830df613dcabe92270572002c35893930f5e167c8f34cbf91ba236403c85130c0232fc66184b5096e160433089c92a1e3bd261fc8df117e3f74788479f824e3d3a0a5c1e70b5a17da093d2450f3e049c0a58c3f0e0242e403c8eb727ae41fc45d8f429d6f42e438088e511ba24cc46c8eb70c063e4c28086830a2601e425a84b70b02196437082ef20ae42260f194b49f2701e445d8f1c9d6f42e478c4c3f8dea237c47288dd11c2239c45f889111b22094437942700f23c6c145808d02c2059c75b86ff1f26152c03c8051187e0fec45d95769f2722ec7664eb782ce058445f828b284e525461fc51300f2152c27f86011d4a01447ac81d1096a050c2c0811913923b9a0a5c14b0de92676987956706bf0ae4844414b824e052c46e88df20b222fc472893311c22094473886f133a1e7c01d84a30c46509c3b188d92172144c03c854b0e0216ec05688bb096a12dc2c085850cb2198475b85010d061b7c370877905de415c0f1860113921f8c2f9853b0ab623a440d835f2a0230fa75bce99136213fc30089c91db526763cf94270a9642e424b8167244e0234005851300f21c0427b88bb096e196478e85010d064e4c370859f05de0c6418f90570d62078c3d793050445052e093879f02961bd2183c28b2035052e01d88df11c221c445f8825284e152c1838f1b051602340458161001e3a9498781d30572052a183c51300f2238441288df10ba02b40b3808d051631dc25a84b70b0a19844d595011db10a3e45d8f92824f1e7c75b8701055e555c09393d720fe) (q (ReplayFast.packedGroup 6 0x33404482a700823efc8408ea72aa61976310880e822b0d4c157811485f312441aa4115862e0d4c066808912863c72044c041014a125c280951513124c2c46f88e511ba238441788bf126620948ab9081094612840d186290a76022403282f9205a156a044c08b011205942ad88e9205a045417c826b10190be637d85010d06246c442865d12461b7c23182f886a70d4c6b28353016204044ae8e4d0d36564e030950ba15e504e41691fb9f7648e234dc94305720b347aa94d3054e0d5c3878061008232346488f69225e142475090a32aa622fc8fd435392ba02c4080869b2a160d4c810c5030c0241ba1a9c943062e010415c8d4f054e0d5c1a986f92746237c45f84a30c4218a4355956504c240ac5258a2304da4084545469b8082029424b950b0a060184a099347215e54c4837882d106e1a6c7dd88db0bca0342a09c2b92a16257405881010082504c15383570df2564610493a2a8270b34a8589430e46504c2488f128413140c46f88dd11c220bc7dd882522ae45341049228aa17257405881012a16563e020958d9f7e02d2a85c2b9294e0a9c391835692bb25746b2895d0e4602c408080412a160184ac690af102620c4310882524b6022aac6c0b1020225744a18be91e2d542e391950b054e54045f4c2b9059a56142488f5492bb1c8c058810112ba250c6a782a72a02250c6a782b9059a56142488d6092bb1c8c17780b1020225745f482a714e619f437d86631ca52fa64a182ef12ba1c8c5f38be914e61fb437d8e44a0a3054c0bf495d8082140c828895d0169562e0d8920eaacb0b34ab255898bae1f7aac3c74b0fdd5616153872306b921fe1e9887eab070b2c78e5045a2ce41148af51ff8d0647faac0c62d0d5d4bae97586b4aaff141c423557d859e0d52abdc6570cf555e61ba8ec6aaef01cc25c47db8f921f6c89687510abe16148a18549004e12d2abac95301654bfe03092feaae71dfc21b556f8b42171aa8ac0a52a2a2622851c8231076428aab3c5fb27a95596aa98d60aab7554c7245557a15e445c9145553859e50aa908c621242155163bf8808aa63140c63f49538a12018441688311f76209406880d312a60222975c04125d5542e4a18e3e86ff0dfc1df47ed8e461444331950b242a1fb47d4552d8d061bec35855278d061bec35755259286353aa8cc8091016545e3cd84770fdd542e39193caaa1331bc0ce5357a6ae147aa80d35510254ffe0e193fea9f74ee43b4867ea94f0b2c71b546d905e237c4e3543b8c961db4130541380c20ae4020905105de0d54142946301161a9c8bf505180c20104281933920fa1a9c82854058e460a9c9e5c6630cf91fb618187ed086d4ee633f867d0c2a195a4a9c14d08c20bd44a953a18c424e3639182a70cfd4df631686b28aeb05ec2ba859ca06315b4818460989d2182482651fd808217642ef854b033e47f29b9c72122614da6390941aa6cf1de43bd86dea61b16cc0e785dea60b1c8433f52ef8c16167296ac3892a314afe390860b0a450e3e1c785750ee94406274860522014376274860921b94aa637d850127414a0628289c8a4bb17fc4e051c98faa53ea8c7c28506e209828b7c1d52771146e0bc9026802b146c00a8f4aa2db1ba474150118dd23b8a457c5550b424da200ac015115e4042861c56f2a8904960928088a0ab015c82a48af8a36005402082af115e507441a90c322d9452e4769056a187144c03684b5002a146c457918f0b2205e40be81610082507441a8933124e0b1425b8667055e1964922804d055a500481f914b0d061bf42828fc90dc2430c8b7514b808250744198fdf106221344168fb90cce491476389ab10e63c2c7d088ed0b66415c237847708d206748a5866d1011463e020941d106a01b4157902722db3c5c493925c92cb068ca098964a29706c493950f5845600c2861c179002a146c86181b11d41430e036801500825074419886b03c605840ba8179106221344168fb90a3602b410f821d0bf617fc23d84811eaa43d40fd90c31d4143d610093e108f21f5440350db86d2051a861c621009a0ab4aa982ad009a0584310867b24e61e048b6927e9f270e041df4cb38d1616ac4234c4f8b660672457cf670a37146c25e8c4f1abe005462782af092e01044578cb3105e237c30094431ea132ce02080b5198601b481381791f2522be289806d096e196425a8581014a3e1c2808601196602cc41a882d106620bc49988d910d6237ca2586f9115e430c94050cb8dae17c2861c4cd0b421b9c7c187e10bda181ca3688089f874e3c2e54c4f8a3612f462786ff0e023f0c1578d909f87313c37f87011ede144c0368fc2a1230e041f14fe79fce5072491c5011245313e00a8041189e4224a0e4f1b8f5e52fa39bc1790e6d313e00a851b097a02c41578c4f021236449a180790a2612dc28082ef0cb21804a2588e511ba24cc46c86e1099a51fa627c01500da424415e8f1b204e512c0bc88df105e313a848c015008202d4844c82f20ff237ca25501d82f215bc2ce45238b3a148c33f451b802a146c808c0b12a113ff615788269fe30f5c1df4cc385963c4228dc0150082146c6618943055e3fc437c86fb1e520ab49aa880e9fe3005428d804119860abc4a180a5092e3fc479485010d06180437a901d20de529c46f8f1f0a964e04a8e8f249fe3005428d806d204e) (ReplayFast.packedGroup 6 0x2602a92d3a30df22602a8ac7dd09ea1b42a6bc4910fa6202a4c0d397130241f279ec5cb07ca1ebc2274c759e7a140c63c8c752146356aa33c23924c550f638c891ca57f0224728518f8c420ae48c7524b80823174aba495398f231d44a98d5aa38f3eec83e518f9ca21c64a074c739ab231cc8514fd3835e38ca65fc7191fa50e2e025809d24960282044c08905664afc026838b01fa1c949c1855b00e201bc40982b9197e4f62409cc5f09160d721c5c089257e49b4409804107164d1c7aa82cd017220c4460918f0945204e409943d07160b3474e91c71c915166a178f06a87b022495f80730a350bfe1df82ff06b611b437954398e4650369aa84a2a76b0bac1ab537380e6400a9a3c1b71ea94afe95f88139026463e310921f01110bfe17f918ea1b70dbc86d52bfa26a0e2e044838b1026188490f5237859e306a90fc2b30d3544ee0f18194a1bf071c8ac44dd85de19721c5c4dd011249b41c54c5f86d20db412f4c1b8922561226ec08907160b2c15c8c5f18b6137428790df00da03c439282b306ba028424694d689bb0b2c044838b09ba3c740788f170df650f446f882f21025574745439d8e4e506a1c5c2b901120e2c1ce82a5009a03f4392945927060d74a06825f00e201bc2438369077e156e3c0867c873b02241c580fd0d32127439282b329f60e7221dc0fd01450e7653986a914ed0e2e21d921f01120a9402682b9008248dc1ce8c93191e3a840d891e52102483c7b288310c422134878826304c247c4813822904560dc41c58161207e44b4095810d1dc6073c1f6819a873b010489d819f0362068c0dc8c1b182e3a8c73e839d0946230447093a327aa1be42fd835f89220d7a1cec5b301120a9402682b900821884353839d04c647c42ad93a30452066c238854311be0fbc45f94390942152c2a4523781120a9415c8e151c9a06c4840920f105e188435388df21e250f445d8e52a43f10ec04482a505724b44014851aa31f0c0c1df443b887602248c782cb1e2e3a2c8e3c1b12275463e1658e3f1c2606c4840920f105e1a9c46f943d1fe144ee02080b3241e20bc35388df274510ee165843b1c6e3c5c78c91318bde41ac9ba443b81120b2c0ea843b034648dc767443b85960104059920f105e1a9c46f843b1fe24e8ca694ff1a55e391221dc041016620bc46f920f0d4e50f4a69437381ea1c94287913081130dcc7f88089054e10ec409511d837206c469d50119a4e3f4468b4aef836e06e46bc46ab8e4a539221dc62126090dce8088ff10c460a9c88e82b901121c947f882a706aa0b343118d6106e6483c31086a70d56098421e843b15dd40467f8862305de0a9c808911d9ace47940dc8d312276483a808c6231fe20a9c0448725059a358415c804106e602cc90788350c4224cc878911d117635aa1b9cb7d1702067c0d181b11a8234c4656926b06e6404289dc6212ac94476310911509fa44eca334ff18c465492742cfa90cfd31660dc81b11d29188e044862312bb010405a8831104a4e742a588130c424afa498c3691fe1188e0448931059a0ae40588725054e188c07a850f06ae0d7417e895d241e188435390f1030609844fa80e306d20f5c21d88ed26e6077a4aec2a70e4a03d41ab82fd0a1e3a140d181b90362257474e8c1b182e39f4a0691c703112576287895d1dbe3d5c274946092bb0a9c39280f506ae0bf42878e8525a25034014836d01c6150c25a4623854e0b3415c804118b202cc907882d106218847dd8825109a188c4ae89c31c29257615c920f0c4243c416683172ab6554c4ae88bb1eb5316615c8041033e068c0dc81b118b2385474e8e7d1d46018480891018c42128c8fd88bca02313a42d982a704c247c40cd8431223931660dc81a3033e0a9c62c8fb71dbe3d5c85885b324d611c43d091009f6f0104aa9838925a2188401784a31f6e231c0b0882b245131661538bef17da39247138e4f2ab649ac1b991ec926302244a1893101ea1c9462c920f0d4e29ca62cc50f037244c478c493192860c5c020872518b2317471b893124c6483caba82850c42489478e493198ba316428390a3105e06e478c81a31d9e13a42d98c5d18b2428c45f860512612576341806112860104052849725f602cc90786a7106a24cc4a9850926cd188e0b38622850701e414b866b050521ee05a882f11be20b47dd85032aae453410893d48c5301040d881672102483c4188621104a2134311c08d231e109a2adc2cf039e47c458b43738ace15ec31d835387de1d42044c0891aca0d4c4ae855b0112204c310887b1eaa0abc02080b510622134412882d273a204c311862912860c5c24b837290f70a9c020887a86e73da46468c910d060dca5f4cf690d06404243dc2cf17d1156e4a180891e2d0dce0db80a50a0a14a44238cb30b52244440d887b11d2156c0b3912f084e0234032837305212576044895d054e534a4aec089059a3d5415c94d312ba01045f48621241e068c0dc81b11eca3a848588ee297d30984aa983711d4206c40b3912f2102003490f495d857202241668f550cba0d4c04494d301b22fa232ec72305f102260448353055e0104ac689431a9e0a9c32e8d6b1a62140437d93b521011976020865d2ac904562458607239902260448115054e4d1c442c6210d371c8c33f4089822a0d4c1578317019a02241668f5b062e))))) (q (q (q (ReplayFast.packedGroup 6 0x137c2f0420d841a165e159937284d709ac308931a851f010443d420d805a4afc106895d0e4a022402080b5105a0a3c6c684318a0e142c95a428f89c6067c0e48fe31a95083695f802d0112564c8108d8883070184a0940dd906223042518621104a496c9cb402d851e083415c802d0566438c2cb8719058e0ae402081b7241e02cc3108833105e1b2c7ef88df0f5e49743e886f51e7500b614787190572083424b802d00ae0a9c323839f18be060c8f8943b01ba13ac218920881bb00b402b82a705720a3c323826304520e7c38c80b102024bf41ab8469130100b615c820d058e0a3c01680dd062e187427581b7241e18848e18d4f24963c7230ec20d058e0ae4147802d01ba010430e80b3105e4bcc6a78c5d0a06428a30ec719058e0fec15c81ad03863b3c78c926b216213d423889ba805b1c6424b802d09d638dc02b82a70c8e0e7c62f91ab030647c4a1d920b086306dc4a4854b0b0a085a016c719016206dc0808e3700ae0a9c323839f18be4bf41ab943d0306098c3d78469005a08a47268d1d062a455c907865f106620bc7278fdf11be49ba147c20d058e0ae4044828f0e4a10c402580fd05664e0c1ab835d0ab60284038806f08d20f7c4098c77227110c61478725041a0b1c0448041062e06dc95f920f0c4210c41538d691936327caba92251edd10c60598d5b12a6498c7a28353850a4892147c20d011201040db80b3105e3dcc7b3420d841a0a3c38f82b906a603f4159835d29d214cc3ff85e286a70ae414780dd041a13ac1a983170862392490786212386187415393d88c3b46ec6b09467249510c60dc819f1eae1c7c271428f86a6083415c8089062e33547318cd10e4a0a3c6bd80fd056610c2147cccf19a60ae4020861d241e498c310828504723cbcaba90f1051d18760cf81b909c63e3a17fd39b05fd0d4e1a9843b04190fb60cf94c086a7083415c80410e4a0d4c142829f056218742758ba118a213ac39282b900822fbc9cb9263104620840cf81a3037222fc7dd84a3094218842a591c3262e1b2c3ec8ee502320d8caa0915907da078c2a1914d042e142467f461d811235a41068353050a4afc39292630c3a3baa1a9c20d0e4a0ae4020835309d62e8460d8c5198a2483c0598621106632fc3658fdf0f5e49746b34c51833e06e46b382b9197e1f745f5864306ca4b2c2f085671702482a60dc20d0082018488093d897df1c9430e4ba197de1c9415c8041241e02cc3108833197e1b2c7ef87af24ba393a1a9c2b901124afc60d80570712317c9689553005e1864310864b241e067c0d181b91f6e05246a58d8d1742159c1a9926a983702246b483170112083439292bf0082125c05280610c3a3bac97d920f24c6188411c8c792aea48947a2461d83aa138e2b7860522864452218c35706ba11a41c54217a62e4c8a106c217041a306a216c04118a108360448041056608347aa842d0862067c30e44318e320ae402084310c3a010488384e318eb230447086f489c704642518621262e1b2c916915888631c6415c8041092e13d42188edf0346252490780b30a961884417931711be559c2ed443189ea1c6415c85b3216249ac23884310c42128c46088e127aa17ec3e885de88631e84365442da26201047c79035033e072405993fb1df50836159804b0572125c63a8719041a067c4a4920f0a961884365844702f2138c0a3420d8566012c24b820d085a10c44a4854b02f2050c271c027200510c60dc8f64885b1c6415c8cbf0fba13d45f586370c860d9496585e309c617842b38c9316ed083638c82b92b1a010415c8c510a060acc38c804b034606e47728431117a23047dd88e127aa083421680d08863046425184a10c42152c98b86cb033610c40a44c758112010424b8c75033e071c4a480b30a9620b441788df20e23f8c7845071a7aa05e495e4c7581123d9c044804118ea3bac059882f11be17bc7b54eeb811206e47b54c75856640d2628c719197e314431085fb094641c49ea4c1ba31e39222cbc64721e2146a2c3c6472aa510f690780b324c620bc11c90a2842f02c408082b9011210f47aa82170462015c1538c5f183631d438c8647073e4bf41318183287608a4115848b0f7e1ffc3a8858702e6158c2cb4c758a0601046698d7b199e08248d290a298370a9c02b8e630e32191c1cf92fd06ae098c234822913030c543fa909b2381085e21e8f550162040415c80411c92140c60d8719042e483c0598621105a20c441786cb1f76209446f89810bde1f446bc42179ac2082628180410412085c9ed4c1b9eaa022463a8d7a887b02c408082b9183602c40808089231e4bfc7b38d650e320ae4020849720e6483c059894924c61884418854b050a1b2c412835d2452110421e8eeaa0e7067c0dc8f650e320ae483952ff85724bfc38c8c732b0a56369078621281d561615c819f0372359c38c90738fba13d4965907298e70ae406e87190a060104104930b10564f5425182170c4202cc9318cbf105e08e463952ff811235a463ac50305720224020959104121be49ea882b0946085c0599263105e08e463a4217841a085c97f55658c4220cc41786cb1fbe237c3d78366a4df180c1b3518f811239445f7918f241d2fbe38c82b9034606e47278bed17de389c65f87dd09ea2fac321926f23a1556e3df8750905722f44638fbb1056) (q (ReplayFast.packedGroup 6 0x8bc8c14a718e3a512250dc7dd26191ae607882b301420e6c93686b90112010424e8c3705fa0c0450d87190ab649fc1b4867f0c42128c46388372102485c6084a1b81421d0c93f83690e7e1d3463b865714e2286c11d8a50986f03c49a14435886a066a35cc6b9183703c428782b30e4a02842998591214126ee3e4949e8d731ae407882b301420e6c936849d00da05f40ba92450a2625849a190a1228211d42c789bb0e3248bc33f86211833325c9108c16882f105c51947438f021ce43a1957a9743534c7b34b27836227160dc8ec28d7303c415980a124da127435c924512c24d0c17e8475056649fc4ddc73f0e464ee24c0c741200d25769b180b492a70acc9da443da26a10f235cc0f1056602841cd80ad0e32156c28989612686428423a815305fa05f42c7859124fe080433f895309ea16cc27286b90bb1254e05881e112a6323c4f9851913e9254e0db81b9199925260dc81b71cc1204e0dc81a31a9118a60dc8c70887b2c9c7ac42a38abe152214bc2a3052e0efa1f6c1e51f4e50ca1aec1b703723e3a147c56f22dd09ae27485b30ade4032122c073204508e6310854b0d6d05ae11c871902d6091427580fd132909160b58239005a0914135895d051e0acc38c81b117410a3e15c8719051e3b0c0dc9375241e20cc3108fdf0d961ebc92e428fa2623a8a135c16b047209ac159871900820d7438c8813057253d2135c23902d653b41228719005a09ac7508041016a20c446084a30c4220bc46f939d0a964f542fd89c484d720ac15c871907da3a82122c16b047200b413587190c52387470f828f0c060ae483792af04890a3e70e8e1f0c0606e49ba9565241d09ae0b58239005a254c310826b051e3852135cc1b1c2905ae135898102d625248f28d6682d709ac016816b1a6201040c180b482d700b4698898104d605ac016843d0c42483c0dc8ea2887b08e401684eb0572470c0358c191d463a9c28481b90879260611c89bb02d520ae74e82c71d1509ae11c816b005a09ac4158e151fa2393a415c041005a08e40b5826b016a20c446084a30c424e742a587190c0a2712135c26b1c2a18a68f28e4e84d7385460d826b0c420a3e61b920e84d70ae427587190d96470c3eb8c5d1c920b1c71b416b851e3594314828f008205ac05a88311182128c9ce802d0112125c18b826b1d4118a6726828f82d608e40168629051e20ac4c08fd11acd26061478041016a20bc46f89c71a7520ae02080b5105e237c9ea85fb106223042518621273a152c38c89c48c5305ac11c8719005a18a4808882b0bf613fc837482b808202d441888c109461884412939d0a96148a314c16b273a010405a88311182128c310854b04721c643e88607110110b61ba842684d71d8c05a8831104a20b4052826a82d708e4216862901120c5c4c0882b1eaa06f40b58d649057260411c842d0e3220ac8f28f64930310b401682390c520ae40588c51020226044a48c739ac20b1c6a7416b8082125c0b54c5d854e0984815865f0729314621691e5005a08e431482b90e3202c41f681011ace0ae463989818e320a9c32393ad073d18a631491e51c9e0ae438c8c371302483a61bc1bd1c9118a68f286291836349a314d1e50572010460d81b1210218a490788311c822094426823d084d306e38c882ba09e204e310958a8cbf0d542d2c3a70cbd10b62d28239005a02c40808ea100d620ac4099131085920ae28182b90e320104698882b0946260631094f4902744c469d442d8a0630dc104843c87db413c1f6842c887b010421e45c189ea1b2c96583ed0bbd16960168e14847300b42e082b30b4a1c9411c950086bb02d441888c1281908e639282b301fa0ae41ab835d08d202841ef847b0a6617ec0b0855b0112286c11c81b1202508e607e8c3922723f1474b8239046e29c442c8a508b4b02247b3802d0b824afc2d282b3102626045d0d355241d26060d885a490271be49d188df105e42022e0c02d0112204c69e90810b8220bc46f86f50d563622409c02d1302204a4e0cfbb13852606030912f0b492526030912e902702247108d292102213c4178e7511be1bd43558e7084d7555c030939707a2049411a826a8b8334f48f28d8c82d7483c4a480b3106220944168763014a01849319229024a08e40b5826a8b4b0224752420d8b4a172a06ec50b0a5500b606e820d005a257206ec20d102600b402080dd13022e8490884eb0e32010405a88331fbe170416b9305068e510429984db1ace17ec36485a10f5e2bbc2e545c18e32247402080b510663f7c416939d0e3213ac29585fb0d961b343d786811ace270424b80a50b8255fa5d0c20d01ba26ee38c94e493030374020802d102642bc41888c1094618844129397050a4f6232fc3a5062903761068813005a197c4c08d650e32010406e90ae9303010405a882f11be0a3c2f78d668c3b1c6430e465f9026083401680412422260438c865f17423d544dd882d17df3eec4e18d6497431c64281906f273a17ec2a589c58fa222024ddc041215e02e40d68d46930313d438c82d703aa1f7496589c50bc1204e106802d1026257602080b510622304251862112a70acc38c867e90470b5c36587d92411204e016881312ba3472409c02d2b1e393232fc4f524d642c4238865e8fff079c717465fa09e0fcc3d086910d91187616b940e8c23) (ReplayFast.packedGroup 6 0x199c3cf41159bca02b4078819300ba01e48478035022a2c9c059882d11b2084c1fd82591f2a1c8c24880790a2649143998661214216042c285050b4217fc3e7825baa7e17c212cc035164e02cc41888c1109a20d44938837105a029403c85130d06125c25b825b0cb249dc24b80a50d06096431692c32442155c2a88ce90a0a32cc11382cb12be1aca12cc5291e75084e01a819301e2017408a8b27016620cc7ef8f5504b200d459380b310663f7c418884d105a0294341849704b613ec4578f3a822b04544a98ebb1e664204165882d106220cc7dc8825109a21ac75d81b102ce00d40568079211e144c92287330cc242842c289ab13763bfc0e7821325422a5c2a585910bb9254e01a8683092e254c74982cb016a20b4418916d11824b0c2a5951c92a71a645d080790a2603c431184b70cc202b485085850b124204419886b106221343338c510427491403c8513096e1984056908f214216144dd85890362059c3338035039e49bc1588213043e08bc2fd80310bba042c8d14115806a02b403c908f0a263d549a380b31062213408a8ebb1e66059c4a9810b00622b4694184b6822b3d541668035268e02cc41a892700f2144c9228683092e428425b8667022a18b435786b30df21e7e3d7858924b113ee01a816709f5045603c8513248a1b542c481150a0a49bca9044fb859a18b44a980171dd504561d287230229064e7db8683032636d46fe8167006e1e7c5e38bcb0daa496a0c9c193006a029434186d51eba125c5688b27016620b412d816709f63d92568cea1092e42044168be9248a073c2d9836324b51e7e70284fb8aaa06d424b952b10e5096e2948ec2832703c46b28f552552064c93684fb04b636d46fe8e050f3e371a27dc19324da07847aa9299054e084c27d8db51bfa38146e391972436477a27dc6d5006a02e44168fb909f63aec7ca91971dfd13ee01a80b9105a125c5f442138a26428403c81e312c203a419c833f158e2b44042821315aa2a4a0c9cf55255249b40c9825b1b6a401c6fe425b81e248ba0c9cf5525321a6493684fb03c2379436a8683006a02e441a89270e46064a12cd42f1f29064e28990a1054e03c40c98ac7010a2a4c0ab859102fe0e9424991cc8327144c7aa82a7015a096c180833912c219fc0c9862104b227b4359840913d5096e03c8513096e199c8509245054e02b482b934303f60d2c9c6825b04b24734847859107c623b2936c0f124da359292dc0790a2612dc3308667214216242c2925aa4db3d5493692a9859a3792151c58505454a660db81b31b6949b67aa8de5278620d439186830daa49b2937c8ed077e0c04074526d924e4e3431086b30f5e01e428984b70cc2199c85092450b121614303925b100652fcac3525b854e1c8c245869b0c0e192c404925b2399498e404925b8fd61d42925c48b239948be3118f5ca45b4fac46e5217838a467262ec88118ba484632193b0a3cb2214a9351c380b215cc2574f0183463c028ddc057059e0a9c1c491baa3831ebc8f349698ca613c44b451bb829200bc96851ab854e1934aa951a180a239c22c3c2a70b0d317e1538c5ea31f1a441fc51838926202a8aec54b10210a8e08f82a2a2871ebc4014cd399a620c289cc2a729d544d638e94f4a2631c74440510791c6522a880c60328a1438e15387232147193433f48818c0e1f4427a888122d21b221afc6f90c0e0d7a50dc4f51435426e310941ea0e7468445550718c8a19fa81ac0e9067a038a814c6d501e20f7e2b583de99ab079c4d585ad19a90f7e30387230b3a16540ab817f074a0f7c8e650238c8a1872810c6010e5d404e3e7880aa02313c4322871911561584411500d89f24a62803c84f1c09184e1ba89eb28f6272a113c2270c253f46142867c9f8b53ec40149b789ee02b495685b3039a26da7dbc0f11ac93ebe3168d0f1b0e0b2c8224fa781ea4da27c7c7b70b9d3dce3b683988d73482ca8a439b88fe4572078d26d01e201b4814839b0d72322a731c8371215219643289aa87371ae403680ad0736321c415c04f211d1cbe2d681e703460294282896501660064416882f11b21cbc46f85f70dae512a315c03f279d0e6e1cd882a8c4b18ac312895e90cb2724432890a999b3c541658de2832753bc0c992649057398c4154953808606cc1ba812a905701b407882b301420274010882b0e4601b4078817d02ea450426c8ccd24fe0bf4070835706b6080421f842b033520ae415872301e20acc0508699199a49fc17e89529e5f0b341658f2a9e133d4c1638f14905703c403690290d7220ac7b04c1b86ea091a415c2b30e323334078806d2052306c35c8f090142058493f82fd01c20d5c1ad81e305ae11ec7ae8de3105620cc4358601044520ae05a908110552fce16b8bf29e133bec6d980431ba93bee01f803d1d213bae0de83751f5e02e2490c9212a4d39c616a9548987730ec61c83be8d731ae4731c2b321a91ae615986b8986f4aa47ee46b981e202840be81750d7230dc17e83011af72edc5da83be99ff013462f4cd590ba24142fb4cd391821292667d47b0141333603680f106020384235835a853b114c14e81da997f0f8c1cc873b0eda45ca11cc041105e22fc05984a30942067c11c4c9f834606e47834c9b831e076263ccb6129aa1b2a538c2d714e1037e16b871d01bd31762b7940698a3))) (q (ReplayFast.packedGroup 6 0x16f619c905687bf46ac11743c58a5220b2109c21312c1045e01a805d022e420c1c38c9f016620b441988d91fbe144c850858500f212dc2b98059095e19bc30a80ad211e420c92286670c9219b43a88513214216142c48581248a1b541e28f5507be164424587cf100a1fac3f283be87bf144c8508589248a16740bd83bf090e25121e2d2450daa516424589450bf64a021c3c51300f212dc2b98059095e18540568119251a00c208bc035014a01743418117070e327c05983df10590e1e08b838726123d921c3c1170d06029441683c500f2144c92286990e66199c850858924de05ec2de858d0e460e1a2dec0790e66199c28990a10b121b5439189528ab30b3ca9743df9f7215641ef85291e0d0f7e7dc85590dd10f1666b8ce7092e14a21c3c0790a2612dc333811921421624922926f09164154158838707c5045e01a86830ade0f1408b819f036e068c7aa83df1dfe46ec76a82cb0c5a4bb21efc56f23da534c05a9099106a1ebc49386af0c4216cc151926b07de0dac2b78079248a1ccc333866126761d441c18774822f0f1401a80b307be181c2b7951f022d0f7e2b786830c0e0f7a1e2c56f006a0f1405980b5033e06dc7aa91bb29a50f1630383c4870f0e1c9dc4559892e006492b8efe822f144c850858900f21ccc391811687bf49140e4926b0bba0dac3d7838529a642321e2c56f2a3e1be403c8513214212dc2c48343022f199c419886b0ade491436a916f128a3d5423d848b022e31321a1c56f0d3207242ee92450ade49ac1b58385216207ec28990a10b123ea4a7d4193a0824c2202ec193078a017437d86d501e21564300944b068616841ef8d3a8ab303c43118601205234442d0853ba8860d0e03c8513096e196485085810df6140447288dd1266236449195290be5084e1a190568327084c1e2805d00f2144c37d85010daa03c485084b70b0219640c986012896239446e893311b2248c177905703c652d41ef8db6832701e428984b72142491407880ad03261804a2188df105e4c247514193806a162437d868309de44cca11856b032618842fd944311be20bc82c9157016a1ab40db81a305961ebc74791d11cf5084e02e83c50426059c03c85130df6140434184b70cb21804a21855911ca239c0da81a1126621bc49186df05de415c0f1822308f6144c850815f0fc201e425b92450daa03c4056853b179e37240fd8fa90f3d156637d944311ca239c4378933043e54a4491453b8b121bec24e85bb0326508c2b585fb0b2219b43378ab528862adc4c5898d154e23743ac939307a61e1c29d894f205a15620c9c6610b0a064a1e2c05d01e20f1469c8d0f0362144c84090a1105a20cc2c088d91fbe40a46c38505285e49742ff85a11eaa1ebc2f887e10e46124440244fb919a234a1e2c05d078a36d403c85132142160401a8c2d18621b542829029164e3b0c05985ff0b4220b441988d91fbe52d42f8942f03c61f847aa9057206a1244180879e878b017434c86d5015a0f145e58bc70a2601e485084b70cc213ec0cf81b5034238146e384ef0b664d2434b87490f3a544495144fb878a059c2de8e0501e21b5402e851300f2428427d84b70cb216045e38bcb0d0614142d0876703c6258482b903505de0c04373833f0fc21e7e39180790a2612dc3308667214216242c28a970b22254a373c505125e1b9a3b3c21f296a236443345bda052017227dc3df0bfe38121e2c50500ba06c48408831109a49dc419886b104a20b47dc88351266029401b81670d0613ec897808d2542109c008806500c61d9c1e288470a7601e428984b70cb21274341879f26ce1b7c37082ef08c6415c44d81e311d2087c2de85588f3f01e428984b70cb21a0c36a86f90f3e087c0f180e905de48623cfc513214216142c48079096e1984333924501e202b42fd81930f3d13ee03c8513096e1964840883310d620d449981b102ce1a0c27d86df0dc21f84177905703c6087c10e847b0e4617ec404419389de508c2b58649032513ee02e81b1210220c44269277006e059c27d4a97877e19fc40283e30c9a19243e7839892a74914245894489f7127425f84fb119525168e68809060211e482b44fb8a2642842c2858900f21be425b86610cce19649229081106621ac418884d105a3ee441a8933106e06c405286830daa03c405684fb0f3e087c0f180e905de1b9c3bc85ed0fc6236c24d8019093204b4095876712211e7e2fd85ff27c2339c937848b074a473227dc4ef284615ac3248607032716740bf83a3225a1d443ce85d880bb017437d80f103261e7c68684fb1a6d1e7e0788d310c4603c45b280790a26491424b86fb0a021a0c34c90a1096e199c2c486011352341493782b1289603c403c8513096e19645b292450daa237ca2790bb0fc221cc688872324b6181c7e246238df613ee8449080832701740c98e9f0426378a12cc1b51bfd084e0b380790a261bec2808683210206c441a8833105e24cc43588df0a4217ec25b865912461b7c17787e120ae078c10e847b228d064e37d850101e212f401d8623186e147c46f88bf094618840c9938d1b55064e01d84bd0df6140428f88df117e23844128167011a0a14a1c411586e2520a02ec0f10326017434180ad248a144c03c908f022a34e46878d7f1aae06c48408faf059618b44a288350df2249c85084b70d66) (q (ReplayFast.packedGroup 6 0xb2431686571641080e0e98202974300d4281882d106220bc7dd882511be54925abc4bd02d51e661528cfe86c701641b4836f006a15cc0a3814902c2067c8f1419399020eb41d8819304020d8c6228c4d075e0eb41d183b11af618be2d681e70c0213fc01a872f12ca068c00c81130222455c41688331f722364317886b030e27242fb87990442115c216c7e712e2109e479858286c703b44b041938c0232040788363192e064c4e388df11c2239c41790bb011e20944378b57185a30c42168bab036a00dc0b38fc1084e497411281e3082a1ebc5d08bbc885b42ec078882f185a30c404780ad01da308c80684f905b23fcc01980550192067c0e58c5118ca309c2168cc4984742ec6288c8700aa308a628d1c5182d308e1d783ad07460ec48bb908f0396017c9138c3b285e308a618c0f116d62d948e281b5171a2fa68ae91b496af32040788b7d19020d8c64b819309fe4c2c05683af075a0e8c1b683b106de01e401880511af5064e30084ff015a145c1b6836b06de2d5c62684bd00f200c402c805117820abc0dc8be922ae064c67081e310661be402e819d12c2415c7ef8cdb09a6137c19c931f24b92d5e5ab8c31189b03c45be4c3181da180427f84bd0b4202b41b6836f00f251fc4b080311216078c02a886f1f82309a5abc60109fe03c428b836b06de2d5c5b28bab097a06d40b38bc127c60abc2c08bd70ece01740f18bd3033a084c4b090570c8a0ce498b4b5786c6180427f836b06de06e45ab81e1032a078c5f44c2da1024c245b54be9815a0db41b793e300f2160401894b5006646944824b57837203c430084ff17d22dac5ab908097d306e430084ff22ae2d5e416883311b23f7c92e87af16ae078c5d0c36b06d2258482b8339067e11325abd4b5131b16049f1436381e20ebc1d683a307620dac1b7926b0b660d8c0bf819d033e07340e781e316ae2e844c68b6b1846455c25e8835184e249c2b59133279a0abc4558c110c4230f461d82c72a4d26360cf8601007a02cc419886b043e08840b3847b170e181c4c685d70b392e86078851716ca12f45e082af0ad62f5c455805d17a52d5e30084ff16ae2e845b28167043e21ac47186f4974300f49f44b5796d62eac836915696a70db41b79184969b07341b14b4b86da0dbc0259184967f01b44154b2795ce10245714ad5839e0d8a55bc82b102201b40824ab5809605e486d49ed86d60da44f689eb07fa27ba553c2e108352a5e086924c86c716cc1b1436583ae1f741708364931b0dac1b4898d152e2d4c1fe8b4a952f0dac1b48403082a2cfa4c6c36b06d22d145a6840916ad24c60a183db0291111e16b82a70c8e0e7c22382608f3f0a9ca6e473389ea48243eb86ca8dcf190c5bb46df85964cc429dcfb52a4d0e162b98cac868716846bc417b83461e7a08bc1a72a05017602e811702f6180403c8513096e196485080ad00b2423c92286fb0a021a0ca2188df11ca416449989230dbe0bbc3f0905702be199c33080590df61a0c8d385732386161426984d50c421924336866f0d5a549c3a887af05721eb41aa94ef08e224c4100818d029105ee02e8117068603c41c2817b1a221684300853a82f703c430085010d06343424b8b6500f2144c92287330cce42842c091f91a0a4cec0bd90c2870b017408b834317720e1430086e692a7002c00893928dcf237446c88e5126601e428986fb0a021ccc32c90a112461604177905703c61b9ca5a8dfe8dcf140446e88d90a2642842c086fb11ca24cc03c87330cb2248c177905703c6263446f88bf092e12f401d84a30c421b9c4a994b51b91254e0fd8952931b52d45e7498b979e50bc5de49538a2642842c4924511d10e165dc88e5126601e428992450df6140434187330cb2199c85086df0b121f841c28bc10e46181c4a2c48b10110e1637d88e5126601e4399865912460bbc82b85132142162446f88bf248a125c25e803b186e128c31086e7070a07242d981fb06c623a67d4869a870b2eb41c246e78d06556446e4385a48a1b5492d8dbc86870d0c3738bb911be20bc46e80a501e20e14474800900824e4c2d08d8091d302cc0dc8d66870b4cc407881d50ade46ec6a743438dce2ee446f882f01e20e141a18aee870b4d4c05b82cd1aed0d0e3738bb900f2237c417933111ba029492280f1015a15bc1a18009006601049c9908f1aaa16b41c28d4486874cc407880b501660b340d183431aa51b9e37383df0df614040c98bb911be20bc8ab9331033e3d7c2b791bb1e291b9e1ef80350df614040c98bb911be20bc8ab80b5036e068c7978f890ade0d0a1efc4bd01110d0e03c9245015a015c84783851dbd045e02e80f1022e343c1a186830a0a23a402c80f100f2144c0569083214212dc6c385810cc2199c3738d4702320f7a474c0f10d0635fc49788e91b0d24be24b80a50a5220b49ba48e980f2144c0788d7f096e199c33090a1092e14141a1868303aa16045c892450b0a15bc4dd85dd0bf616448fc81451a8e0e0c99d43439eaa03c41a188e92106361a474c2cd036e0294341942f11ee24042948837001202e21a1c0f1059a06dc05286831afe125c02080b9105a1e7c2948d471b0e1c8c303834291a7219c10f43df87be00c23cfcfb90dd2006492b46e78bfe079c8fc89c90032551c482469782320fbcaa04117822e3792311c1bb1f1d) (ReplayFast.packedGroup 6 0x311400f80930a06029c1d683b10882067c104882d106620bc7dd8fdf11be09944e19239002208141b5836f03fa06745cc859f0c063f0ca45426593862e7a104c19f2102455c05b8b6b173e071c1668b86803f024c00f882d041202bc220819f016600cc5a9420998aa4cc46208799059e0ae46248203836e02da00fc01f184607f48908c4b093a080c90f41fd86d60dbc627401f9f7648e404983af075a0e8c1d8805f0002007c67a8c55037202bc059882b169620cc66d8c3b027f3f7c439401f80be007c0fe882a803f024c281801f189633640578b4b184e440437d92af19c1007e28180a706da0da4101813f0c5a082400f80af18820a94132420996962d4c0268c71182216849a8413f827e2d2c60c42038e9a1cfc32b804d16a607f60578c44812707f4055844b012607f41018821041202ac1b6836f10f607140e591fb00be01845b58b9f170e00c402a805301822e345908b7890f7024c62248218882314c5b888211896214425e88929043314c62a874b0e7e0dac1b4917707e20b541a587df18921edc0dd8ae515c20ff45734209840607f404985031042212443388dd11ee21ec104844118aa314c5b886032916510c9ed86f918ae312c331917707e20d1c33e4209833e08246298b99038a072c0308c351996489c0b38037097a336440890b30a9631c41ba81328413067c281860304122dc49ed8be918950826301819f075a0ec41b5836f038a072c4c588110a9617242cf82089317180c281897d1316309c9ed8b6a9317180c4c581ef1f822e324c5c60310a215543118b8692fb0ebc1d683a3076230ec66d8851173d21ee0fe84cf8156112a1b1c04318350d4616a81dc840707f40498b4d188907f604983ad07620dac1b78bad189a0d8c220819f015e2f4c5e7860303fa20ec41f8fbb217621ac10f835116ca059c5d581c7131507f65e78bd30a061d3439f83ad0e9e0ec4068914d00be2d945a58b5310562eac0268bc10afe2ec432b862d0aaa081458440938a06080c0fe8bd3179e2a3c5b2809306a3180c46e9443255e2f5a0fec3ad076206040fe81e50a06029c1a8887b034204344be86030b4e4934a19801110c23ee447184cf11ee2a74a45497d8156140c4be8fbb250e28124bec0ab104225f4502c44b173125f6030816725164efc2a5881119b121ee1a880ab03ca140c3a5873f06da0dac1b4836f153603dc024897d140a280c018805f01a220ec7dd88dd153e30d473887df10f6332a54fd0bb0a06029c30181a70b4e522c44f8a9d8d3a172a54dca9b186a2a3c5b54a9b83ca140c0288a9b1732180c0d385a70126219c47b821f0b9205842a590da95370794281914d1f76237454786f5097a4b1466c4a8f8a0607948a68fbb11ba20ec85d8061014e180c0d385a7249a522c2e580190d3a227a1a8c1e519ea0d4461c8a8f01ee2e7c97b84bd258a336a547c0510e961cfc1b58369140a280c7388cd10fbe21ee2048a0e86a302ac1a88b9f089701245a94203875a0ec40c081fd17be080c64e4351a5124a2c25e854b1022336a101c4f703ca0d442258c1700a2080a225c1e506d2112c501890d18b60dd4642444b8342048c0f283a3076203dc0bf844b05a2014c62f444b81ee0dac1b4844b017e321443d8b7902ce2a7c54d8405153921ee1ba82c915f5112e1b48abd151e059c5c3837516f10d463a6873f06d60da49b781d725e20b5498783f10896195c1a8887b0342305a43dcab915821a9c56147f191ba510a016c19319020ebc1d683a307621fc40168d7b17da068c43d8c31057231469fd80b69863068c3cc8c5b007e4fec059487b83460794a658b7c81273eec7dc83ec805b1fc46408193005a21ec0498c4d186207bc5f04c31a10220bc46f88331fbe06c40f1812306d60dbc220819d03c20b5c0f78c0524ba30c4a264c4d83de2ea2049c09317bd30c63d786f925952f7e1d683a307620ebc6bd4093805a024c6228441875a0ec41b5836f040a0652049d081106621ac4168fbb0362048c28b83af075a0db41b5836f03b6078405782d7184606742698c31062a2f7c28180d100be00c438e82d7259611041aa835901260402618c2d70e121f4c99b4c23875a0ec41024bdf86d60da46028603044211ec3e9844c90f7064c1d683b106d60dbc62283638b660826102819c805b0dac0168c1724d63112016c02d06c6305c43d820924a22e345e08cd916cf07bc0dc94ca841321ec9288209189521ee43d84bd00962df243dc4bd0b2e2d945b88b99015e4dd44168b67211d0d8e5ef925117f212f41b1402d805a21ec5f68c2318622e6466c9253186930c62f781b911be23744178fbb0166000491c465386da0da4329826698472d945d68bcf178202bc2f7882b11ba2d9e02f91fa90f705ac5b28bad04122eaa1b1cb6717be2f84104c04b015e2d4a016c51700fe04041b1803b04120ae40168c0f10f62f3a1b1cc2300c2303c5e78cd906c630d2611cc0517522e8627f930a84130824016cbdf005a2ea2104c03b181e2f3c1048ba101651fc6640819306d60dbc16c9009184630c45be8bed18a231145a68c9710a21fc4626913a98a34a2497b8c17261e325a626c1c517be303e0f787f09127180c01d8be1181e17bc981805111be058445f889321b530c66119009185b12f45be4c23a3a6321a590c6990e9a1cfc1b4823106ea)))) (q (q (ReplayFast.packedGroup 6 0x884191944c915f07044574125806e049254dc54b24012a46a5785f094db00540814a6785c2107252dc85d1f760fb2502c073096e19bc04e49ed8d061bf488749cf8c061c04a4588df21764164ab4498b85c21f4c9d9497f8dfe1404290497d8396521244cc0b7106a20cc4938fdf22c61aca205cacf0816226456d83ff15b92266208840515c5225e1638f4682ab054c0aa80e283171a3c30f413782b2062c09b919a91273fa423a80e28a8f13d43e893b282b7151c0ad812090f7014c99444e18c0e13822f4c0610bd120ae50f8a190646284a3c5c01f19ad1b1e2a58130830b21740c246c38a0641f2329d4f327b518a616982a70c8e0982263c4bd27ae4bd48ba44b1855e0c2c8a84407815a21ea132c4f50c42476205ec0f10029025638a867e805b17f4843401f8a2e0ebc1d683a30762007c18b802d012a02f4056801504ca336c0fe8109173e101c847805b00b231dc15b8c3b02fe0a2c0b389ce880f01e405e4265803e0c5c04a8517017a0054203802d003e0c5c28b8109098e0b143808095017a005405680792686144c25b908f05de196401980b5106a2244499832f12460abc132805b19c1101e64381fd815a2cfa05ec02d075e0eb41d183b11af6025400f80bd18120b140fe88df105e02dc9bc819f08822f820fec01f012a02f45528c08817b007c04a8c9d0e02422400f8095193a0b1405a9379000207f462240bb912e25c204ac095098e02ec05e801f016e5284258819f03462b5444982dd1881025684484070df202543469150812b02ec04a87d30df21d2c1d6860706cb1fbc401409581761f4c00f86ff0df2131c203802d062e145c1d783a3096220cc4178fdf11be18a467d81b9012a33841b291d70c8a042413282b70d96284c4f28323087e286204ac60309fe4f6c5d2891710e6152c55a8c3c8123025404880308c531a3437c840722a112c626380bb017a12c400f44c7805a2f7a258c0b72942067c31482dd1125101e1d7801f062e0eb41868705075e007c18b84068897010490780b5033e4dfa203c3ad061a1a341858515075e0eb4592436f89e2191436440bb803e0c5c1d683a3092a00b428b83af06de321424080bb020a0c2c41586bd0d8629ac37f9151194502ee1d683a3092a02ec17183af06d60da403c9401211e042402b882b149e296c9bd89610d8e101c8a28c9b13d90dbe28b801f005a02f418b83ad074612541b6836906de321424080bb14562c7c084810500da50040188c5b00960dd460b40bd805a007c05e8bdf0582321205ec02d075e0eb41d183b1017a35ea133c603008a48ec2aa84c726c902f600f82b91126067c1b68369057a316c1b28c8700824d4c418882f1182237c05e93d70946328c310868d2a2a099c64b805723aa305a05ec365190e0da425e80bd16f90d9602d82dd0ca502f616e8647224502ee056897e805b133c05e80bb089600b400f8b7d190e316c25e878b193a44941b28051192e213c60b4193897a42e205ec01f0896064a05dc01f089602ec05e82e103270c5c1d683a3092a32142408192817b007c28b802d08960c5c08380bb017e02f41b4836f002a12c48cf81410b1e4f8a06bc36b06de065406b908e8177007c18b8517020e02ec055887b86da0dbca4b40bb8066014405d887b16f9224e1b583690fa6114243dc01f089621ec1458c5a90f7007c016844b096212f41d883a302fe0ebc18b82b710f63044428816718e22a445a681a1188121ee1b4887b02ce305a43dcaa11546023411e917e89630ec41d1817f075e0c5c15b8c65171a309c145889302ce33645488b4d0342312a225c02d003e0c5c28b836d06d2014c43d81070896099c32384b088970c5c16f844a90f700b4643887b185a007c18b83ad07461254642848114cd21ee029836906da0b6c12f8267003e191c33992f107f608c401684b12aa20da443d870112fa33d243dca8720362952258c01f062e145c083844b802a321a016c36d06d20154225802d05b619341334093957602fc500402d899e316c225809303a200b2049c01f062e145c04984b110f645da449c1b5113112c61d883a302fe007c1d78317056e112c25881cb017e10fc5be83ad07620a2c50c89cf041e08044fe44b19126007c18b844b075e0e8c1d883f10962074426782b702fe305c5be8167258d224e22580550572107464b82b908960fc40e881cb0126017c449806d188a2fb42818a97182d224e00f82b911263fb2258c44b07e207440e5819f00aa10740498c711882304430185a70962132e8ae85c88963017c47b8fbb1f72132c03c8be6889732148e9801f062e0eb41d1849500aa13cc3a5873f0902112c7f6917710560b943ef85d70961112e225801f11270c5c049851710f701e4083444ba3a6327400f91d3062e145c161844b21660b92415c36b06d21e665278a5b081229b2225c3ad07461254055874b0e7e0dac1b48fed07e22c8cac48ab684cb2e941458c7c8327316c15d8317075e0e8c15b8b7d05160dac1b48b0f162602fc50c402d8ae6467a00fcc81032600b400f409381560154847401f97da140c049801f03ca068ca65844b0f320994840935301662dac5c68001000a420c9268b988f330ae43cc8c5b05963272410c8df26ba2372225c01f0126068c6284265803e024c0d193fa841312443ef41fd8882067ca0980b6803f) (q (ReplayFast.packedGroup 6 0x49ca944d4f7190149ce937873f1902486c15993b8a4df21e4305921b09ce0372936d21b29c949962a592eea4bf1964491525b8f5e494e2d09252a4b33ef42f452538bfa46c2927c1b52477059c94b4c63a436506a5dec7f9003a22ea5d8cbb105960b346314bb197620b245de5233806a4262917c0ed1fd948a62ff94b4a43f42bc7da8fc8a4371c8443c4ae785e614245734cd7897a518a532d0c909a242724a9d10d1237140448f89031f760bcc31f8fd901aa17b44a948efa88e183448d89090c6507f605e81fd19ad21e600f8c8e903329641fe8a6488c322ec00e8694829b12f401d80610a061a9c28f93391032518c46e826d07a23eec47780d110f211840a6889a8b2b1e0c2ca52199e920b146f150538082414c252520f8e32195a906c4d50955478e308887c9e031d643c24da99e0237fa12cd1e304b236ca12ec25d1b52379a904c2c51e990a66026829890933eec424520180a6030a61cc1a7187147ee0d381b51d0147e67058dff0c5a37626d4c1b5034e36a2800d001057e373a8f6c0490185478e0dc81b11d79477e08480bd02090386235846901c120662818818a38b00547bc4b219642382c15f8dd8a37701b407451b3809210725b5cb6b20010a6614c8262a35b012420d43bb83e606aa03bc3bb00ed443e2ff910e990712f46414a3b864228ea070c06d01c124ee49d8702a34b1c5436551199e8e44647ac51a385ca032a8cfc5b30bb1466e58f84c0a32f18047ca518989b212d28c2c4f90d9146067a981bb1ebd098e1148262a2df1a0c6f5516d8f0219ea308c4d50c21458e3bf8802989f078462781d89f173e2c7bd86fb1ee93e2e38086fd1f2d09de7c582c3058a37da139c27704e5025e1f093fd012e51f28adc0eb1aa5451e2d085fd20d944ee8eb82e491a707947f188d2956f2adc480512fa526448e0f785a10a06180c41d88df120a0354a10948aa21f21cc0da890110de087a87ec1b5251d439e34e925c8dbb125c36e50db80c21bba869c8431385430e020920d2471297e2d98a5ea17f4c240dc90e6953f140c0f2924d01a2006441d8fbb11ba2a7a850c2bf2935423602480eb018d03960f78bac8137145403680e5013602744498155295909ce1398030a10f1e244fb506d8aaa4e1a124c7150491416e26a93108493092490587cb0c861b2a124c6cd0d9e190c31b955a848300e404340078492001c12050558c165192820c1ef1c6540a607d93688c33186411750198e761d1c32b4a83845e4a0c30c867494bf142c27248d594be291454188d520b653424b9c60b101124ee49d89728bcf07442f3500787660e9415b4fc58a06296c2f74fc3833e0fc27dbd1871176160402f86ee929703ac4a54faf8b02321628381b91909311e453882d261125c60d18c468e5f1804020872e8fe34e4c3f8492183ce068c80a93e4881f40ec207486185de248a422c6210f272484a2146dd83ca140c08681a10c0226ac7f189a919aa245443088670f26118c36e883f043e4d3491c8169108a25c27c7c62d0dbd062e330818a9ee3155487948f59146211c2fc88f50b52160a34ac4d50d290c261848fac967b16dc2da913e8bcf13e417085e691df09b418c88ee883f0da41ec83be881b107c2068b3c96831d6c80c92a688230ffc20c841116813cce21e8de09e5f01cc0279199013a163c33795769e3f1bd497a92389df748e497a944a9d6b13cc738c0eb27b936f60278d7b80e6027a661c1b903623ad262bc1e718ad312e9d78c4a81af02bc06b4897857a225a4a5c40712950e3e325838e92db0b14661485b806e216a31fc50912d908ae31f822a986303bc618445f82324a72207c45f081d262e27c898a854716d41514d7780823bea6a9c1fd26d50e7e169839e99db007c6764cff815e4992674c047217d336e282944e99a7015c9664cd1804249ca665c4df25453316305904c994720ec41794a0993f0a2c01a94a11f6220c400794b69937013c32682ad095e0984105909e990b4ad4377882d265931f62a58ab898ef1fa43764c658a06018497c93da86a718841a94c5f8a0e029c7dd8847002248e262bc9ab0c0206840b3924e92471bec4914c5580e64b72629c8d928fd3146341850529bd31360d7850903ca456c4169307000200149264c4b9ffe3d62624c073055a193484f8c45a19241e42689180988305848134c3d80e630fa61dc0bd01d63fca52dc8df14b6237261cc1e5157d30d601c828b01151b9e31b86e6845708ac334818a986303b400a4c2d85164e6240cc51f103248a234ac69524bd309e01d8825118246b49cb4c239176007445a4c1ba05e0c2a60cc0ef2881305e2c693e297d31a0c9c54be789b61b225f0c71b0c164cca5efc66322a20cf433e4ac180b22b025d6c50925612eae87e883e973f03bc919411d80f6047425a815f162d2e1e28590dc9707013c04d4b71804246225b5c2c517052d965198a370d4a28c25a9c7e10be12cfe78f8f70964b168428380a711392c8615e82c51e812c7e46789569627010466980b8961301048d984a495cf52340694ae3836a4a5a567c0ab039a16cc30282a309ca4d3c951861b096d2b062b9911e957b03cc9194ab9922e06e4947890100022ade41b93068d2f16dc34b4aa5836240548404aa381d6517a550c7d121a52a760f785fd0b42172447b89011fbe3eec43788e301aa) (ReplayFast.packedGroup 6 0xb0c7954c638592318a9cec1d709c14e660db82cd016d246e341891b0d5d25464a894cea66706e49995249807e48c23dec1ef24910dee3de939f06f54e4e00a8e4c918b0a2c46250e9875243a29c6c3a301f60c5c24a4aa783962a9a893d12710094e2e85d8872a7070ad433f43ab87560edc24a537fa0321fba9bdc0151cb94dae37d8df4967f3d6459f93a927814d963bf8804a6c700547c58f7888af3d2c1798e4c87cf1e4422b840307cd403e7ba862d1efd12168078484a6bb115c20184849dd7010c77552fd83464bf2832c69120c914d6078853485230f2c148535581e23582206c41908194b3628892cca223193488853518a1612da9a4c0512a3519ae288866a997f0e9465f4bdf8e1e2f7a42fc03710bd1d9e2ff8766a68b134ca6c484b8b5e212a62ec71518b93bae1638eea999713546654267836a099a938c03724e132ce2828cb29d6f068475b533b969a543a99cc015020d4cde6b484bd1ecd33366668f60a5ef11a41855219a4323d823abc3d50ead205e72592f71e910de640b8378a66707bc918532d8dfe31fa930d26121994ca63b9839888b3180c22c423f802e08fa991cfbd215d4bf600b800f1f723eec97e4b2780e612d2572cb2707fa1054572462b837a18aa921d24321994c8601d84bd25554bf60f294ba902b20540db81bb036636da8c4c01d004216148c485489fcf28cc508832114490d2e1a5834501412b9e37e82c515ce0bcc0008fe69987504c8404c0588d20cfc860485588f61be4195882a902b330c97e8df88a730f5440a93c8829f14e40a788550ab90cee19d8c0484a7094ca2e531f87ba0d1424a443987ae10e424a531b82ce4d12988c56b0bb94c0e91e84baa07340e40d881a11b894bfe3c0827f077d417682e94f8a5fb06d40dd8db0a5f700fc16380b4a5f313c425552498b42140c053860322464e0436c86d701aa433ea5785f688b3140c52d852084db116413683cb249115ee34687050dd909ae0e4826a8acf159c2bd90ce907320e49cb50658e2a1efc36446518fa213d438e82d322621b3c96586512416157ca03472b890206dca584635857a378a318c6310e5618d229ac53504ea419297bc2f31ec52dae8008b6b1bd1446688c8c4b0586377a800cb6b20014bce027911ea5db1e0c2cd52dd8082507235cc2dd0d712576281895ca59b19a484e52c789a2136427052bfa6c6528295ed41d20d64e4295ac04d25630ab46bd425f8a96097a954cfbb0d06211c0088fd88fb71f6ca5e52a38f061e0425952a18e2e142c999529da83a3ef47ec457789de16bc2d8913f095215dc94e4c9f857a327a94ec4d909be44b4330861f005212da936c8df057208e28d2c7d323493f562758fd4a45f0ea41d28204a3c71f748f1520383a252125a0c3c9168146f626686ac918b00ec462476da00e449a1cac76d072945fe27c8051038a3fd464b81068e5b072c16a83f0827304e4a3d472988d60812148c26d063e0a42216c731129a1e1c394872d08591cc64b583110fce1cc42c1506989ce12a22f7c50301a24bd42f7500b8aaa125c2e488f711f6211c4608681237a457a67ad0bb113e4c842e54c9785b2106a647c5a1118d25be2a5896e92530b147e4891f12523eec41b8fd900025072643c1c90b6642c422f82048de717dc17787e10de531c6076900c98c70afc7a34c5b85a248ba613c2bf051629a23cbc0610a0600ec25e8796981315142dc4c0587ba09d415b4185a91e07cc2d6810d030a20ea5fac11b00ae07541c485670291235627587170c8623543674bd3897a0184613883d27752ec64498200973300ec8bf93968cd701f433584b696f3095433a4b358e2a480a4bdd04d0cc625ea534c6fd29210d4607b8fed06a245da518c2cb215d23563e38750918f029cabf418d831a41a20a7c14f02dd04a60a785390252160c805816e8e9f1edca96474d81da243239fc2b328f1195e0eb94368a5f00840cb44a58a0614046d343b181f649bc643425f8c42414a07dc01f191e32047d3850b18b6097c640921b222a0ec46048cf501f6311c5e940fb81f613b44ca43b1a436445429780fb17da270c41d882f176a4dd464b436d914e20b212fc8791902097c07d8c6284bf32045348bb510f2486ca7288d50d3249cc9378c810e9a1cfc1d1836d0e9e0ec41b484a5118e20dc5188657054e097c02b817f0afe4bba518c04111aa21e49398c8106d24fc459a8a3117312cd60dc930901720b2c5bc44a590f2010446a869924e649bc640874d0e7e0e8c1b683b106d22cd43108657094a0a9c2a5825f00ae05fc9774b3590f2486ca7288d524e632041b493f114622e645bc85ff0c5a0b2c3058b34946301045d88c710c5a0b2c51880b501ea20b44e08c049763010428581b9261216842ff8c47106646c47ef87af0f6e46d424f926d17622fd407a8a30a4db0dac1b4849108992356640926f0e9a1cfc34c88d50cae0b3c43c926d0e961cfc34c87df10f2320490d860b26d24a661a5880a94d302245da48d5990223541538a6898b749cc5be48d5990223541a38a69a60a21e246dc6830a12236a46ac8791902486c4ca84d525320cdc1a2915111aa18b462d48d5a4361d2c1d6836b06d229fc5298a690fde235294cd21b0d3249bc39f93b8a5270abc4e18c00a51b018496c5273a4e621e2944c01f178d49ce9448c8129e2))) (q (ReplayFast.packedGroup 6 0x8d616b941083ef018499941f583e6022e2fe8c64803712f424b803900c2029c2fe89c718ca237c470808b03ea07dc45f8825284e128c9cb854d051a0a1c11a801a97632ec407155ab834e079428385ff2a724e26434886710ba3eec9c455a98df25132ad3c1a50c023f8c43394e0ab4b140c0f786010be5568e15e895cab4301cc81e559f809641ea1b6c36d260d567694184baab37012c941907aa4d306ec023837510e615549345403a8064e92accc1ef1549565e24094b2a8af1554a2b9220ab2b012455351fd836a2a7247ed15f11fa47f2876c5a120d908fe2fe85a121da5132098c55506ea08fc0985457a8ae173aac9c03f007a3a4a3ebc4f507321dcc3eb85e090fb0b8443e538d875a4e3212fc4f50d92097c2ec55918aa2155c488558f856a40fa8e7c03d0362473c91c53c583ca4f12ac6c1071fe544960839124ab170b741c49128ab130af478b507b815e41ea60dcc1b0de14a56057929509c9561e15d8f16ab0b13e4846534b859a3d5a60ccd35038634ea2bec0af0af919063038c188afb0464937805b059e0e242be90f50c824d2a0d7c1af1a8155a61628d5ea5b71a448184da98c0e407212bc19f02f2095c6d48f8920923bda6d4c1790e6e4b546d442578ae6425cab4907904ae4b6aabfc561095555ee38a93aeaaeb06e40d88ec8aacf06dcab35573837206c4765556f855a428aab4c57302f205122bec6970afa32b2ab3c1b11d7155961608f52aab7191caacc2ad012952ee32394baaa871f048f354e389ea538a5facbf5195a1a5caa151d989ea1c1c8ec55578bfa55baaa9ccad1b25552600f94968c7b18f425455479a2a03c46d354f3a9e6356aa58d4b11ced55067768ea91ada41247bb552f804248aa54dc5fd0b422a6a08dc11b234e134c2a451e585664792a95c375037a04baa92d1a51e8d54869c08cc88b8f1ebc85d85c68f7f1efc402551f8c0606e498c5439a09250e25a9c58116a5546e0f3815caa2f17f46b345e58bca211aa8ad0650ea15446a288e96aa1f4af401f8f14953713c4322836f153612a2a81c2ed082d54068db88aaa7630b149d854fd8dfe3d8aa7cc2c31ea54f9e9f38f58a9eb07342d984f71436177c35e802b24555346a688e74a73f318c9cf50eb8b4217f4875944c9c2738f48ea8e12a9e703c472151c5a38a396a9aad3551a4153c61909396a9df012407584f9224a077406254ed81e2393aa75cd2f01e2384aa74cec9201234eaa6cc1d32446420c78a4b2fa3aa3852594c2d503a20fc2400cb31165220045974c9ba3ae0ba464d542b85ba50aaa6bc2ad29b9534600a8f98a98338640e582db240152f675381c51dd152ee16e91a4a96f00ec40754198f5e1c54a0c54b181e2363a8dec7b7237a42d2a56cf9b0dfe3ddaa4fc2e7166d526e38a947ca92f181c38a90d6a91b16cca03541fa87635526c1d41f1b05476634691d8a1a34344a9c5485856653eaa41c2e5294951f64409211280d519e42e89aaa73b13dc9ce50d78fa2458c44050b78dfe0a2ca4a49b9a16e435c95b89b8a8cb181c3e884f705b21c7496586cf22c645a68b485d8a63f038498f536b8e024daaa31c1790232071c84b545d81e2377aa2cc94f0da5513e1eb8390a2cb1edc301948b11be42ec82c9164a8931bec77d51ed81ee47b2a1dce3d01e23c82a1cce25017a3b4a8f6c2d5039647b22b4c56928431a5c89f40a381ee028aa0fce6b01e23de2a06ce79017a3e729fecf61017a394279bce43017a3cda7e3c01706c50f2e39681cb020e45da148c3cb1f8e0a423a7c2c90e9d42d63db90b4a7f7046422f8cfea7e3152c63553eba34e38829f4d1a71d994f8675792c51ef14d260b09348a5b7008496d4dcfa012373a9ecc71929ad4d262a59348a7ab4a3c2c094fca79f152c947409b809203ac04d53cd8376069c6a153c98e2a29ca973c0a925cd2dc60b09348890f013c5b8435786060d5c1ad848705d52dc62b9817920f202845b88257028d4f060bc8b71212d45b6156916c8b731e742dc53b583c227d29d9c8dd28994ec63808c7ea75f0b74a0c53ad855a4d140829470a68b01b428d4ccfa8ba333a916d22d13114c46a8693450f8240c42ed4139873204e42b6859ca5730afc48d5269a4ea04c2903c049038a04640bc892b240d47f62aa85c8a32333d441d504388ea410c189516ba32245aa8ddc71523b543e647d884d025d3f2e3c0957283530b5420e4125850a1a6a045c03911be237447088bf104a128c250808b046a04920c2c1a9030930663ea9310960f196433e4b0383863f2a57bc7bf23b92bd62ce8b450b35170608c80590061112e375951687b31dcc1ec8396888b111495c42658fa213d42e082b923fa112c26f826495e707cc28381af24610c8e1918af516060c84583432398322bcc1918af698330c7c1958b0496c302bc2db92b2968b1dbc87c424f848a51a499e92f30cde163c6de415d8b4e251a0a9c1d3261e02ac2d981328283143c60c413382320144934819708be0814917815302ba484c1278140825f04cc002812e96334abc78e4ab3a5ea03921eac1b10c024c621e9c3d904ae2d821e4c10523760422140d03b299d09ee13d8281006104ee1ea83d307922acc58c8b45027653121a7c34f0ed94ea62738cc4a0bf068c82f525f80f24d0c28982ef24be12ea217c0ff20ed082e217820aa73f) (q (ReplayFast.packedGroup 6 0x44fa232c585163a198492287cf297e12242c68805095e1fac89f43a1858a1bf434182f30a1224a45738fd90c7e2eb4a5486e104de511c033846507413f460b389dc9f9b19ac60d4515820a0b9c519424b8a2a478484680eb256e2a8c12582009e3f041485e4e69975a398e421854097d71a3c34895008d8b191445591b90f0219d22a3c2d9261e1f745f5904f25e2075c2a386c5231d38f6284928699ff00ec25e8c60993713d43ee82d717d64b2c8b44c4383724dd47f09456984707342d984f5235a03240158107162e07ec06d8cfe8b7b16f44b04c1990e63a82604c50703de50949a94bf58082505a5f9cfcd0b052f9e73289c31af921f632b81d705c246b4083484b815613d443e87dd03ae0b8426d884b0dce1b2a5ccc0251bd52d5e2c28b26969f00947b14b47820a29e25a2c2b320052cd625e906e964700947a84ae5861e291a570c03f2b452b767c290ed1d61215692c90ae9057568474c44b38b0a12ca40cc81914f116c601a80411afd12c641585b110aa12c22d8ca6b063e291a2d7c4f509be16c42d794530d912b6e5308a89081229520cac1951ff202bc2724ad589a22f9a567d24522952a862d395aa86930d2460c4a91862e4e7a52ecad517e9290e25e94b6946f42cc64d43cf8c0e435a09dc3cf027528a60d188d28eb71404996457b8eb615ea08dc5730235236e2d8954291ab13d459a48ad8f062d123fac4f515411e9625e8b9880ef0ebc03b45c1815e17023bfc60b25411cae31b88d48e0b1df4456468d8d32446233bc0a72551162e2858ace84db0c7c136457b82da4c6a2a2c69920010f1e160872a82530f1c0944541814e236a03bc3b900ed12c61908a3c880b4fbc0a2959f03bd0a6e3008f54849701b40718893015a01341d483bd02aa4654125917a84571dfc3d287510a8a15042cc4025804a1a3428887050cc640bc14d822b06d20ebc31484b084571c14288868d0cc640bc2bd939b0c8e453c11587f30fea19dc20282ab04d2162c981429b8e0a1a340128647073e144433182af18360a6c91247d9881229723bac7d90ee91ffe0f787fe942707bc0f38e2c931701cc4a0c6690f412066517831d14851fa6288866b0f7f4a8c3d047999fce1e6450f8319148d1e8691e92c1077d1e66193831d14251c1e51b8a27081228a2128c66b04a11bce5728adb15c2100c56e430983f60c22334c7831885150e08c8c6f033510463df91dd100910363cc881908061054526440590161fa48ee43959cc64c2213ec27d164610345a38405169d09f623d8411164509462a1923d210900be12883950d95009601280ab0d1a1444017827d0e0a198c817866915211bc62a383f90d8b151c1d2846710b2114a2a3c451089e0f5c42c402f804a262c01285110cc61c14346902f2736151c38285110d1a198c817802f0cd30ebc2584547862e0ec4146427d85b2151a13ac1b511f906563d583f2805f00bc0ca827c805f02ac27c914500f200bc13a461f8fb21d4225dc16706770184571433780c23c7a00dc1f5003509f605584f9228a1444346914f0e0a09f20cac0ab09f245142da85b70a221a34382939b206e06520c7c1bb0aaa2a72017c0ab09f245142da85b7248a1a343829037262e461405584f9228a063c383868d005d031e02884f9020e031a13ec66304ea09f460d42758a22198c2bd84bb0f4a3022116c051038a106a0cad185032a1f2c63741958a2219a430f822d183500be36287cb0a224e6c63789410cd2187c3d086f1005e008c0ca80d90189063e05f818f12c100960128f17055e1c14288868d0cc640bc8a7833b04ea00945e386f284eb0abc13a83370e0a14443468663205e453c19dc66b06150cde18b83b10e0a14443468663205e4e6c45d9215247a3ea45ef8bf284eb00947aa87050a221a34331914f255e0abc19b81031fa20b1c1718c1b04ea284219bc0251eaa0b1c38285110cc615ec8a792af1fd619f4158833d066e0cec63c8a2714520ff451546c1a22e02e21a9c6c1284500961a98511003e22ec0128a918d1a1c149cd84f509ca48448ec4353a55e0d4c6a783531522376401a82af1c822d5c792914f18460bbc79a86c3097a20ec41e8fbb105e209446e90af272e0c9c9d14b5796ae308c79a4a9186a62a441578d971742308c6ea4ba180c212f478f4a9186a61c2415785a10bfa13fc288914f1846198c1778e3d0af656bc3614709897a2e821a9d2af06a64c8c3848b9d0a22007c346914f0e0a198c177902f09fe19ac15784b7242a0efc693805f01a64f2c41d82b1105e52846b8470986a64c8c00f8e6915221bcc8a78c2305de3ddc65186c28de7144495187090de52a468a782ef152139a69918e6906a64c8c25e932b055e396498a91ee9cd30abc6118e68a6574cac5ab46f38de6453a991c3530a22198c2bd87e1007e16842fe84ff260e20b446c95ac95231b0c5e9932286a74abc5488d1100720abc6d18061229e1c1461182ef1bfe4eec25e883b107a22fc41284a306a64e5a548c2af15221c1461195b10cc64c84310867495234abc2888d010a06453c33182ef0af61f8445d805f230e17f42d093bb0b022a42146c8bb00f60a32ad8cd9f00c2140c288868d0bfa16848a8866305de15ec06995af8fc220fc48395ad8be250462c091868de7198c1819215051b3ea49e542878a063eec46c86f32749) (ReplayFast.packedGroup 6 0x2044310876f0a9608fc1bd83992002104c9c8879311ba39dc4e08d8e86f73fb48bb83fb07961124221843f086607fc5448a5514d62984505876107861e440f7837b1a4e315c71844138c421c042fd85fd111a104c40f82bf0516349c48d8d8e903f1c047208f431e5a0b0c48d44138e02207c2098b031af1104e50f82c3162202fc209488d8c421c041429007103e22346ac92b91b1d223658182c329223b2c7a191cd06ea11ec003888d06692c0e7968f91057e29a240fce1f1c82398473b8375057e001c40f95268a8b11541c243c9a1660e161c2813b0e0226641c2804f0ff20e142a28bc7160604ec27f93e30b0218046a9939111ba23644e48dc911ca22445908513248a007c380858916be0f240f181fb0be61334a148621270515161c2813b0e0215144ccc105133246622a2c13b0bfa2f1c1c2870109fe513447288dd11222364431854516bf4f8c177832f050a36f42c8949e93330414027860113322d1a581c38500e62c0c0829199078b0f147978b5e96070e1402787f9070a2c7409d8bc7058a2d440398cf1105e528405b8b030346566c76b4cf18e0241fa5afc58f16be43225e3cc4907092d7e26884b4870b04ec1c281090e02260c4c284ff16be1804a258a7911be237430388d91a2216843c2938128fe34543408d010a2207bc1434b5f803e236c3808983003e13fc300939111ca23744998fbb11b2270c63b8b5f163a51fc9a186590b420bbc6288e0c96bf368c3c28da6870b04ec08483848c8300d495e43858e020b14519838505da2d045778607209e1902577c4ff2a2e4afc8198d58870b0b1427f91331682545c9c892bd11be00f441780b710262d4469d838515dd2d46162870109fe40ca5a0c4ff006a2c5630092bc90c319644304863a7c6218c82b4b03a9424b9474a444b9016112c4044a0582ce3ada09dc13b1ecd26662c9933f132713443fd4959963a01cc80185730cde41e2209cb151596104c210899892ab4f8ca2285850f9d233679d83751d85230e0e19455160508ae28993e3163a16342c7861504562bd2451c1a513251ee627990bc81c3038486047a383de23e2369d4a50ffe07fc57f440f83fe2c2a1e2c7fb09a2013c50284ae86c31a0c1e241fd8b4206e42ff9408827704ec0fe8d651022152c279928507460d84207845580aa101c3d1440f820e39348bb8061033e4a3a1b0c4f322223cec6738fa1057e0a2c3d18a691cdd0c6e28288d9120617cca948c5083fb04ec24e81fd226619341c991c30a96042433a831b0cc6382437e836086370b1418d86750dfa198c3dc41fda22e04ec24e81fd178e31dc70486fd02120c6e5438a7314660c6c22241fd881e44f441a892708aa420c3fc9423003a188445d81fc88ab103c89e88331fbe20b47dd883510ea029488b810908aa1e1436988a31e7e048c8e1828b138650bc31080071ce62d0458e866f1441228e052913d105a04243c288331fbe3eec41a89270da607f431086750cfe199c15b83e11d8e06c492e81670d4a27723c2c6fd0d06261429441fda22e3f240fe46d3a52631da22ac82d1f7620d44488f3b19ce0a2c63b89c31f4239bc37e88c2881f445c24e8b9118ee362c37e81090f090d865398a7f150e1b4c18dc955119a12fa0fecd8b1c123cfc7638167193d04ee0fe92af115a133c4088fab0c7242cc0279285258a252c6788e4d02761bf47b4413b80e6013c09d921d2aee1e04337903f0bfe07bc5858b3311f211e4238894d16be103c5a8413b809e01cc18d85810f0616242c78d7b056a11542ff81ef0dde2c2c5998b5d1692019c034872912b21ddc09d8361114533c66758f3b1cde3e840f791b7057e141c37e82f3214e11ec5ad91cc96730ae416191b31ea907f6ab781fd0dfa445c9578f3f1c1200fc37e92af22423e842d08cef19e201cc02785ff03724c1ca0491b1105a152c34e87b70ff6317c7aa84d11ce62c9c59c909ca2971194333958ea28b52bca5a511989aa306a3dccfa121e63b1a3c4c0a51c7e39cc3c494a083fb55bc0fe43d9858a37920fed12103f90c6e3dc83d9013d07f688b807f093a07f43c2831b02091e165398a33150e131458f8444863701fc24e878500da38146758ce7009e233c4ab831b163a4f8c59cc4650cce1624ac7431b9eaa0bb41e3831b16712d6e3f5880896672d6c5ae41fda22e01fc24e81fd0f0b13141738b3083fb445c46789570f0a17fc0fe8b1d0cce01cc922804f27c61624ac7846505da2ce47808b328f1314148ff4785820a28cc54384458da61e243c292a70eaa29fc1e08a55088a2a225adc6d30f124a9c5ad83c110b22d2288bc2bf058a375a876c48f09121fa2823c58f20f11e9633193cb0cea0a1431087a496f30bbc8a843a3a22219ac9e582b7074631da49ac66316f24f2a33ccae7050a0bcc16289290c4219e432c8923125a24d44178843208d435e303939d09b2262a4a5c0730b1a164c25c866f1af522b6024894a8f4702ac279851310223eac03c84b70cc24f8c456858f0c9208ae3ce858d10061e8c11584e4851f181c14750bda1923cbc3fd506f8c0e0bb44c592c7209f1f5421f880a93174a8c593909d0b0a199c33087cf10161224247898a91b713bc30394230ad61fe431c864911b616548c48750a003007c63b4fe78212209a63bc8bb230e198c288801d0f06161433a869518ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5684957868512fe237c46e831b1f7600047ec46859c1e41b4766431b905e42ec43993071b710b6e7b3828782760b6c7af82db105204ec1438e4b0e02513446e831b0cd70abc7b1465baa0e3c1218dc5a10bfa2c7418d93e2850f1c04a2688dd0b4217f427f86771ec607bc62f85110d020a1a222d0a11e710fb6456838fa55e39b216dc829002a0b6c1c793390e0229cc25e8d66871f393c380944b255e23747b682f19f76039216dc3ed10521c042d085fd05e2005424b84ff071e513446e8fbb2672260ca9087f10d0a19ac16d8a87088a253448c865b150a273c3318be68cd728cc900819f0d4643aa1f6c829071e0bc40298015055a4abc6bd817909fe1c04a2688df10ba42ec46e866b10e60fb470a466b8e02513446e8fbb11be42ec27f89cf10e63ae40728e1887db3eec2d08677114e0fb4268851112fa480c74442f1802a20a4380866b05e23c640c98d2712a63bec98a8d8e85e319ac00a88290e020bc4720944b11ba3eec07292af1e850bc638084ff057e18b4957860127221e4c46f88dd1cee33e482c8871117e3eec46c8efb03de50a435a92c3274a003c26686870d0a1d7c17895a50bee4e9c1b187048cd7005424b88290e0213fc2d0891b2672260ca26952111be23743438685117e2a1c48983fb0eee259c80d8a55279619ac46b47778eee064c96185530a9a3c044a68b7b1035244e380944d11ba17f42d0849713061fc427f8a73097a244c7dd8be70f76348248dc829002a0e3c95780730e02168427f944d11ba246c4ab89679c6e19dc78e49578e02513446f88bf10e2416415f90b90c5a4434961915f1d4e05e49b981d1050a33a248dc4ff0e02513446f9059139e22fc2d0891b1c761904798491b8e0218b4886915f1cca3ae422c92071df9244e1619164905304ec7ae8f6510524e4a467c1671d4120a64149339071e233c6b289c30f4620ec7aa90bb2aa23062467c507014e168478b889d1ed2359445bd41121b5223624b8e6322e920a609d8f5d1eca005472685a1255e3da4320c4970c81207e24b8f3f0c83398c072446d9076035220fc80b08da200a1c7c41f071e1c0409d8641002a207c414888d23f2368c590891b255e3832446c829103e190400a841f071e1c0427f85a1289a237c46e90bb20b222348ef95a1255e21cc6dd488da21a19dc6cb4829883e1e24320481f8c820e3c3c6c4ff00822c523c4c07323be30fa320c13b0c82378a33cc9a313421fc2320c38f02762d447af441f871e1c0427f813b0c82107c00a8a6d0f1219e48fc8cff1a211e2638084ff058a320c57747858bfa465a320c38f0e02107c00a8a6d0c82379c33cc983092e17f42d0944d0fe2237453984bd1a021eec68a46418e0213fc1628041190628cc95e85fd1a4e19e449a8d8e8b63018477d441f8276378c1c784ff0276107c8cb86411b01107e27f85fd257a00d46b1438f871e01cc09d85b11eba0054957841f1bae36847028b251c11107e00a8497222e4ef441a882d1066249c7ef87850b421e248ef85070cee231c20f903d1d8d1e1679d910d1f4116c61c78073027630fc8ef8f5c87870f0c33b431b8cb2160418d441f837e48842aa918a871f04ec1c791170f1a107c6eb8d0f1b42381486d828b14d2160440f441f9eba042405285b1283a20b44198f650f0a3f7c20f8d251b161eee28888a6883f168424b89c11c7e300c3c489170f7618b428886630cd622ec9e5854b193e4854013801d200e107c967438f82761e347ae8497071e343c6d08e0521b6270c2d085811086150440fd1871c110e3e7ae8109014a16c4a0e882d10663d943c28fdf0b422fbc6008c031ce61eec2ff8bf50a22198c45d87af096601f41c7869318351eee4398e1c8f1b042400a8dfd1f2a029416294ab105a1e141578f968d43141c0fb43959afe270c733437b8d4222da09dc37b02760e5402a878d0ff242cc279915b00aa180495787fb0a9613fc20986ff1f4a1eec9f4478d872a01543fc83951022152c279837b027613fc96283a30f1a1bfc7d28ecd08aa1eee0da8a9d1cf11e3609d837b072a204430092c50a961154083917714f2067c2c9823f13ba36340b38ec8872b0e541bd8ced11b51bb63318fcc872b0dec6f4813b06f60e5495788290c0213fc624804f257e104c2f6854589a2470c9b9866f21390e5609d837b19da13fc2a28109072a382c2d086ed11ba25fc44646ed9f762364a3f876e872b042409d837b0a8a33b43c686ff0f7613fc2d08395103e14448c388bb0cc64a8c2c0805f08c2454437682ef0fc217c4482890b105e210c9dd93091a51207e37f84ff1cf236440fbc03503ed0e562d086ff09fe0abca3f83951b211e36084813b06f613fc29092bf11be20bc85d8a870f1a3d64a51881e8f1b0fec80d8a550f1a36347a09157071255d23c6c78d2612356a446cc771c1d1eee63b8fa48f1b26144c19521093a016c3268a7f095e18c42a589132aae259c3c6875d0f75207e7058d8d0f230b04857476f9a26270c6d247618b424c24629882c8bdb54447a045458c0204ea1c2c48104450dee1c284f306f6015409d870121661804209c7fb219201fc24e91a712962d6426088cf12ae2cca1e4c28b2869000e00180092a410dee1c280550ff20dea1e1c63f0bda2eb21bdc3c9070a13cc09d870109fe151408391771fda067c15c91a71f56) (q (ReplayFast.packedGroup 6 0x16ec17389a113461804a2588df11ba4164957950f17862efc6ea8e030cf21e4ca968cb309c1174617692af0ba2199438084ff0c02512c46f882f0d4a380c6e285ad0cf1174633287010b661ca456b8601166e174c2ea85d123cd1ca600f866500da1c0427f86012722237c472882f11224914289872903f207ec3528df7036631546d946a58e021a92394c0e915fe0bbc97146a5a7324afc79545158a2a0a1c15b8701027204ec35286d303fe284c9578817061e2c12369c5b327391a9615b8701027204ec54886a503fe284c1728afe8d4b14540249483050d145615b8701027204ec33285148d3f07fc5098a0a8ccb0afc1628dd48c77046487a8a5c89c316a431244b1a55e3e2a195c9ab1dfd0ade09d81391eb905669fb882d272904e6143801502b204e419584b11a5212f499c86f511ba3eec270876f056e3fbc7198c571c41138625e86f511be22fca13854b105e180427f862f166a4204a508e330582388431d8e4289630cac0ac8139174235a221cc03b19ad0cae09c813b27fa04e46768159002a0a1c21c866525e23d6427b82ad0656181c2ad9311267612c40f786ff255e1382332c789087118ee6568f5888730a1c0ac813919da005421c92af11ae435c30381cd1eb207bc25886ff09c3569c78744b1839a07bc0ff8601161510e6676801523be4abc8378607082e2cfc3ea898b0c0207bc268881914124c34821442b8c0220a21ecc1e71a3104e609c81590e020a1c99c83b78c0e180453c43af876e4bb48609544861719f4a7d855b0cc2543209cc3af02b20c2c143801f0e02005409c8601055a4bc427b8607065629e42ad933b262207fc05f8b0b166e079c1618e2a827305641858287003e1c0430086071b5229e45998b5d129e225446b90d7017e04e459b8b49057e0b0c9d543af850e00540ac830b0c0e007c27b8701075e4bc430081ef10522c2c0ff9103039a55145aa931109024b347ad43af8c0e012427b87010c0207bc58581ff0b660734a5284e105c90c8e61f906e8617056400a82870e02181c3008b46856f005499c820a84ab15ec85841599ece05649c9420ba55a014c15b4159802a0c2c99c828702b2082c9788fef00a64ab40ff87ff1aca10e446789cc84170c2c00a9339092e082c0ff87ff14160954162869f1a1e4a346e34255875e25c46f2420b87b20a1c185801503de16cc0ac9339041648bc25887d5039e15ec19190510c761bf412a89d113ce059c0d88d0e84ab07bc191842b13c2272c35281b113b6382412a93ca8c773f446b2457b88be329496a44b1802a4ce47aa91032189082e0f782312162282c4ff86fd08562734506843907f6073ca8e901b2a26082c50144399eaa44242408a06885707bc1918167126a362a191cd3910aa36d20acc0152672056427b82b703fe1ffc505832305720b0ca9180c886473fbc28389ff0646075c3ea89e3141e1a942158e9303423b52215cd651dc63a84145885e86473d542408a070eda44244fe89cd0642280406a84691076283421c885d14061cd4145857a856f13dc95681cd004203249808b17245e0c8c1dc82b705ca10aca6184b082b3005499c8497222e05640ff87ff13fe282c17687d5141e1a741d7897125b2018468743af9b8e21546a34159a22e005499c81ef075e18ec91783230772056415b82e70f32073ca619300864708143949007064518ee17389fe875f3d5417684811456440c4ff430b82760a1c185939286570ab431d867e864711d42584171a2b2117c0b882048617005440f804d12262ce4156867f0ab618ec99d81ff0ffe0c2c36986fd1ed2199419180bf13fa0c841958a0125ee281a191caf106420cac57c92f715f90c2e97884f70c0e4c441d683af271a0c2c19146d3839a1ffc0ff90f70da5244e3c4881f8c0e00546d4891300922ce426792af21ae3d5446b81cd027207fc3ff881f123602fc50589191405246e3698afb12331bf4abc481f9daa16b440f48d7899e435c46b49139b52181c8ef9117255e244c48c87d5209e200c20f937f16c9246603f82ed199e28d45168a27254e2c7c2614913a55e36a430389130faa17744058803083e15b424784730fde0e5c228874b20dd244e88b82ed1466279c37e93471c1119a60398607259a1444334931091af012427b91a286534c4416dc63b0cc219d2143c13b050e0b6c7b0431ba2ea4bd44bf42db850e04ec16d94d11f3e0c6c6c684c70f4a3e9218dc60110524abc7d242db802a0a1c16d84ff0bfa0c6c99c83291a5212f49ed88512616237c47088e71c42369445f882510de509c2a588d72aa23d640dd84812a7208945b88e3291af390c61a805f14e622ec37f8e78865317f40f78c651f6e20a46c8431b85b60a1c18d8329002a01cc2fe85a1055a146c33f8e210d0b188413a432986360b6c1438073255e146c342431b85b617f427f8015050e04ec18d8f3700e64abca0686ff12fe4afc46f88e51b4a42ec44888731c424dcc14282a1292a1ddc7ac81ff1c6607440f381a715850c6e16d828706364abc19486858bfa1a1485d88731d9a20a6559897e86534abc0399373050a0a8434290bb10ba21c43bb84ff0652237452d8fbb01ca3c3a194c1ef0bfa13fc2d0944d138e25fc7a280471e1e069c63594332712088424f80170652090a3bbc049150641ea342d1231edd0c6e2fe85a123be) (ReplayFast.packedGroup 6 0x481a16dcf7d1eea005472b84f719620ec429c8d6f020e00ec03089c31fde20ec41e8eab10ba20940b389ab010e3bbc14281cd26760b6c18545399b523aac7ba80151cae141c27b8607092e32c41d892af1f021a0c4d48eef039a0ca446b41ab82723d2c0d580150cd217f427f948b11ca237449988d9055e3dec58e886110c506ae09c808b1e9617f42d086871e8e199429c849703561a7c68f937b097a1bec4da87f08d3f125c05381ef0fe231946ba45399caa3e2c77d80110d3d06ae723849700fe17f427f85a1014e07bc3f886a303fe3bd40d38a9f0356234c00680670a723ac2351c1ef014e125c03985a12a9e317c96988f70b0221cc90e839b1d611a7e053954f2a41199695786648d0f17f427f87b70d0e3954a1781bb1fbe43ac47186fb27b64dec9578d1e8d0f1684a1788f721763eec46c91232472569402f85810efa0c8c8428cbc8ba301cc84243238a0e17fc2d0942f064623dc3418c5e8a7349f40e8853915890e6e28d8776864707bc2d0942f037623dc4808fbb11b2317c437923903d203542fb8687044201a49a684630735082e15c8fc2811704e41d8808b08020c8c300820b021234242e88ded11b631dc6f8936b1bea16844c289830fe1174600a84bd066f0cdc6cd420b8c0213fc105852111be42ec1d885d11bda18ec4cc45d18c0200548ef8b472b42181c6d788731be10c8e200808b02720c8c2e845d583de31922e8c1090ba21f5414786070baa13bc2b587f923ce007426c84b50b121674405848f02fd17561d8860114fa29e435486fb0baa19a603c88bb26c5175620f880b091e1fa47bd85d51cb917461d886010ba23ff463b86691ae239647c2867980c25122334c4ff00061bec33445d189fe174400a8d6d0ec23dda2e8c5d10df619e46b88f771cb21e947c2467989fe1994334cd7503ee3972332c8bb0cc6461c02f86750b0218843778d1f148639522e8c00320c229ca191c13901160c8c200437f8df60dfa191c3b10646174431dc04f27c6162458e924500da452a2e8c01509fe18042e885210006237c7bb882f051e420475445d1a55e4d8a001c1b90c0213fc819931921d61a8c0014323820a0f1408295a100e60ec42e887d50c0e180453e8b470d520c8c51745d189fe180431d8e591d5a07bc0d888210ba118ee27f85a1255e18ec37d8add1f1518ee0529451130a1fc475844b1a886105e8359330878b466403983c483931bec98c408b8272022c0e48f4b0962042420b8ddf1ffe186e30391332a05105e08484ff1e8e37b46b68fff006a18040db9319082e3e2a258cf47224237b49cc83b7905e237c258944a856f1e0425c41c99e8e0edc27f8601056e37c46f685a1285e23dc7dd88d90392042468489c328fe366a0e4cdf10c02072215bc4ff1e8e0ec430d82b71eee35c401a81b726321bec63b8f848c373d1c15b9399105e237c2e8d443050d07262d08f4718924abc6e882ed26d637d41648678811704e47a380150116477c0e485d11b3618040f78c651a1201cc957936b187e374417682c9146517467ff93bd105e237c2e8861b1a3e12f437a461b9ffe175420bc607082e24d417645d5a77a20bc46f882d1f76270c5dc8d748ba33ffc0398c3f05da181c20b41c9802a477c24e8f471bde395c7ff81ef02b206dc86188551dde003c02f8d6f187e0bb479189e7201e3bac0e48eaa880304e47a5408b802a04e41db8601080217446cd8df11a1207bc04545d189fe3d1c7ff82b7166a35c2200c4971e8e17446cd8df10376029c20092af1be917467a380411ffe0adc72c82870df625721dbcf471efa37bc2d08fff072b17fc46142b79ffe092a143d2af1f09092e2d085fd1185082e957936a82771edc8754139827604e47b08139050e04ec12583b704161b4c6b187d503ae181c14785dd0a963b8442d8e9e8417092c09d8139056e0a1c1db820b0f160e5228ac60121a2512a1cac7010c020e542e894f90c0e14522e8d24509ee181c19443958e020e5228acb37017e29e2270c60726210e5654882e522350cae2d984f70156144c272933b0c362c72105c1071fde13841ca8ebb1076082c42e832a89c31c04105869e876f092c14382b70e0204241db43a19762057c9f1437f937e1fc213bc89112663eec1d0424b856e0a1c13b801f09c213dc1bf8aa30496144c4dc437f89c20a1c13b92f1056e1c0409c813b06fe1804a2588e710de3d4ca9c8ee086ff0adc1438277003e13dc38081390276073430086070cd20c3c40b8b3a84ef138415b84ff02720a1c09d82770c024e4446e88d90a2a0dfc2ea85d11b89175627f939111be20bc16280b70e6e40e22e9d3791dc10dfe922806d015a1804026863b1bc613fc9c888df105e0dfc74f45158e02041434f82551bc60b1428a4255839e16cc12a437f858a4b9213bc4e1056e13fc09c8287027609dc2e9837f0c024e4446f88e7105e21bc2ea8df72a7237122eac0b7034606dc77b437f80da02b400f8277009a13fc2d986012722237c47288e7105e224443792450baa0724858811908be07e4a9e837e8bab144c38085d51bee36cca9d81b324c1175697293991d65174e09d813904ee0adc3808f1e8a2b13fc9c888dd1f76237c41792bd25ca000491c8e1a89c30a1c28a954b0a2a0adc09c8287027613822e8c5131392160459344e18ba20fec332870109fe))) (q (ReplayFast.packedGroup 6 0x43647e041c981da51cc7b1415d900a2d4c9f140299bc6358c0ae80291c96070e28081f6822b180c0dc81c88053057408a802907620a0c18487190a0200d41d88f5303864bec41688d9248a0a7a184d2450a0200d479581c322ae20b446c8719053f2c7433393e30bfa168492985810b1217c43d7848b2a7d0a0e0ae825b9ec2096628b805c82bb00a428b83b10cd605740128b671cd9057612c8f6302ba33743f6415da66220b47dd815d0d860bbc12d415d97fa1fb208acd630a2e0ec401a81150506140430193090372040441693191f761be437d815d053e1b0c17780de853f0b5c5fe84910fa6037c538829d8bc6201423b829f05621e82141c3b11ec6322c3f6425b8e1e3f2c3f6425998ce1fb479c4115806a180c335850103724c6437c9309105a236492283b127c6160458e84910b0a19843e785a104b500a601481151bc5092e34186fb2129045608a8d6282bb07dc735411582ba0a9c3ab80351ea604547b0415d8a2e2d3ca028f8d1f3a04ae166824a822b1bec9ff40298052145c12c40298a2e045401482af1c0601742c38e008053033428b83b1022a00a402e812b0b0e360a095c5010372180c01a93190df2124409540299ac606e430182cf261220cc43582a725a200a47b183050e1e3eb4a37957c822b378c1d881151d3e140428b91010df21bec0ae8259820248da0aec3b1019a05743be8d8282bb180c0b390bf08f604ae92282cf054e2c7432e851327c609fc180844b0b2242443d04115822a04ac7608e1b1a6e1444623412b9ac6145c0808e4b0c06059c85f847b26b620bc46f8831104a20b47dd803d00c2140c361808729160bbc8c64115a48a04540958ec11a6e01e4141830526123eb418488ed105e07e414b848d11be56a4abe412b822a16ec12c82cf007a3d8c182828320ae2b3c246838124b60a7208ac5bb04b2180c16781db022a34dc3178e80822b4d6c4188833109a3f7c08a83050256078c82b412ba6b620cc435815d1f82351208ac03d1b0a3c140b3810d25d242fc09587af02291df63e9839e8eef1eac272476f8a2e2d3a2ccc50503ce17fc05484970a96154c2a685990b024b4c91486890d16241448588b32176217443788a924ba061c1f382208ec344348318bac8af715ec86f40e196362b6405f8a3c813301b498f80e101311d5e38a94dc86531c2c194472980e6566a352c1bb0bfe07bc92180e4826f04dc01846a38ce219cc532469faa6231fc343c5011cb9199616091128c77009441341bd86ea06f4095461b858a414a2eac503289a168433b88dc899f17f45704277858a09dc05a446f9f7a2eb220cc0d505e637aa13bc83504ee20b2209c6211611103e8cd8756880b205c57244019f1e39721d7c2f31ed90ad602484cf056a51e21cdceb1228e3e121bfcfe5065909ce20f83648117022c09c811d04e64a14194436d8cc22c72194c139011604741398f7f076247141958d731ef232dc65c8da91d5e0ca436e8ef284e73dfc7c1827309e6469c22a88111d5e396c2a585a10c0206d487e85c9047e004447b87bd114e14447c342739efe47147bc832b092e35cc1b68eaf04163bcc139845886db125c0da8555047e09ce3de92af1f0d082e039804901564dcc08c82730735047609c808b1efe37cc08e820b1ae604243178ef30656181c2b5913323922cfc30d432b9efe18048e285d51ef1082e7bf8df30c020ec489091c51ef225c48ef8ef31be601cc30395a11d5e06c44f98c3f20de073c59f8a2e823b04e40458f7f1be6180427f8f830b4204746b98109261207dc4168c531cb5047609c808b1efe37cc7c185a10c020ec408e8f7904163bcc0f3815d1d5e56844ac8104841737cc0398f830372168430084ff1976082c7579081007a00b441691b10a9623643d787fb09a2134c1b684b51cb616046a988630be203643f0863b213a09fc10581e1033211bc93f91271b79082e039857326e605e4a31907907a6101208ecdf323be41b4ad08eae8117082c04584550239082e045811d250a04e4200820b1cb21804045811d09e6469c756832b1ae2041c030816722ee067c26b432b82721804045811d00aa13cc85982870df6104a16dc4190441082e09c808b023a100427983b1234e20442a5820b1c2e06d411f86fb18ee3972105c11d011604e420088110a963eac31085a10c02082c08391771fda067c15c928f0b921e4c03088f70f7635d2105c0a7023a022c408854b1f5613cc8d385a10272180402a92af12960dfc75881b521fa172400888f72a9e231a0d5c793041608fa08ec139011606ac16d860109fe0ec41d78cab1eee181c27b840f1ada047403c8669289626f446e88d906563bb42d68c5713920dfc75485811ef6074c9b894c8865732ac195411d9ada180472a810703de3fbc53c8a091d523e2c0ff922f02ce14440e6811d02fe2762207c6070c020ec44568e5503de4abc1948f8b081d0ebe09c808b03560b6c3008015075e041c216860714f229bc37d84bd1a3e35d40f788bb14124d3c0ff442d8c0239642ea8d70875f005424b8139011606ac16d84ff07623d346d483af1c2e4abc194937b237e38a21d7cda90c0e180427f81ef21ae4abc7a3832903fe2c2c58686fb1d623bd40d9810d122a234c66a886502c605a4231842c8653435c27b8607039a235c1d783288a7316042e8430b8a36) (q (ReplayFast.packedGroup 6 0xbee0f093e30b122c742898079248a25841099057206a0c0419f833925fe41cc7ac90a31d0a19241cc840b1fd647a440241eda7c6162458e92450b7601642b984af03da0e1c0ef820107660e9423c8309072619242c89005028907b658e80590ae612bc337925100f249142dd896120ae0bf41808339248e0e4c94185c103be0bec0f68de9087a2a4c0428ac6832b0fcc3d481948817124c2054309895e19b44a241ed8a024c2c6f441c38a2e070c0f6869d05aa0f2c1f8819f06121bec408854b047d0c2630188110a9613cc8e993eb1c6600dc0b383088d3b070c0f6866b0df614047d586210c06522c46f90bb20b246f4724466ba3a639420f6c1c31022152c7d5862103da1bec311c5fd035507b603081ed05aa0fc40cf93cf102107b603091d310223d642a581bb251d070e280862303da00d408a85170762188c0f685bb038625248ab88331fbe040472885a58b76494445587190d3a07842a589f10a3216920e1c623038607b2309c81524a20d720f6c517020214043358d9d0c26369437d81ed22c9184e6ce81bb0b7649448f581e11b26365c0b386128cd719e4030851702023bec6f485bb24a220540f089f10a3219aa34ed2510e3220549da466b80c2436c9ea84d68c47188c33586791b3119ae37d80350a02547a311c6232046070c728465b908a3eaa311d0231bd116962e787af0d8a0dba242d20b2529046e014811b0b4a196c3119309006a0f069f1858110663f7c41688d90372180c0528513248a0ec427f85a1000615249298235285e14dc2f886a905fa0c0419f83390d3a07c49a087a1108e25d41e084851335188e311865b9bd604de58e8079015a13cc02a8c5b01da20440629283026e2582311d3e30b024c2441788df105a23640dc8603006a13fc2d09253245251342f881f112764d022d2c2af023515262fe84ff105a2364431453789fe17f42d0947e88a7236411ac4ff0bfa52d208dc11b0051054616688c2823705441d8811b08a608d2246cbeb1535114e19d850303ee01847079251249e36ea11ac3b108a6369c73c93091062213460692511c4647ac0b38e45115640442a5952b1cc9046e0a883b1046a114c650850303ee12ec6dd8a8f1b9a2f6c5ec91c321b60c8c2c08dfb0236508211ac3b10469114e1d8833b8a224a8c387866308c240bc14642358b0e394a0f6c2cd1b3105460a882350676180c0f68503250e20ec40890bb27e107b60f68e7924a2388a11ac151151e08d4729433b8c0600dc0b388110a960c266359275133d08d61d8851100aa1c3c33192a3051a1a5481741518762054402a8587116a3dba0f6c4f30a2e00949f54151876207b40a884f3234e39f20a8d0b302ce180c19d823502a107b61d881ed0b0e13cc8d38ea683db059c30190b303da0cec11ace3706ea45740da90f90c4507b60b3872d067639220a8c05517c638d471582d50d2a2f7c7f640298052358a08bc28327c500a60a88029076207b408b82348507144c03c85891761045e07685bb05060bd477081171ec10bd616c84f9201a032402881dc8507180c07691a123f60bd44b081e305063a7a08bc5010d061bec444811685eb180c74080790a264d0c4b0816711260bf40f1821f10d6238ca218f0314e20a7e1588940846b0ec4014815103da0a7c2dd9181046a180c2808e4b00c23b8471e85a703ca493441d9389044245ac10f8019217605b49738c6b0b964d74345875f080622e214fc1ed046a180c28082d5053e179c0e88e6b1e06018471e85a703ca069c41d9389044245ac85d847b1e790a7e0f682d5046a180c28091fb0522029c030829f1d7e3a0427c8e3d0b4e493438c848c853f01842808a971dc10a467168c571c3508d67258a8f1dc107b618481ed01da14047b082d909f208b4064819f1d3e25840b381e3131a1d9a0f6c2350612145c0f68061052245fc7ac81bb252e4d24947429183da018411a830905220b6427c829f033e0bd46148249023e16d42c293cf0a910bd6030923a853f13e416c8061083612ec6148eb3037609249e791888523018475f93e7247507b60f682350612145c5fe8e6b1cbe0b6427c917f0376386c1ba81670492047c2da85850a92152c097884d11f646d20f6c30903da1be478a879f1ec107b6280948b11ba3eec29b819f038a392c03081ed27760bd414842358a2e1b54184865b04620a7c37c81cb05aa3d848bf87d30c3a12442298859298a169411a465b83960c2429bcf6124463c52184c6fb061214dc32d8cc920b21d3c7a9465b8a6e03b437d85010c06522c46f88e7217621bc78a919d038a50bc759896103c63f0229bc0ed0df6140416a81cb2342032406184d30042065c0f186032916239c4378fc11d3d0a466448e9f0c06522c46f88dd11c2239c0478fbb104a21bc0f48061006e059c93b808705220892184c6fb053f16c4725415182a2358a0e4c5a118bd05461d8802903920a7c1848ce51cda3e74301806105b213e44e190db03de3bec124883b107e1c0c29b885d10d624e47e088f31d82160c11681510cb50c2628b8308853f0ec401481c90c5e338c66f8ce51cda0a7c30189c321b607bc41f858110d648741918fc11f1a3b0416a81cb00a20464065936109a2134c22f87a08c5f0ec42c3c51125461fb2246c01923210e060128f608613009445b8e6a853f39b45478f048507) (ReplayFast.packedGroup 6 0x15ac84187f92846008400e91891bd20ef420585fb0b2a103a1dec5b3039e47440cb930108e208141de815f1376185425c443d88e61f4c22743a38746236c7b543a3921e10f428b81010745114e32288ab06de2b549518564887b243c6f3440fa27e15dc3e485d8881700d498c8521036223747dd8e87291e38821d1d2510c261c749da40338366135a014c0290066357a1c9c30d061311a4172c47704271c542084033806600a47a44033805200cc157821284bb18640184213a48a02b41d88b1d035613cc7d588110c9219b411541ab8a2e3f9a08ac4f10d2246e431e4033805200cc08a84f303231c2c1d1411d8a2e1be404540338052045428b81071fda0ae40198e5d0c06047432d8e5a823b045434c866a806700a408a8033023a06ac408854b042606445478ef4832320442a58fab0c420642109cef325164f820d5c11d022a13cc28b81071fda0f2c88882e4832317f40c88ef30df606aa0c8c517291e3eec04588dd27d904768e981158a2e047408a40d38a06145c01285fd0b42034c04093b2822b00cc6ef80350426064472d81151cb9084e6ef803500660ec41098bf12612547c41986f91fbe1232109cddf032300cc0fb411d804a1c2c08e411b8b02034e7dd88d901a6023e2f882ef0ded020628b86f9023900ce2818686805b3eec0474029810200a408d813700520204019802c82b720bc42e954d260d00ce157811a805b00a4040811b005a056c01985a10426064468a8d4d24f634fa0c8c5a10bfa16ec12e8517025606441c94213a04600ca0adc11b0066056c68a811b204636448d58d5d007e0f0499841c380ba352a0adc033019a145c811812b0b76204c2d085fd0322352c810803f235653ca095c05d1a2500ce09580331a2a3534a8d8d3e806716842fe8079015a09646b48b1d27c647ac941815b006200cc1098d068257070c095408380ba35a2016c3b10052020408d830902360ec420580831a2a34fc0169081007a152c1e088ab1b21020e2058517010601741c9c5010bfa34f468985a1037e00f48408393236220b437c87af11b212440ae40838a0217f42899245015a4f8c2c28082881701e4922857d0b820fc69418b1c86130c246b5412b9afa4944095430984b235a42fe85bb0386078440a8513248a13c49f18585061212a42c7858d15da2a64574840f15d5070e28b805d03850cee8b0865516c1046e1d8811b067635aa09dd0e7039104ae68a812b1b21046e08d851702760b541e58b2907e2067c8e9840b0df634a46a58d3d28ce448a205c5a10bfa140429088df2176132a09dc11b23a604ea1a1c1bb036a34d209dc3431a4234a40dd813a8687140496288110a960d0c37d8f591a7a070489743438bfa16ec29088df2176102c21e8343036a49e221ec1c1047d102e69a942f1a79023e0f7808f0391046e1d8811b1a0d0f6622c8d4085f71bec6b4411b823617f481182fb0bfa16841ec840b037e0644694440b87b24d6c1f7c82f22450f6669e86fb00050bee81191ab05f50e960f783d8869334a42588d1a85f735a4a2188df105e353c9988d68842716ec1a488ab0e321e7c639854b2709046e08d85bb0a2e040440a81e112f2084c17d86fb074a0ece3de8d28874b046c1098d3126b620cc7ef811b0a2e04042dd88150b490bee28082fb0726092c8808d348727440469e42fb8e3227d2109c11b0b76205428b810103c225e4680860313e6084c3de89f48427342c38c8d130f6e1ff44fc413b8df604ea08dcd070236070e9288d688323029437d85010fe2002498c411b84963582047c4c927490206014811b038604dc014811b03860ec40c88081011e4f8c2c08b1d05f6078c2fe83b32885023e2dd808f04ba076c811840b0c02455c41688d9006a4f8c0ad82830b02140498c86f90426078c11a4213a7c616142c48b1d0a2601e492280ad0762415c81a8301067e0ce474290a3227e4a0c01884a70f3a113c3d48776811f17f41d8808f04260e4c06c854926110e4e984882d11b214da109c3b10a0249149f18585006a16242c08b1d0426415c1809309105a20cc46c8fdf0cc23a1459e913f0c920fbca8480210372168492985f1122e1ebc3f0854b241a1eb21c3d1b1105a1ebc46c815c811f4f8c2c285890b022c742899245015a14042fe80831b7206d40b385a10ece078c33089610426415c180833f06723a1489f864907de542408587c3089a05741b88905011e49c2041c4f105ae0c241d284a90df2152c8dc852123ee1b4446f859f0b8d02062b98b1d00b212bc9f1858901020bec1c382010cda1192040c57300b212bc92893e30b12160458e92450a020e1c1418081006a547c37c808320ae119410040838cde0bf4180833f25fe491c3f240818c06016425786210a02372c05481a703ce27243b383b3120a058428e885d0106021404092550726005c00c90ff1bb50e9627883091045064628b805d03210bee32c89610426415c177833f124624cc47294430bf6112a0f6c6fb289a239446e893311b2497c2c082348323144c03c92450b762c749f1858903da205417d83a51eb2199c0c8828301b2102c2a491568817372c62b8db8832316ec0f080ad03f623b447486490c9a0e6494182eb081606440ca84a700610ece22988dc874b2c742899245015a13c433088ab17d61c648db879d06dd0c26278864f0909)))) (q (q (ReplayFast.packedGroup 6 0x9427f801b005200ec25e83b1248a144c03c810911261f4430383650a96157c2b681f526ad0d9630387d1268601e428984f5004a467c9528bb083eb2ddc37c874706c9006e25c81250052145c00d8015267210b428b8015097a180427f93db11be23747dd81f50a76270c26541f5897a00ec45f84a3093a13fc28b8015092e07d42918e288a77014405581c51fea030c26981328a4742ec30185170b4e3f140d392e726b247121f8c2df04c10cf63b188d90a0202a43748cb30c1e0fc200dc1251e9a145c25c8125005212f430084ff27b6237c45f91d5067a041c7f985230036132a291c029024a12e428b8601067a179c8bf85231e8d0cf625e84ff27b6237c45f91d51d3612f427f93db11be22fc470882509f201442f38f470a4608b40e2833d1fea0b7c02f92d715a241ea291c4bd007613fc9ed88df117e128c31081bb1dba42ec27f84f9092e169c97385cb0d021ebc83341f583ea3b7200dcc1f183a006c74644cb84ce385a25cc1251bbe049428b8601005212f438484ff085a290c37a8b35002a188446f82b9105e4d4c0db9524895304442c144a78e3a1f4489a86070d9e4b2c8b185d90c2e4b6a252c4f70b660734956952f0bbd128627a8517004a12f459a93db0572237c11c882f0fba4d4c9f29567036e518477e43f1a03e1c144e442658fa212f413285fb27b649b459a422b8e32491427a80ad045644c2092c02907e20492232c8dd1966558c66d43f1948612f401d86f511be22fc250854b11c2209431087230c0e148a17ecf6b053f00947b64201912608044b0414d81da02ac02883f1074104960a683b1024a00a4076934305fa144c03c8893053d080610083a912810a7e5218621053e1a6a21ec493086f1c646e143f180f201441f8907a874301e428989611762057cace919486930e844b0425990a23a9a0a6c62f04b20494014814d1ca613fc25e84370692271c46f88bf165d0d2616c803b097a145c8bf89c70e3a13e424b8348886f13fc4288e15087a394401d84bd092e48b437d898926ae237c470854b217620944758437285e38aa21bc4bd1312238441288df117e23743418497086d10f625e887711be237447088bf104a394425e8497245a30dc3418e25086f14a4005833c87bf125c9ed88df06bf42ec2d389a525cd0d2646f88bf09461884366868125ce389a19ec051134d0966727814d974200a2092c62f024a053401483b1067a1c247b593e30b0a162458e86610cce144c03c9245007612f412c880e867b04940a680291bce37a425e860300761c6427f88770b424aac46e862111b219fc431833d28fd096631087190d36122c742903508f2084a092c029097a05ac6f58029097a05ac6cc80291bce140401d84bd0bfa4f6c46f88e1117e209425193970c4204920a6c029029a09641ef8dea829b00a41ef8deb00520f7c252803b029a12f437d93a118c10536014814d07be00ec25e82591c1a377431692aa829b00a41ef84a5006638345ea8bd91b4e006c6ee4033807612f424b8c370d061bec4c48dd91b2e2ebc5d98c6126ae237c053814d20b2227c2df86b0805300cc0148f48868f126c24c8996805312a401480331e990ce677d800112b900ce19c80331ac508aea3e864304550b6e34186fb28861e4c46f88e720b221bc16d86ac867734ac300834886730ec4019802911b6359a095cd0102563452019c3b10b0e00ca148c6630e1e13dc28880ab1fde074c987833922a23f2c21b84df0ace18443f9905a8297015427985112afe3eac951833a81a33b8462b8e9e806700cc0688029026e3d7c076936f0a2626dc08b403381a200a41d8843d08ca129c1af814b19ca39b47ce8ec100c2059c38c884b0c0200cc7c6414b829607342d987f51ec1052e1af8a13052214048a6883b107a20fc42e8825120e052c1a3913909710d1e75f8c290ca1052e1a380610296059c043828509721c642ad884b02ce01843008c5709ae06cc77b44b993563c0a0a5c5011d7e3a0438c860102961f843e88607100512c638c8546894f10f47af4465887a392c33c8f62887b10f402a87f923a63daa21ec055087a1fe4727443d80aa1fe433c8f6c86bf01440e98c971ec10d1e01c80371d21096e1648792830720d449391c10d65034631780290762060c12d80d0868b1c743038c9a84b73d8c28980791ebe4914056825b0e324f8c2c285890dce119433f82b1068d03460c180290762378c1a28f9b1cda140c03081ef01a2532c41d81b70362068c4178f8d1d823c14857856f29c632b4ac18f9c868b392c1af8344877b10f4402435f9ebe0d7c2d843459c96378c28b8101068a01841de8f89198e31743288eb31e12473a1a2c501006a12c47358e5f0d061bec16681b7094e426498c86210f5e17ec391869b14660d1440544b19ea60ef60db81ef2995060e0c18029077a12a61d888da877b0ec425492450a2601e49f18f6b097212c42c483bd068f0d1c8a044b9856212c638c9070895309647b643a392665584491418380520ec40c183a2894f14ec857448d85960b34798448583624c62207c4ef0af2455484d85e083070ec446d8e4f1bce16c437d90e31e86060c51842b78f060ada1d1c3a311b6103a232c91d25461cca207cf6b0df2102e32288ab09e2419433a87810cc246da1dec645287a4a8c83943a389fe0e8c8118f6b09de) (q (ReplayFast.packedGroup 6 0xcc4177905703c61804a2d429d897a4f5c4728891216d0a4618b810926860bbc87d42398036145c0128291053a08e417a84bd1f7e42ba11cc03b097a4f5c263875b11be0ae416082390fba392214ec2910a260a7427f860109410b4e3109496853b0a4400d803b097a4f5c3ad88df05721f4411c42918036145c0128291053a0b4c17ace53007612f428182f5274610e446e8319238d0bd618e8327107241f2169c03b097a145c01290af105a20c47dd882505a639dc25e946d215d0b4ea9894f10d850a7625e93d7098e237c41793091c9d0a46058824b803608ae18b851702120c5c28b863a83eb07d422e889f0dc61b843ca860d239507d63bc877b0dc9037e01581250762037c2c381898faa12443918607083e47320aec4f505ae129a06fc01b1a0e0ec4014801b024a00ac06f8497014a01040ae84ff03122e746938d8d2a2e25c46a487ed1b1e1bec7c787f1263235642cf819f0af644720c4c4ff0082125c0dc93752a3e20b441981891fbe161c6c8813b1a55057603c80cd0a2e0ec4014801b024a00ac06f815d1b1a017445d94b082bb00a402084970bfa4dd441693e30b0205741578029003604940209375078236420aec0a50a0207b4a8f40df9a0e145c0ae81010e320b5c24887d314e2037c9b2829c82bb359c9f1858100820b5c28b80250bfa06e49ba882d106623647ef815d09fe1684929854928fe272443987190f5e03646a68d3f2596437a0aed3e30b0a162458e924500820b5c28b80250a02547c37c8c430cce19840ae41ed91b2132a0aec2d709221f4c30e821308e640dc22687eb13020e0c698412b8e1e454a041c0a91a8100ae09283b10b0e020c0ae81250256006c0148d6109ee073443d849d005635a46a782c90c5a35ac37d81958d0650a2015c4f7039a21ec2d982d90056065c915930108e20fcc0ca873b0e8e2d8c90785e282bb05743178124835b157c0fa415d803635841d880290036020c095815d1a0e35ac0db9353105e237c5dc8d6882bb341c2d982a3170207d2095c083024a006c01483b1025605746b081ad16ea1fb20d6c14d034a34741488503092e34c408689a9122a1a043878b7882bb0ec4014801b024a020c095849702ba2e145c48d4326aa35f436e80a90c0216b469a87f100a2074c64b8f5882bb35040a681ff1ad613fc24b81ed28ca06b40ae8b7b16fe1b720f6c1a500a23fbc0e9930f192e0d3468e81e505f62b0a0d6c0a903da34f20aecd17237e34a20a6c0ed022d04ae09283b10b0e04ac0418125003600a424b83b102ba08ac0d6814d1a8508ae6828d151a2602a40f6c5ad0c021fc20d6c1ad26a620bc46f81ed1a9a2ee46a541eda6a620b4397836482bb05740e182d30742341a0e1c4f5094d04ae1578083024a006c01483b1019a145c115812b038635349f284ff0c0220b446c957127c505766a18d0b029b1cbc6be40838036359c092862f01060bd4092801b00520ec40a6815d09fe07b46c88d7d174e2e8c1918d2a83db125c0c4948b11ba00b468e41898df60eca0aec3b10052006c09282f50106053416c822d09fe0d0c27c82d90c061c646988d1d014e1684805414d82ba03b40a68d6b031225840f1851703da4cda0c4c2671a61053690b814c82bb03b416c900d003a491428989610312224c0fc843c8107006c6b381250762161c00d80831ac2049400d802902ba0d9c683851702d6092c99b415d8036341c27f86990376180c00d802900824dd4a8f882d1f7623640ae8d2b0e0607a42d081ef1812569449b80d508c61cc20aec4970f7a3472041c1250036145c0ae80831afa01747ac40838052145c092801b01060d9a0aec01b1ac2006c68381bb0c060494014804126ea20b446c84ff0b42152492985370e320cfc3d7815c89971684865852886cf06ec3018d151b224dd416687b7106620bc44c8fdf11be0d9a17ac01b1ace132c00d812500520ec428b82f50ab600942b2852316e62dbc68c83231a9515965c587ec8ab70bd46a084971ad634742a3c7bd08b1148e28b80251ad2347498a8a9e85eb03b417a94771a8235ac2d380a90c06125c3f88d688997006c26580290a2e077c29182af1a82341c3978d6a8a4704040ff83a513c5070e28b872f0385132e9e68d79034a35221d0c1ad008231cc05c882d074235020d6c1ad1a8112e61649580885b22f48af43a19fc634721b2cfe31a550cde2c2832b8dce525a08dc05f023507d627a87d10492525c303871505721aec12f41259abe006e00d86070a2e07d4092808b0052127427f84bd0df2147c4708825065633fc316803b26ae1d8c2a58015020e167453a8161277e0234032887e83eb1c54092801b03ea0cdc28b802909fe041c32b8f471fe63fbc3e884bd07620d942a59427118223849ed85fb079e15b42af839922c640dc4018a7714a21e9c3ec436580361f441d88607079e501c8b19210866f00a400d81f50e2a1f440558517004a13fc1d892450a2603042a59427118223849ed85fb0ada157ca5f880316ee1d1c3f740c18fa20cdc0e680c0866f1f4401d84bd0c2217748ed85fb0c42194a060d245015613d401d84bd04ca188425188c111c24f6c2fd85d9259616bc060426581561b2c16f80c1818202fc1d041f5824a13fc00d8029097a07d419b87d10a2e009401d84bd04ca1be428f926d0d3d07d605681250a2e) (ReplayFast.packedGroup 6 0x19404685e70106002c2fe819a811b020c032800b018217f4046819b92fe237c85d819a8183020c00585fd12fe237c85d80c1033721cc69840c18106002c37f85fd12fe239c43788e511220194060822d05720cc46b040c18bfa25fc473886f1a8254e46b0408d8a2e0c5c083800b09f23fd46b3800b0dfe0f6468e408380ca002c28b80250d32049401582d50bce02340418b97173653a469386dd0e3203046a440838bce0b5428084f90016145c01285fd0e32020c55381cb004234c40da8d1d014e402c2cf819b08e612443e988048107002c2fe850109f2125c2d081f5036a020c80541f59a2e151c69640c1839612443e983bc811b144c03c80ed286e072c1a440658016145c0128d6b01be0c5c28b810900160094413860110523472031c7d1292e235438a86430c6e0ae48b1912d04bd002e00d83170a2e002c060808d00c6041c32b4063811a0304031800b00360c5c01d84bd0a2e009427f81071fe607d42518621041e147c47288e11122209478e8065185a0d92107c01f0df20f3a0fac4bd18e905b60eb82e10fba1b2c0fa91e28183002c04680c109fe33fc310871502d9030627f800b011a1be400f816d018207d62899245015a1b9c29f93e282db1f4427a801f23b6137c060854b284e230447093db0bf653d413285de811b08e419380638036002c37f850119fe1884aa4400b8472006c18b8517041e0ae4005806302da07d489280530522179c28b8025011a0a2c12584391ca5092e28b8025063a2f4c72941f5807612f428b80251b4e1e5c19e84a282db002c00d84c71c9e006c28086ff097a00ec9ab84c700c6002c2aa816d0bce38520b6c01b098e002c11c8d9880c7002c10780630522145c012801b00ca0ae411c8317064e031cac6808c80cb0a2c15d80651cca0c7421c408d897a391474c879723a901965e982bb1cc9018e11c801b007612f428b85010dfe131c9ab80630aaa393a031c2b9062e36640638e148017145c031829f00c6002c28b80250496179c12c40638016083c00d86ff0a0233fc31082b92349002e28b869900160bf4005820f0036145c012806300ca096415c8123244613e428b8025297a180c323819f09fe0f7a032c517004a3d6c28b802505763c72031c239064d002e107801b007612f434c85010dfe4f5c67f935711be23944708933104a018c0b6823100ca1d8c24b8c951d46489c0b385510016023418c81f480cb019400d820f00c60ae411684bd0dfe00ec280935719fe4f5c17d88dc82db006c10780631eae0aec78c406580c608e46f34063897a006c37f850100764d5c107855504ce018c02980651d3a08c425e86ff007614049ab854d0aaa4f5c473886f11ca24cc4488cff0ec6188446f82b9062e145c0128699092e3054301848128b6078c82b82ef06660a1413181f5061a11a44d6406584ce018c911819f00361bfc2808cff0c42083c25e93d709f200ec9ab854b11be01e405682b90a2e125c1168cd300ca0a6c1844065a7ae239c43782b90c0612041128161225209343ab40638036083c25e93d70dfe00ec28093570a9a1554470882519fe1d8c24b829d067e30846128e8f051630d43138603011a002c032806302da2c7432c8464867f0aec745429d8036083c25e93d704ce13e428086ff19fe188446f82b9092e0144116841b033e0a74300830986be3b7a14ec2b9092e0aec767860306bd099e28b801b062e042425e86ff2791083e107829d06120a4411c801b062e12f428b8025020e0cfca1b85e70396099c3cb91d51f8a3a22184c01b097a131c14e820f04720c5c28b81071b320b84516429d841e0a7414883090a060d0a184c51700360c5c083802504720cfc7f984bd069e147c47288e11122209418483658a2e009473283c91c890d3e28b801b004a12f41a782670f2e475475342678a2e00941338e22869f006c01d8517062e041c0128239067e12f48bf830f068628fc19093c51dd10d0e28b82f4867f12f46078da6861330b478e42f5804a394a14ec01b097a4f5c4728891098e083c11c83170a2e041c6cc8ff31c9242dc71b420f8472006c28b8025041e0c2414e8e0d05c213fc17a8cff067b18848d242f5897a145c01286f90fa646949d78621118a3d0a14ec4ff06120a7467f862105ea092a14ec01b0df20c5c28b93210c420a74170940e8613083c00d8517004a0c247c8833d09fe120425e8517004a147c4728891066a0a1414587571e850cf610783090a2e009400d86f90472383427c9245062e007c58e866127c6290c2c286210492419433f82df133a401c1a787ef08210cc624095328613006c27f8317097a271c46e88d9248a007c28b8025163a17f443186670cc24f8c186858506110c9e28b8b988523145c14f420f8472006c28086ff19fe1884148820f1bce0bd617091a4841f006c28086ff097a33fc01d9357052218842aa824b05c2179c27c8603041e3a2c911897d033e0f7c73e420f8c06083a14ec0251fcd0a4600d85010dfe33fc25e803b26ae188411c82911bc213e47ab85550c023a741078f1324460b7c0cf81c507be3b7a107c4bd27ae238441286ff0a02125c1458c35215a0234855800b041e1324a904291897a006c9eb88e710de239444886ff0a2e0a4414e82f51e320b7c240860110010bd637f82f485f712f424b8ee5192a180419e42f58902))) (q (ReplayFast.packedGroup 6 0x18426b41039022152c7d586210036002c01487010c45034608d8b1d27c619840688581001613fc922801b00521c04300944b11ba23644e4933b1dc103460688b1d055e046c00585170f0a006c005802909fe4e4446e88d911ca24cc3338659024a040c6284125a7c616044e4800b00520c5c00d8f9b1e0a273c91488631f1a078c4be81cb2a6a134c0cc40d1963a1984157811b024a4f8c2c0865909fe1804005802900364e4446f88e511ba4164438889101a22364177905703c617e42f98779099a16b42d585a90b76002c014801b0e0205b415f828b21161ac435794950c4905b6005924526763b4a092cb1d0cb20abc08d84ff001600a400d87010c02512c47288dd11b20344081c2ef10c63d7a068c9331122002c014801b0e02248c22240c9939e06ec49240c78e16022a046c00b1bc600ce00580291682006a015d44d1f35008e230802a80370344011801b011a4a14019408d8036008c0199133003e008c00d8033001600a428b8025011a34546ae94a1105e237ca2586f90fa2114a046c023018e006c0198517001600a418b8103004a1bfc06482f3061e023452383531449032627f800b0052346c6808601257d006e0648023003647ac019401b803e008c28b80c7004a006c092414d801600a4290897f0a0634aa092c00b0052348c6868d851b02355437f84ce818f031c068c0231ad1031e06380c9a3a6008c01940c7804603246b4408d9a0e0af46a740338016358a011c0c7006601543fc80c7006613cc0058029062e0644005802901a2008c7288f6f011a3daa019c517001600a418b80d10206008c06380331ca208c418b91110c9a134426a81250e161bb2092c317061e049452286311212516452440338046145c0058029062e03440818b6b05ce39440a68033218d053618b830f144a04961798f6e8047031c278801f116a1914455801d004615c42b082b703165452068c0c701a2046e7d58b1d0cda1152068c079001600a418b8517021222ec06840df9662021455740d1862e209a063c00b1ec2037c063800b0052046c911819f05be08c40688f5f283243aa068d4d9039a034206fc00b1ec2145c0058029062e037c08180251ec61bfc38a8404818f002c0148125029a3d840058f1500161dbc005802905160c5c28b8025102e1bfc72580612776524441e82b9104a031c12081671d3d053628b83811e2a0a2c31a8f630dfe524472541258016007c06f8f61001600a408d8f1527c616142899245015a0cac14584f9248a3d7ca2688e511220924a4a82e11ea5046e28b802529f9037e0058f610193002c1158028811b17f418d401b8e2a102a005c01b0016049400d801f0b0d002e18b800b011900ae28886631176046c8c3401b803600ac6b540c38082029424b81b9260e1684929938f105901960e685b30a5e4ab200dcba1001600ac00d8065062e023628b849d0651019628b8317002a394a019c3170a2e1be409c402b8016145c36a8501006600ac18b86ff002a4ce406182f3011a13dc7f78065039a4ab4064802105722c5c0f1922f061e429c82889e9042a274a032c02b01860bcc18b800b0a2e005499c80650daa07fc18783a5140102360618065011a359a061c02b062e002c28b80150185030644f859f273900ae015812501821b540c440c180ca359c060808d814e023437d8683092e5482060c0c10187019468e40c1805600cc09282d500ca03b49b7808d0182072c06180c9003a13447f482ef2a2e510c1d188e4818300cc0a68124811b0234032c0330a02002c28b84bd0076006c9eb83170dfe237c00a935720b2152c99c8065018213dc06f81cd29b603243d782b92ad5037e019851700360c5c0059339002a019434184bd27ae237426384970dd2389a060c193097a00ec28086ff26ae4f5c46f88bf20b2131c0608e4f093a27b42aa853b2982384a032c4bd27ae237446c88df0a2e0c5c37f84c7093a037c03294d081bf145c00a850119fe12f401d93570ec6125c42786030a9a388406f853b1c65037e6058c0710ba4b9c0d386890d162444478925709522722060c683097a4f5c01d85010dfe4d5c46e84c7092e030406f86e91c61037e24b922d0aaa3842060c193097a00ec28086ff26ae152c9eb88e1104a237c82c84c7092e393c91689ed1c4a23ac71540338066341c06f850100822c5400580331ad1020e9f281e508dd00ce0058517097a006c18b810900660196300860714dd00ce01d84bd0a021bfc9ab854b27ae237c82c882f0a2e0c5c00a84c7092e020c03280c11b46369442795530065030628b8317002a00ec25e93b1261639d2046c00b1ad101962638517062e005437f850100ca368c6d289ed1b39020e041941d22ae3f4c73a40839b4636949168d9480cb1994641400b8a2e00940058d6b00ca145c041808d0cae299c170801d018205b4a718a1b0b1a041c3ee87190bc612d20b6c065010602340b6808300ca023432b851701820c5c083416d89620492060c083011a0304a718c1714350306041808d00ca007c0b686f90bce002c69890171a81023604180650016145c01583170182041c04681cd094a4ab42fd802112fe2c5c46e81e31f762eb468e40c18a26491401583170106019427c80ab003e145c04685b31846139435e868f0d2240c4a6d408d80561bfc0058d610a2a3502041c00b1ace) (q (ReplayFast.packedGroup 6 0x2c28b817d017a062c08e91df0322366ca2592af187a237c6d394ff1b2d06460c5800b032210ac6ef418b8016145c0be80bd03163664005819103260b3c0f7860100160acc27f944311ba3eec26e80d48327002c0c881ef0c02002c37d94431df6239c02f886f0a36409c6d681611bc206cc10f418b8016145c0be80bd1b32002c0c58191a55e37aa0c5c00b02fa062c05383fb0c020acc27f849700461a0c37d94430fe2548477d88df11ca23842d585a9001e017c82c88bf1266400c9b38191179a37648fc8db72586064c35641918daa06240c5c6010016145c0be80bd00fe062c6cb8d9d0c5a096c95795468317002c0be84ff031606449578e0d19422f641918dfa8323029c24b86830df654840c8418b80160acc011817d062e1d0c93984ff0b7606440c5862d032a1be434d867d0c0e40643338661290a107c93f8af4832b062c0058efb2896003c02f88df200621c49578dfb1b760b241b14191801607bc05386010566125c34186fb28861fc477d88df11ca23842d585a9001e017c82c88bf1266400c9b381910c5a12e496186ad177636c40c9c55705661c8c33e895f0cb222820c8c60100160acc6e98dab0366221416d418b80164abc6ee417d8046378a046c6030e0202320b6c0f700921cfa0a6c2bf05863cc209dca530cda2952092c0231e91047e0e685de8237017c62040d181ee13dc48640c98ada55b2047c4172895008e00592af004500ce007811a806318044ae4029889210d2011c00b2242002c8eb80310a2e008c0188517005100c600591d7006200cc7b540318016475c04781b90c06002c27f803300e601fc62482b3213e058401894f3007e4c1ca8f925310661be43d7886b1fbe08948da847b0a961fec26893df101500c600580730566400c00580730566427c624808f0372180c07884ff020600cc0688125006207fc0ed8c3920822afa018c00b00e60acc84f8125003e1be433e8667056e05d40be83bf0192312405786f90016013c941848b00622d6c08f913e824b002c2c8859313262c9a068c6032a3e00fc2f6408f8016040c019808f23ae383a047c00b020617f427f8033003e475c00580f100e60adc6d2802d03de219c46e944d0f7a004400c82b30dde493484f85811b9605840648b27043e2b8c26881bb1b721fec2b48f58806700cc34c8517011e00a60688029020903461e2800a811f002c04780d1024a31247a14125811e03440198e7703de180467e800b0206383465084ff00e601fc99882cb105a20cc7dd886b03d248e49d282b3001e427c0b080c90446188408dc26d1f610346047800b020600cc03982b70a2e034491f8161019218846f386fb0d061804a25942911be4d2c4178e4f210228a4751857d1dc90346068808f001601cc159909f0192188436f8f1881a3023c00581031bcd023e0058033011e3124068800b00e60acc84f81610c0606e4ac194ab106621ac10f81ef1ca5023e0058c49011d040e07b87b881a3180c65084ff003e002c03982b700fe0f1415980f7213e551c5ec8161019207bc1918dfb01a2087c434886710d642ec09d910681a3192431c819f036a069c6dd8dcd0ad231bc0b8408f89fe1beca4588e51266237c82c90bb0c061bec34c800b00e60f1415980f7213e023c15c80c90c4246f479987230cba0bbc5838922819301cc622408f80160acc442879280671a64005851701e2008e011808a8053022c00588111f5601cc351866d213e163cabb402380162c749f180730ce219b4823909e8037180c706400b8036002c0198d62803713fc0478bbd00460324005802900360b143809032811f040c08d808f004600cc00d8699001600a4068942322661884494833a8237008c058800b024a00a2081c033174a023c2fe88db1b1d023e27f808f001600a4011801b058a00cc38083170a2e4af495f9391020600f446f88e5099a167c4179059112224cc35786b1016e1d742e1819f0316046c177816c811f002c014802300360b140198701029a237c46e882f20b23eec97280b5016e0004047819f099a167c35885c303163f6468b840f1a4d062e69f840f1b1d023e005802900360b140198701029a237c41780b500120294047416d816244da08dc00b0052006c1628701065e23bc4914103801600a400d8023257a00240528033011f1fc46b540238066023c68380550ff2008a069cfbb0785008e01180d18066545a011c01b001600a401984ff2722237406980d101922df45c085a10045034e0198d1c81a303440198d2b0206349a068c0330036002c01487011ad617546b340c98066359a047c0330236341a046c2c3019100ce068808d02da2ef4068808d02da198c019864d0e1619d2019c16d01a20234019808f1bce461c2c088bb00be007428892a30cc6002c014831701a62ed434a408f81a202340b685112546461c2c086630066062c27f800b0052006c3808ba91b46365c23085fd0b42513415f828b11ca237444888d9011e0cba0c5c2af02db0344005802902da00cc0c58d990c020c6a0c5c01b001600a4380803301a205b42d88da682db002c01480d1024b0c5c0d540d181a2006c00580290e0216c2068c0d1024a002c7254125a50a13cc0058029062e064406892c51022152c7d58621001600a400d8701062e145c0838fed22ee0ae40cf823f032a3b2c73b81670c02) (ReplayFast.packedGroup 6 0x21d40208003001601fc3008f4119e633dc163837502490226044800a824b07bc66193a5024a52ca094c8852441049613693d28187000c7a7800b02da000c6f4408f81ee1cfa046c031092e000c00f85871c1e1ef411f408980e622ec391818a8063008c7b08003811a000c3c6808d0006007c020800b0a2e02f401880b100fe023c02682ad00e64abc15b8c3d256204140b0808926e605d427f81250df21bec28c867d1242199c33080c30d3638d481f848b2962192c151860724c504961ea8e14811f02340058517000602f401892af011e1004094408f80164abc28b8003017a13fc0468041006201fc1599373011e3fc4a538e230c5a06440d89221263252c408ec6f90315023e0468003008200c4005807f0df63e3c1ea94ea800700c404680b10046002c28b8003062e04940368153275a22ec0478ec10c0204720a9c08d00061c04047908902a5023e27f808e82a7023400182c50062008c005851729424de4a558f3528723a42092c51700160c5c0588023020a568427f808f1c350476005811d0a262c9c02692b102ae1a0c2808023248a007c16280a528864af446f8009105e227c05b859f024a067c62a845f0ba504960118e9e823b1404047c03d1629000e018808d0046002c03f8517011e0474078866927c613fc001944b0b02180446f88dd105e236484089c92a81047600580231caa13fc15293731c36180401e81b126321bec1c7408f80620234011800b0a2e50ec08e80f10cd2023a08ec00b00e60adc0118031287649cc0468e550c024cc441788df28861fb4736403180160474066808d016200c418b851702490476066808d016200c418b851700160414ad080310a0602340118d77162900c604680cd0162002c28b8031023a04960828c3c823b00c400580730a360234018811d019a002c95780730162145c91f81610082140c0f78601154a3a9c37d951f26323a8c0db81891d3904760058031009a01cc04692b102c2146c30080232b323a7a019c1b1104100c60468033024a01040a982cb023a00c20a9c0331e21049628b800b006602340118f21076e4cc2019c00b00e60234281812505664abc0a982cb266218b441788df2006064429086f90066062e00582b300461a6c3039485031500ce998882f11be140c290882d1f7607a4419886b1f1e328431682cb001601fcab981ef0186430c9d2822119fa00ca0c8c00b0566023404480230bf6146497587230d361ebc0c5c803083e4dfa0a9c00b011a049495782b300e6008c8018153277a20d4419892710d63f7c0c58e99036221cc0f786010e4608847a193b908f6181c596418ba3ca002a0a9c1530df61a9c2468e99244206247a141538082140c300931903623a2a092c00b00e60234281802300fe049415992af02a64cc4416882f1f76237c30094430a3a130480181ef24721a6c4688ec1001e01a43108883154a3ec40b4829482a707d430086fb0671049604680b100463332046c00b0316064408e808d055a04940a988ad0046002c7278e4b2896237c85d9373032721cc70a4153824a02340c8811d0316064c00580492562058445692f10c02512c473886f1c921204a9c82251c4e06cc0a98e148327062c0c881250a2e002c1118192824b002c0468191023a062c02480cd024a066421581ef1df6512c02f88dd1f764e9495792b102c20ebc0ca910f0a363a9a0ccc125011a064408e800b0316012497881990c0207bca2588e710de4abc9588f5b02c20e120ccc42b0249047e27b811e824b140c0468191023a002c0c581250332180429088df11ba42ec0a692af050e330465088a7064621cc2688f4724063ac20a6c5030c0214840a688dc8333064400581990322062c04692f11e8e049424b80a7019a047400580490c0207bca2587f111ce16b443792b102c23b7410f815303663a6a092c191024902360c8811d0a2e002c0c5808d045606ac05e944b11be4164107800b0a2e02f48868e36845702340c8851700160494111c0bd1c8d083e9578e528357002c456819b8046392a0c9c023001622b472a41298046002c28b943b017a38e2046c191023a002c03f808d0c0207bc77d944b001e000446f88dd11ce416443888bf1f76236443793a5035610ac0c9819b057e04a20c9c191023a064a0fac02300164abc79c41aba89623740058199029b00b47a6408d811a03340c8811d0016062c03f91b3057218040f78efb2896003c00088df11ba239c82c8871117e3eec46c886f274a05340ca81990252066e58c800a83334abc7a841958046002c9578816829b07bc9d28601019a008c36a842b0f26205c3168f10811b140c0c8811d001601fc0c992af032a18040f78efb0a42003c00088df11ba239c82c8871117e3eec46c886f274a066c0cc814d02523d0c0468f308337140c300852111be416446e8683085600b47a384b91e49065600592af0316064408e81930a06033403f860103de3bec290800f0002237c46e88e720b221c445f8fbb11b221bc9d28195033205340cd81298c5a541412382432586133418f95a50252088a0cdcf3129c254dc76d81531d3106667948f470c5a318c12386b50842105411041958322047428186010a42237c82c81930d0610ac7a384b91e21064e28186010a420334011800b255e07bc46e8fbb102e4e9208fc5b3023d0646005816d0317))))) (q (q (q (ReplayFast.packedGroup 6 0x8c6cf8d9b1b460acc2fe85a126e6364c342869a80c7018c0018067803e002c03982b70a2602b419b93e280c700246cc402d8326393a015c82f00560b04101402b80463d4a004c00b0012556c001400983de0334004802d00d2145c058810500ce16ec031808926ea20cc435882d1f7606e430194030055022628b8003004a002cad0839a80d300ac0058073056e000c03484f90df2007c04482e10fa609242f18b568113002428b8003004a3d6c28b8003004a0024033811b00d200ac37c800b0112082c5508ee88113018c033811b0112002428b8003004a04740618eb88113140c04440c380ce018c0048517000600940618ea6823b046c03380630012140c28b8003004a3cc40c78e988127024c57c411b805a002428b8b230005030e2aa9269001a43f2034c06700c600b40048503019a145c0018025001637d408295a1011236ea033c5170006002434c811d05f900ce0118517169e000a016c0090056000c34c8317006600b40318703127223cc2819375105a3eec0f488d903de2ae411a854d0b05018e28b8003004a00240118f62805b002428b8003004a3db40168063006500b6004802b0df2000c00f8517004a008c7cd84f5005900ce00580032012002428b80250046380c300811b1c1a1684159869b26e6188413a8dba805b1f443038033094d002601580670012125c3de400980ce00b4004802b0dfe140c0118f21007e1ef40089332805b00ac01684970f7a019e01586ff001204747a6402d80561bfc004811d0df2140c28b8003004a008c005807f295a37b40f787bd0022006424c86ef0bde49342608eed1192082c1888ea90b06058c57140098056002424b87bd00d2145c08e800b0006140c01682b300560334004816b0a32010403584970df2009464c80670cfa3d5c3338152805b002424b802b0f7a047478c400980d2002401f802d07de4c1a016c023023a3d7a004c069023a00ac0118f350f7a00b4004882d260d01a600580032012030c24b811d00561ef46f3406783de029c0db92fb246220b4419806700d23eec46c886b01aa52cc17b86d90db611fc47a412580463c5208ec031000600ac08d87d10df2181c8b1801f079e033428b81050c0207bc50487c503fe202c0e791028237000c01586f9011f1f44303808f0067002c8b1801f056619f4405841f0cce49fc1a5402b8a06033428b80230016046c0928601005602c40198105257e56846bb81568057049408e86010236140c28b8003004a002c0158169029a148446f88dd11ce42ec437816d08b207bc77d887328b6017c0c485e72b2a3a220c4c517000600940058eb906163bf20b6cfbb0a06145c001802503de0ebc06a41698236049408e802b0a06145c001802500163e146fa807308b2522c0248ef511be2a9c85d830b10e63ac2015c517000600940118f7b1f36180c28b8003004a008c0058f9b1c0600ac22c804903de239c782886f154e516c7c641578a2e000c012800b07aa20aa019c0cd0a2e02c408285030006009400595a103de512c0198eb0829b140c28b8003004a07bca2588dd1f761062094d51f0c02121475641258856047408d814c8063000c38a8030823b000c08d80cd023a18040f787d10c0e047c0ff87151615047606680030a2e18043038715168d046e08e800b0a06046c09280470252547c15993730c0212147514129824a046c00580032012140c0668517004a1c6415993730c02148446f88710cfa19fc333812902a70b5c24882f90fa60c5423b8804825318840f08815240a2b7c5658233046e37841b18dac824b046c08e85030016049402080730c024c645a28c58823718040018719023504960058dcf000504760018517004a008c7b185030046030c08e803f2a3e3d7c281803f0046002c300902126323b840d890491d3d047606185030006007c0118c6703de512c41081b9036e3cd41a28f2a8237000c3e88607011e4a6453c40c38016000c804817c811f000c00f81c2811b0adc040c003003e1c54440949b242206b2031c00309ea002c1598719003e19fc25386070d76018a018c00b0006402427c804900e60adc00f8a670fa2525ca4d86070abe202c3e2841f049243a405f82b4800702040058517006202f40018e50811315548fe40818006002c04092af08563dba040c0031e9e002c28b8031017a000c728800b01020a94001811d01120204005860103de330c08d8aa4811302040058517006202f4001808901863692044c00b01020a9404480c30016000c9b98db88113002c0018081009a023c04480310aaa06d404680c381ee30f2047c00b0102000c0688de88113023c70540818016145c01880bd0006030c05880410112396c8ef85032b423abc0d8860101024c62044c0890016000c159811da6e63a92044c00b018600c428b80bd00064204419882f1fbe237c04492af024a512a044c0c3210220cc7ef886b105a3eec0d8800b023a0fec01880030a0607a495780890c0207bc91c8873154a4e9411080691f4a33cc67b816905ee3fda08ec0310016145c05e80031eb206dc9a98833105e3f7c46f811d05664abc9b9944b1c42049637c8873031639d208ec03100063d640db9353105e237c416800b024a0acc95793731d9a00b4a25811d1d9104960058031056602240948503006206dc9a9882d1f7607a4419886b106a) (q (ReplayFast.packedGroup 6 0x1be037835680e3405405b406f8e260a9407e850d187e531c7eb807100de05dc26a82fe86af1c4c07e82b30e860d5c1c543b79fc252aa1d9c2fd215d0e9638b94d68127120404943a39ae203e411f43a192e23bc2161c6fd05e6142424082c303de429a1cdc5a10c81023e1368041011d035618a80d4872714240f7914501c90e3e48180d2870b041c7f7811a8707069c0dc826686fb074c7fd436781f62e32185c1b106150d967de9330805f0a9c38c86470c520e7c22390f123e200bc815865e86c72124097435f8c5a4b0c164837c82731be409c43538d06537a1a7d545202502362ff808c813310fc04c41c1a48a2552098c1c102610d2e0e3857a826707140994329804a0ca219fcb4d067d032630380c882730c5c09c4077874e01da1a4c5b5282904c60228130826702bc09943458e563f52146c70f05190d0e2848676867f13dc2c5433d9ffe42ba19cc25f067207a219dc2c504c50ce60f6822304ed0bde85791671a5d023e061808f05ee09dc1324337994645d2069c50901a506f6163862b106a20c443a884d2a5625bc7e3803f03790cce35f853286630c3c50040398072018414591f481c32ac455684031555024e1fd81e5034a024c82e80e0865f12040f281a517562eb2195c28b23e50c9e1798dde863f45d44208933111a17ac31f40038006233218ec0032b0d0c6e00195928633000cac443158006115a188c00321dd0c2e00189c48613000c9a342fd8006534a17dc0030e690be6001912a85ef000c5c742f580062e42172c0031f450b6e0018b9485ab000c67542cf80063d5215ac00317890a7e0018e08853b000c5e4429b8006381a14ac00319dd0a460018c68850f000c636426d8006343a133c0031b8d09960018d8884c7000c7b3425f80063b1212dc0030985096600184be849b000c262424b80063dd2121c0031f0108fe0018f7c8473000c702423780063e7a11ac00319cd08ce0018d7e845f000c7ca422b80063aea111c003185d084e0018ea0841f000c763420b80063b0a101c0031a7107d60018db483db000c61541e980063aaa0d6c0031b1506ae0018fa08337000c649419980063bfa0cac0031d05064e0018ee28323000c717418f80063c2a0c5c0031da906260018f0682fb000c6a3416d80063bba0b4c0031ac9058e0018c8c82af000c7a5415380063d920a6c0031eb904a60018e4c824b000c7b4411d8006324208dc0031b0d030e0018d6e811f000c5c9408980063c8a040c0031aad01a60018f1680cf000c79d406380063a4a019c0031bad00c60018f3e805b000c6fe402b800637ba011c0031795007e0018e728037000c5ff400b8006395a004cde50007145c00180250012491400580f1003e144c58e93e30cc2199c2c2858900364dcc62a86710112415c09382e4803700ac28b8003004a008c00d800900164f8c2c28b1d0cce198492280f1003e55cc01681e30726415a016c0030012006c27f802d0c024d4c419886b105a23649f185850b022c743309245003e08842fc847b0fc2084a016c02b0065006e0158003003e145c012800b001249144568513163a4f8c33085850b12006c6dd937318aa19c4061401b8056008c28b8003004a002c00488ad1c1a168427f93e30b1216142c08b1d0cc2006c9228063003e06d42aa887304ea08fc47b86210df2236443185f10fc210442349382801300ac004851705ea000a011c00300ce00c428b802b0012000c0128023005a39b2018c5170016000c0158025006222b46f540638056002428b8003004a008c00583ed1c0500c628b802b0012000c01280311b4d00b660680808057002c280802d00c601a404786ff0c02512c95f88df105e420401593751e324d14751402b805a023c37f944b11be140430092bf0055023e005806900c603c4036802d0a02000c04780410c022c749f186610cce160438a811b023a08bcacf8129011a3d3208ec00329ae002a08dc06300164f8c2c0802d011e1cbc300804100d203c4280905f1de2023498c408f801601a403180f1005a0024011807f194e32a47bb93e30b02023c01f803d283e4d14754408f8b4200b40dc8603014a1404005807f2a3e4c1c9939253105a20cc26088d903da3f7c46585f10936126448b87e30ebe2442046c497014a4dd40f6882c805700b441790810006008c0058f151d3e191c156942b005501a6005806300da00b4046802d0016018c07885010006008c3008f490dfe512c95f88df024a00ac3e8957a80c7002c01680b10a2e018c0828c3d0c0214040048e471c6e1bfc95f4063805a002c1598063023a1804004800b1c9e4dcc2d0906d1c29018e0018719011d00b600480030016018c456811b00d21bfc0a985e7029a512c46f90bb0059054e034800b00c622b408d80090c021bfc039814d2896237c47390bb10de392401695390616389a0a6c00b00c622b408ec0090335046e018806280d3002c03188ad0012000c8048e4680c7002c2808003003e018c03483170dfe01cc15b86010236144c58e93e30cb219842c285890a4204748018c550ce2336c3f0814d08d2084a0a6c08920ad047603486ff0a02018c300852111be42ec0be8dad10e6379a08dc517001600240118d9f1b460414a45903d11be4e2c6c940c38112415c23b846908210226001801f08f211ac208406980c6002ca2e800b0012) (ReplayFast.packedGroup 6 0xa940b0811d02c604b4391867d0aa2155c24f865904820a764508910811f477c0478c3d011109060538cb2837b1a0c165932f0c5a3f7412d85550aae3bac35988cb0f1e256a0c1c0390299019e2ff85a103de50b40e440398072060c8eb8168807301c401e8061037a0a740d88167007200c4121828b048100e60de81570306059c14e80611fb200e441d882f26b6243c033429da3d6060a146c3af1f0906f60c191eb09e201a40b381bd20460b3a0c1c26304ba060c341935b039220b20c1c26302a601c489084ef0ad6508c89986210c72192420b82db05ea06b4040912d0d064204165818284cb0584977425d80e2049212ac0711ad508ce3bf8168845f27b484990b484070a6c02e829e826b113c2268559027a04d412e4199836a06620bec2e12b0905de19686d9066905c628381ef081e270a0a7c3750425052e89e935b03d105262c283488203139c080407180de4ea40384101a242181407f852c80e3052c0bb80b1004a01bc06681ef029e040403881ff02fa05240d190830311052628389e3029205c20bec6a102d1052601281d5059e098c2838159232605f2038c57300b2033408c817300e2067c0db81b902920b3c08d82370712270c1b2806680e304640f785070ae605c435085a10bfe09940a882cf038e32b484b808102c20b2c0384171a326046a0a7c177029602c4037912102e2053c10183830715053e0379121004a053c11b420380de44840a781891fc620b49bc933126e608fc152806682e301bc0bb91a909a615cc83c81790296016401280cd0232518c0b88147059e067c1e9900300be48e441d882f016e0b3413141f78346464a0bbc14b255e05dc350820326b61eec416417782964abc10981ef0a0e01bc0d89193177a046a0a7c06f009e2ae42a584ab09a23ebc2e8414b80de052c962814b02ee009436a829b053a0ad411c850703de16842ff81f704ce0e0c0a7826d00c2270c8b5883f120e0c8c7ed414f847207dc1c18267024601fc2ff85a103de141c037849d1fc64e24469842111ee088442e8c6b24ba0f34a19875f001a053c37741f7a512008c012829b00de15cc02c811903ee09b44e190db1076160485d8349285e0b3c34b81c702920e343a88639095d07de012829b00de518c167942f217610820a5c17703ee08bc03788110a96052c4e1883b2176217411985ff097631ac0ca423386f6082a0a5c06f00fe009406683cb059e08cc03788110a96082c11a81670366052c4e1800306c508ce25d825f044607b4191422f83ea12ec11c41f782ee01bc28892a3255e09b417a811b040602ac02a84f310223eac0da957f0a9615c48da92b311ee3ee459e82fa8333069c0ca417780de4a1400440c7814e141c86983c080df01bc14680c7255e033405880ff02ee0c0c0cc4177860608ca063c06f051a4abc1ec81990e26539418b80c70a0e0d2c0bb4199818e03341c081ef0a0e270c8c981f7107606dc0d1822f105e0b3c0cc90af04aa0bf21ecc06f255e0a3428880c7024608cc38981ef29ca36040dc85ff15723214453886711ee088410f8329a4ba0f343af814e851b0ca4957806f051a033405883d886071c44a0d428d8652031c18b80fb02ef1c4c28892a31176198c8c3828d004e00742598303205e42a4349904d02ee164433a8771028d0ca61f78328883727ac80d89f6869f43b41a7441992e23bca0b9d24102e6321a1b3c60b26d203fc0bc859a86970d9c0fb8cd880df0d2c20a806f1bc50d2e037814c8287134c1a5406f80de0fbc0a141bf938620ec8148051007615bc0e9930f05720b44034862d1146064a0a1c415065101be0378143037d0f0624b9170837f22dc6f341438c120022037c1bf08561054215841900de341c0a180c702f2379c2ff8dbf204a3f8c47b926518d5050e6f480c70286379c1e081ef0a0e3d1ca1788f711b2106a0a1c11902f2012c06681c70d2e110490981430ac62edc966875080df10ac683831701f601bc063442b80120ca40b480a3018d10860f78507120a106e29c92288833182406380091fde10649579338883303dc0b4440f8bfe433a063c0c7037f00942868be0818f031c74f81bf081e105e0308cc2881f06fc063814d0a1a182420784bb1bfd103e276893c818f06fc06383ef00fe1054066840181fe4da21f7c31701f6161a063c213018e0fbc07d81570e1e125c288866325460a3481786810cea18840a98c8f08590fbe30483ef018f0c5c06343ef8c1203ec2c3815686f726ac0c441bfa55e358c9578d6906f6103c9578405037e105c69883ef08020b2c8228d66880335442008d5887df18841f74417a55e0c5c1b38586881f1824202440b92e23b42200c5550c350dee1bd841508090dee9578d06837f50142058405255e358c6b48d310802182496e88331fbe20b424b8d67037e1554910837b191d100669985110162033407f9077080235c2205c405255e102c6b1840f082b13b4662440f9a061444200440b880a4abc3048d66880b4abc0b44401914e45f2120c2bd0d8209021f9c16d030a07a21f7c6630e1a19d21f6c70d209a135428686ec87bf4abc1ecc0ff0e1a143433188bb132a01f488c43d5892e4b621e7c5b909c90f2638f80fe878b21344cf43c3858a3dba1e0c7a31bc10ef616280088717068c0c44357829224c4a6a42ff815e297a0bbc50d12f5))) (q (ReplayFast.packedGroup 6 0x414c7d88835105a152c97e8875000e0dc40a3811925de063a02fc28526e6003e000849d00de003c7538001093a01bc020805f28d2196412285810a16003c0508089190a3ab2044c5090082003c179808904b63b22050c50900021274037804100be51a432c800f09d2539437c825505e602244b880e51d0e210417f89332901022696e936d06a5017e0078339041d016e302901c8003016c0008071001e017c107822b01ca448441d820b105e2ae412d94ab0a960c6c162888704bd017e0668001016204140a68179009646a42b984af09e20284339808a80b7033400080b1020a141c00781e9049607bc243903d2782022402f819f24910006038807f001e034c0f780b315823dec02d81b9157217fc12d80670002219c47b86ef252e0ca4110405b80b62b047bc8f770ade0572069c05b001e034c08082bd02b2448474f4159801e0b1c979854b15723b248f58e94820300e402d80d300e2003c0808159157252ac2a5882d25e6019c76041599d92475c75e410181a6003c890877f1d7d034e0ac80e5107620bc56094a101a620bca508ac12aca2b040bc81ef1e2a1cdc96a8f5f02b63b82069c0b1016e52ac0d181b704ae3c5202dc507007201fc02d82c503de4d7c4938891126604040ac82f30dfa2b9c4948be901a60d4ca54875d105a09bc306933105264c4c3194159958205aa0a8d3730cde51a2080c00f1d3e093c01c405b80e201fc0598ac100b63dec2d681590d06317c7a38c4d105a3ddc99887371e4102ce0078ea925e644842a58ab91d59016e038800f158255047768f7b0b42096c55c85ff007e152c0a88f21195a3d1a01cc0cd016209dc0b986ab02e61c9c305805b0072040415981f700c21b540c182a509224734404951916b611cc9929413006a28c485780b30572067c32e83e9054e4c1c76b42a58d423d5a0c1c10100b60184166950a82030a940808f4f00b60a940fb817303061a843558f0c83070a94159817304d6060c7b542b5838e437c22f922f040a0ee43df42b3820207dc0b9805b0072142400782b31cfe1a840f791931d5a067c0db860509d216cc2ef87d51e8d0ace0b9805b001e1a843558ea28293158c0a4428d89b6137c9fd410183ee05cc02d8039051a0acc15a8101158209ac3508f5e82030a3408082c7801e3a7a080c03900b605cc14682b322ea20ec417831701620334080833723d6003c6098c111d2a2fac17b864505723f5215ac00f056a3a048f583371cf50ad65608ee08567018401a929d001e3a945608f60851b016c01c9175107620bc0308035253a05cc14682b304d60a949ba8f6a856700e402d81f700c200d494e8ee7054b1dfc0b9428d80c200d494e800f019a3a9418b80b10a1603fca2041f783ee016a13bc0ff26d205ca12ac00f1d3505ce02d817303ef07cc01c850903ed05ce0c9805b007214240668255044e15bc0f781730bd2015c41d882f051a538c13b428d859e06dc8c942778766098a12ac18302a5089e007821283071a8402dc1690306016c020803904b6359c4b8826b1a81016e11382550072003c69b800f04ee34bc02d9133223e31f469d4277801e2db45b4803f04ee096c69986ab1a75095601c800f016203341138d3d1a6e47ac697803f0566096c69d42279582358a0c1c00f1a6100e603881831ec601c41138f6d00e20494038803904d625c477442278d4209520c1c25500e200d4030818315e6095403882271582420c0d542278306003c765948f226615ac41d8e99105e4cc44558ecc8307003c06681830d42089c1078ecb09ce1814899856b0b663a642ed89c3039e20ec75c882f058e4f0a113cac10ae601640b981aa8307063c5608e8880733a9c007c0b1019a00e40078183044d096e98380671059089e20b800f1ace420441684310071003e03880390a16437400741bd81ca102a007c039048a16042858c8504b600e40de850b044e33ec7a18cc3001e1dfc305872113163e947c8862d1dd5089e12d9081105a3eec41a8875124e20dc01c80fd037a0ad4113877f05e1089e886862d276e32d4113425b84b600e41278f5e84b700e412285810a163212113c497007251a432c807f0d061504165932f0c5a250c359822704b61e3cac888ca837b06f49579081105a3eec152803929ee09142c0850b190a0a3496f42a5807209142c0850b037a3214840882d1f7600e4a7b82a485e303947c142db9612429409742b581ca3c92159d07707925392152c0e51e990a7627382918a1624f2143c24f01fd0906273893c837b2e1c01c41838d5610ba033c8d91f76142403340fd81fa0e720b5c06f1ec5040630284e9020215ac89084d920d203fc19985d882bb1c6ca0384d9222900e612e80392102023e178882c807301c401c8124807b286c2c994e2807300e40c1908110663f7c0ae816b007a21cc0a9403d859e4204418884d105a3eec0d883b1007a16cc0ab808f06ea48e400686c7280d05ae4b8819282bb00e41d8816b02ae05740a9416b8306155455c408f882e05a484088331fbe01cc15b887300d219440a94039807205340d88417007200f405880a7019a125c8408835105a20c441b89271182330c00782630d0615040de808f02d6096c465824101020a1c14882b30e461a6c33e93b9196616a431086590ea60a72120c25b119605a4006805f001e213424b80cd247e) (q (ReplayFast.packedGroup 6 0x19607b945f0325014e029816900e20194092406787ea047c2a587af06bd0196017868300c2023c0998045092e040428380a702ce270c41d883d107e227c412886b0b3e021c14280d503de023c099849d020206cc10f821d0bf611ec27b802f00e21a6439180c927725464168835480a7040427b808f005e01c4066810700a64ab406281d7059e01941f981850586063a032c02f00e206b416180c280a704cc080802f00e2014c03281ad018602040f7876080cb0404029808f02660114038806100ca090c01881670656270a032c0610202014c0178133092e1a0c96c806502da309c0c54065820200840668107026601c40e680652602019c238820502be055c017831f05e62902099c101250a0532082d2850495040e34183d4820300e40808b8701cb005c000802f00e238346f882f30a0e0334072884112660d4c32c94690801040600086ab002e379a06ad39d059d023e0478b870425034e2d68640811f005c751402f811e005c7b58b87005d023e3bf802f807200bc04782628167005c0a9408f802e054c059808f012716cc3fa408f819a023c43e8093059d02ce0eb82cf039a023c049c0cd00e20c3c092831502ae064c15d8092811f0b6418b83b1038500be04780b304c600e400b815324463fcc16f80ab00e2033498780d300fe00ba069c16900a60b7ca52819300a60b7c978807101a20b3c0928157065e191c156816121e2027a067c0cd0a120352047c0b30106023c0008017170e382a047c0170002379c30287d1011d02ce034800101661dfc6ed40b3a0521dfc0388f451e4e039441d885d002e3d040598e970197074c39084e28167005c7a08c7b13560cfc76c40af80a2071409980ca8143059c096406788ea4aec1894017802e019c041c4ed0521019e00b80cd0166005c30580a101fa019c04180710002380c7008ded0e421bf42d085ff03de26fc73440678142005c07e8071000237ac2ff80170106000406680af1be60e4c033858111ee21cc1b38db8815f07bc2838497002e000405380cd0d060e6c64792d311ee160443983671b5d015e08c80af0e4a0a9c02b869b0cfa09ec3b4850b029201ec3a8848b0f362022063c1190e4a107c13988030b6e11cc0ce8ca5040a16242cd40a18202034c3418105002e1c9408180a10002168406380cf02e237dc3f0849112e5041600081051a1200040508d0d020201c41cd8d14820b028400081051bc501ee1d483b500f6250203ec07d0cce4d42082c10100e200046f580610002029c28486830782210c193946a820700046834101810600046f440d3800201c46f540b389ce182c82a80dd0e4e0a1a050c29d002d023e38b864715aa4cd2041c77f002f00e400b8213011e005c04185bb0bfe02841a8819307760532047c0b3002e084c041900901a60b3c12e8509014e098c04781030299023e2d084970d06023a069c08323da02ce00b8213014312ec0b440898aaa084a00bc083002e022416791a1165203dc12e826302d2053434180c68113022412e8683019d0226131801780a2020c18b83b104ba142406684f90bce0b648048c97059e08b40cf816900c2066c0c985a703ca38f492681ff271245ac41d810b002e00142ff90db217621c411085810e3a0ffc20183fd01122c042e782470f96152c31082168113064c2d3825d0a12029c06681e51c7a210c034871d12d207fc0a68aff02e21b5c1e0408381a602cc04180cd01420b3c0448069028625f2044c1570112034e06982628167064c12e815705e6020c03880cd03e607fc05982cf03a20c3c0d38aba81a7055c12e80830bce034a041c15704ba020c069c6a5059d033ea1781c911ed02ce352825c8143055c12e89ed071e247a047d291115d020e04180cd011e098c0e59595020e50da047c25d02ae0bcc1fd850900e203340cc85a103de07fc5d6883b107e2174483808f032a24549e885ff0222234c06785f7079a11f43f188a510a605bc03f81070661023e0f785a1195e064a044c5a1057e097428480a7113a0d0c48f8fc90c423eac0a640838426020c0ab81b504ba0bcc03880cd061e16840f78e690326072c4c8408382ae097434182f30a12020c0088019249900be017810681070794973846c80e70b249be403980120006000803880df02dc7da8be8801f15148d440018002165c11380fd0003003c3bf8000801f089c05880cd001e0414ad0400f800213ac0bc800f016201cc15b946902a2091494185852b3e1c5c9508661125653942c68ab500de0b8c0ef8c79028901be037920b0ea21f1c364406f871a1dd2007c0730a3600041d28226800f0b040ab4001801e05e495a800f00de001c04482cb0106102c00040899ffe05e496a896c800f020c003800f00020104044904904b63e0a044c08308320002041c06f000e003c0bc800101620b1433280831dce4b545b5406f800e0004037808f277901be7a780070d0601bc284800f02f2000424b80a7277a20d441689271f76211c9b99469256a19c4a728089037a0e843168fcf265d0226394946880df003c00080b123be568202fc33b02ad001e000800700be127403783c280bf000424e806f1ea1001e0008007093a01bc007817901624dccad091df048a16042859469256a19c4a728c851e85001e00080070c5a12740378f6e800f003c0bc804b00021274037805f277a) (ReplayFast.packedGroup 6 0x47c02285a726a6251c9c3883104220f1208fc14d0b7602240b48067017a53bc00440898112216c10940898112053208dcaab220a2ab2000c0011cd5042e0008e5a820f00045fd410580022fe2081c0011c410406000819081f3000472540f78002349a072c0011b3103660008e1a81ab000471140d38002394a00fc001003d03460008e6c819b000472a40c780023472060c0011c8502ce0008bf68037000400d40af80022f9204ac00117d9002e000800a809f013c03380af009702cc027806700da01fc01f8095033e031c16780cd00ca07840ef8179009604640a3837101820b040a6804126a6120441a883308462244458886b08521ecc1f284810582077c0c081e10246067c2ff9597044a078c0f881eb18660fac26c88a901d2215c177816f07a20cb2066c04f029a03341098067017a033e0cd887918b9033603380950166013c0a680bd018e048ca4681d8818f025406380cd03aa084a066c095033e030406381cf009e05349a9882d1f7226ac0c940c7809e053403f8065018202540cf80c704264d4c065c13f1065031e0608095033e010401f8067017a031c0bc958b063202e441688d900fe01940e38193024a019c9f185810bfe4a02063c0c10c4201fc0329221042603043108095033e019c03f8065161202f403581c702f204740928599032503060598008812b02cc00480c7007e02cc03380f100fe032c16783090582030405e80950462084c1718ad3019a08c49fc87d71ee64814a4340cd8aaa019204ac0c100ce02f40348647055a019c04a80bc8197013c0a680cb018e01fc032937510663f7c43982128197019c05e80cb29c6064a065c0c701824f944168fb9019326ac10940c7809e053491a810b209602cc00481930082259201fc03f00cd02ce053806900ce03c405981568187435414281308167012403380f1018202f4ac280eb09f239c404c817d059e02cc053807f09020314109837501862a8c0328555199e2d0a062d55f00cd030e03380c1017a13e4738817d0246077403380c1017a066c03680ad0092423ca4d40c1809e0532059c067009e02be01280bd0299029eaaa806681470aa414c8f9304c1028601583bd0535027618581b503e9023e03680f108ea0364870809c809f019c036804f0956134497c9079011e19b425b408f80ce03c4045407380e2099c0d081f480e306c40d1819480df13dc7384067800204a2032c02f0355011e0208047006500fe0788156800b4c1c002803f24ae062a01bc037014101860cc81890342082a02dc2c500dd015e0008e5080730004723402f805e00e402b80011cb208fc079936880af0004a7680398002046c0178d711a4e00e4029c0f50b8900e6305811a805f359c0178153005a00e402686d500da03cc29a809c80730004727806d0daa054c28780f30a6a00e486a8f190dfa1a0c6f394a1106a249ca828f5e8073013c99e84e720ea0272017c02d02a6359c5ee8f6a805b000472740178a1e03bc2768530800304040418001062e016c029810100fe033405981071fdd000602980170002019401780390472420c016403980a6019401780011582378a017c06700ca01c400b8001005e0a7c3558e0c805f00bc24b805b00c21a0c96c802f0d0603ec24b806500b6014c28380170002029c0668039011e37244e1883b20b2227c2cf850b056a019400b80011bf22f4407d802f00ce014c0388699019a182c06387af0e7a01cc02b8dd8811f00e435580668073019401c406780ca016c0308053005e01c400b8001005637c46fa8ac104d61a0c6f683d51b81019602980650196014c0329029158213b402d80610a0e00bc0388017014e03347c28f770d06125c4e1883b25b2227c778859f015d0196059805b00c2014c01780710ade26c403281050486040c0b6406580a601440d482cf00ca4b140a6406580a615bc4d8805b037e00ba02dc06500ce016c0298017011e046c051823e811f019c02980819b5205a2033c05b00ca014c283802f00e2029c2768ac12052019c0e9930f0c0a15bc7fd82b91aea35b43418497263a1be4a72406780b640a4032801707464da202dc06500a6005c000806700b637c421d8d1080b7019c032800100b61aac684405b80b6014a033c053002e000411c8da904d90196029801700020c5c0328ac100ce08e4890826c80cf15cc5608017019a50c41c24065862e014c01780710002019403380e504d602046868d1501a63412040c31701ca36a4029406780ca014c0178071002e000414f823904da00b482480d304cd019618b8053002e03340328385029a014c03390490165019e047808100cd023e0178071002e06ac069818881030a3c029406780e2014c00b82cf00ce36a40d5406580ca023c06090e500e2005c0408d8e8183032c029408f80a6032c029808f05e600bc37e81ef0a0e005c6c08fb301f251c415c828525c1023e03880171f360df46c24081805e07bc27680170c82019c3b085ad1a923b5c77c80f92911019602984ed005e01c400b80cd04d63fd405780f90b3e363c3208d8080a7040404180b30202014c024802f0266125c28380a703de01940d4825d0d06033c060883a80cb01c4092808f059e07bc0808053005e04cc24b85070d0626a4032806702ae03440344067858600ba032c02f0d060194033876102d9019e167860700cd)))) (q (q (ReplayFast.packedGroup 6 0x1fc1fd83170eda119c2348061008f011c50a83211471018638a8ada808f011c2048a230642292a023ca3b142d010e1fd8a2b0fa2513c49f8706803b018c502818a801b00748e9803f00420fec27c8043001a01447fa81c525ae046491193fb01ae0d5c3b5924506da31ba021c04302a500760218153003a055c02381c5244601a401f8047038a13e401083fb1fea4b5c9fd859f090206ec2da85b701d605a411682b900a2035c146828b033617fc03083350df240dc8c240619116223c85d886b0b924d241124047808613e48e98064803b00fc16c80ed201a0074289924512c2224c03b81f9062e0ec42458436808707340494021a3a6008401f8043008e050416740478d221d2c3a4874105c20d14030404380421d1c39d874b0e921d040558b770a2600fa010c03f09f202ac021806d059e0b842f3841d0cae4bc40eb87dd004201bc26c84db16c6011c378406f808601b416782e1083a007401f81d725e2179c36982cf0fba01bc35b807108a2113c3b983d7072d01c6a6683f908e203a2037c2cf0fba1bc2036c043173e00fa021c03f00da03bc02184db288101b603082ce80cb00340a940618bce02240a94043807e13e402182cf05c249149f18b1d0b0a198403086cd0da2486c30f40618cda52e2023c4e501b6065a021c141007d00be0178d8e806f06d42aa887311f620944268036807f1dfc033403d8106019a01bc0430516059c964803680332e1c01640138032004c13c4039858a00e2018c4e701f1001600182cf02d2019c027806d015a0014075817d00c202f40e881cb029a1584859926717064354150861902ea04840484005801200f42028169009e152c03380f1000a02f45b5814d224215cc032809d063600c405c40058012001401e840502d2013c2a58003059e01bc0a68047007e0c6405a88331fbe245c03285b3039e1fd2037c009007a10140b4806701e24484032815702d2013c2a5831903f900162028169009e0014032856f00e600240b49121029a013c2b79353105a3ee40648192800b00241c1803d02d2013c2a585a1000a17fc2e4400591ee24047dc88370009013655b8916807b0024202816900ce00f405e814d22420194027854b01e2017c0fe403d82d200248f5803d080a01940dc804d029a000c16782dd00ce5004027854b16124d4c31088331fbe4f8c2d085890b1a173478d80a2809b013c03380f10e721d149d6857e807b05a48f5814d0012013c2a58003059e1cdc01e8071009a2c24310916c809b05a400182cf0e6e00f4038804f0ada157c8f5814d00ce50042a584130d7100f6033806d007a409a018c8331fbe245a00fc2c503f9001e48b8152800705a40018067009e007c018806900de0024012812500d247ac0a6803f036e4d4c419886b10622134003804f0a962c4c310882d008201ac052849701020094240806f009a019c03680f107f60ab404f811d0426058416d899f025a04bc112821d19a208a40c9810f06ee078c58b8c4f08ba54d407484fd0bc9001e037806701e2001a040c56f009d00c605e803080df019c0278c3b006315ac0a6401f800601a400f934500cd007e0018069003e00c4026806700da0fec053802b03c201bc0a680bd004a019400684d101c6023c7f4406f80ce03c41fd91eb12c50126859814c8063019c07882b902a6001c0618fed0299007e03380f101d6007c003c0070011007e03380eb00120fec03380eb0056000c034806d01e2007c51b814c803f013c2a58067017a2c4c31095588007000c040816910f2019c0019121029a02f41fd8231009e4ca4078801f00de012407595850132084c1ba80310902055a018c0eb149d007e00f81b7036607d200fc067000644840a680bd009e15b42af801f0336482a00fc04f003e175c1fd806701e244840a680bd09ea08c42a582e30da218845848008803f019c1fd823101e20b8c03380f1003e44840a680bd07f608c402793290a962b341ba81f505a62c4a001c23107f605a4033804f01e200c411a823f00ca0b5415d8025017a05342b993290006082c04d81b303c20bb4566403182d200c4080806701e208c41fd80c505c50406033804f0ae6053405e95850012019c078804f0ae6053405e9585003e152c0fe403182d2019c01880eb07f6078403380f1003e06ec11882e307f608c40279329029e2b32018c16907f600c403380f10462030c0a6913b1fd9030e033849d017a022627c800c80c3019c75a93dd029a13e405e403182d2019c078801f005608c41fd803103c20b8c4f34031aaba019a015c1b7037608e200fc3fb112e0aec015400d80ce007c0a6849700c200c40b4803b042606d42aa81670b4217fc282887311fa23dc47d88d9104a213494f8037025e0034009810f0eca14a404480c30462047422e40c382ce055ca498068811303b4a3f4031a11a0ae410980bd02fa0b3c61d8873006201a2030c14d042615548798008808b0174131401f803e084a018c8ff11f621d442680c2803f05342aa8061003e00c40b488ad21e60a7a018c01f00f2144c2aa8045036a059c2d085ff236a23f447d89010c4220944268837006e04bc984800d06e20a7c887808703c60a1411d80e300620fc46184061855e019a025c14d0096084c0308555021a49f2030c18f055e0402025c193042616ec0448169029a018436a804b0a96) (q (ReplayFast.packedGroup 6 0x4f8c2c28af708220034015805302a500ae00b82cf0056000400b82cf004a11cc39180270cce0c5c1d8848b0cc201e41cf880b2506164401f907b00ae04f403185bd03f623b47d483e280af11cc1f485430e764c9201fc72303c200fc1c886f280a7000400c8039002e009418b83b10e46009c58e86670a2601ec245866127c61614208847300f20b5c30e87d327b2408c09a86210bf605342d082750425012e0a68beb06dd00e6013831707621fb40008017001a080c0788013006a1c8c0138317076200e411b82e50bfe144c58e866700f6141498481b90b42122c1c340398002005c006805d002e0492006c7230019009e9228000801b012c00080ed062e0ec40138039001a0c148858fcb03f6014a006c001248a000401c802701da005c00683170762122c8bc805706023ea433f94fb203245ca02bd4750001012e09b800080730004076851300ed009e00080ed03f2258200bc00106e61c9c3058017004d00c610d89ee804f0004023850f01ea00f4018803900ee1c9c305804b004e492a025c7390e825514104916280533e645898e0a804f000430580f50a1e1c9c29884d509a6011c01e8031007201dc94d83052736009c1df848b23060d64014804a80a7122c095404b86b60d6414b82ea807f124c1588cbe807b000403a81f901c500e600080f50a1e0c040fd80e680632074000402d98961a346f4401f80022af40094019815a0002005c2c5243d00060338001003e4da400c800b09aa00f45ef80fe800300b401e80e500ce0064000860b27ea152c0fe800100ce182c9fa856302f24bb421d803d01ca011c15c8039256a00c201cc4eb049100c608582bd018100b6000802d00ce10ec01e80e50072019c305800127ea152c01e80e503fa0062016c019007a019c023800b0a1a1c3400f84d527364da43f680fe803f00640058cc500cd000600f80670002143495180950fd9007e000806707be000420a80668003007c016800100ce03f4005400180ae019c01f800101b20354081850501061a0c02580e48003002c03f80670062041c05980d1019a00042ff81b50106039405282c500a64b9430581fd0f6a1ec4416854f04f2126c4d984fb049900c60338f710061015e00c806700ae093c0054057a752019a00cc01900cd00c604180e4803f2e1c033401b82f646ba008c5a3093200d40528087101a086c29e940a8017034c00f8683007a03940098035014a1414005913d058a1bf484c8835105a20dc3da87b1124e24cc29483c10d5e4d9c24d8011093218840188997003602cca1f80ae806344f441a8875058a422c03291ee8017034c01e801f01ca015c005803100cd019640d80648063182c393803101b9019646482588017002c14e80cc80af1a0c497401f807e015a009c0c7011201b40dc8081016e20cc7ef8073002650bc6b0401380e602240368071011e004c0dc8081016e20b4052801f0466019465681c705ce263c15782791ad5004e04485a100da06bc04080710466357c6b48d41012217fc0f3937900de056c9e3882d10d2241408881131f72004c110818707ce116c45484270be902461198d69011216840368081072902260448d66811f02446b181690a1e023a048c0891ace34c403680810196459a044c08902d1023e12081688113143c86e401f82d2142c86e8065003e341a017c505163a218c32c82ef06a5007e047802f0122152c00f854b01020222048c0711abd023e036854b02d20abc040860903fa03da044c23303fa3632040c071046655a46b44073846635a2038c1691f4e031a037c1b9076e172a036cd0700cb031c03280ef02d101969b4816880c709f422682ce80bf017c0504061808e21e202dc50f01de4dda029d4ab1fc24972023c05b008e014a02dc2af00a7182c02d926f190203ec029810480b7182c1d6874b0fde486c04a850f002e445499a852b09ce018464e921b06d21bf402d8bcf178214142d085ff045e26f45a4889d20362d7202dd21b00c633640dc914300b5018e16286fd0d06486c0209143213101861d6874b0fde486c5eb8cfb19c216842ff914317e9012e05281b926a620dc1e040478c164ea408280fb062e0fb2010c50b0a26019a001c025001a008417c80430006474c0a68497024a064c02382b905be01a4145848103ce14142ff90cd10d221b4973889102ed011e021800d0042474c0a684f90326009409284970b4e02a417c85050bfe54e4434871519e9010e00e805102ae31c401f401d8426008401f801d000600340c984f90e9a055c2408a04803b003400e815705b221e48e9804b0386054a00ec021001a474c1fd84f90096054c023800300fe21e418b8481063a010c030801d075644243e88063017e2aa4558840902361d24124406389c21a3c31b91ba803b010c010831d0006120418b800d008e0c4403180bf152a025c00e8ac880c70c5c5568097161e0076145801c808f011c00140618086008418e8003090200341fd831107323dcca27947b0e760fdc03080bf008e0382030c003152a011e0b382128087008418e8003090200341fd91d30096054c021804704a6513ca3d8a1913ae0a2c0b38062808f00348e9804b02a61f440108481001a0fec8e9804b02a6011c18889ef007e10340c68960808f000c18b807f004a0fec3b687d100ca3fe424a8061074e049c02340658006) (ReplayFast.packedGroup 6 0x1dc002806b051611f4240848300862a2c52b8a630eba0de4a67404380ee0014035828b08fa1204103901b129a29341408a58807f01dc0358481059e288450e8a15007e406c224823d1421001e03b8006807f01dc035847d0902288450a8a23142e2544953403180ee00140358481146a289c1838a108023005c03b806b09020b3c045847b002211243fe80010091004600f801700ee01ac017808b0df20054002803f02ce0594037804f00a20b14018821b03fa1fdc53d83410eb20042018c01f00ee00140b38051005e013c00b847b100e17ec018403f803e01dc0358481059e00bc00181db030211f424189df13c21d543c3894d2076533c4ea843300a900c603b8005261220cc7ef882d014a01ac24082cf005e022c37c8089002a11f4241816702ca01bc162803f03fa168492e875f00221e1c51a8987151a110c13c8a570fce02eca4c401180ee01340218005261220c44128835112220b4035847d090625344a7889b27e640b414482710022157200bc077005e022c0448031002e1fdc3fe80848113007c03b80030616023411c4085803e01dc035802f000a11f4241897912ee272c84389fb13f2059c4a6806f009e01444b5808906c24d02018c077000a01ac240800300d202ac4f2807f05160f6c20d401788f6005c10a803080f3007c404880b08961e6c04c8479264a021404b85750fbd00fe3d8820c801300fc00440478146161430580470e420174809407788f64da403c82908027004c0024071803e379a032c03f00c901b600f8f5e80d302ac1f0807e80cf00bc038405f803e054a020c8ab029900fe01f802e803f2e1c02f801f008200bc032405f80be41dc0a68041000e508a02fc041170e005202ec661013d015600089d0803f007c0024049945e274410d8a2a8083539c0018039803a032a017c083002a05342798055095a001e04f866d011500060008007002a098c03582bf009201a2003c0830003017c0598007053a02dc24b8001008200bc0498f6b00723dc475240398002017c0598007053a02dc24b8041005e00347b780931ed64dd441688d90146160401c85ff25023b9a017c0a5058a028c04f8661001a026c036801b00ee00e40339081105a09e405781cf005d00066f4805f0002001c386860b176a43b4060880a8003024c6f3805f053a02dc3058deb22de17fc28285a100ba1bf424b8721137a227c482892d0001024e5c3805e80f3149c29288090a4a149c03c847910161e6c00687ee80f3027c04c827f08ee1bac03c407f80fe05fa032c07f0125004e0328012812f025c1a7402d87f600b2046c5bb0139022600180c6810b009c128407b80421efa039c02100f501be001825e80b3000c10940518006082a027c00303e9013600182228087000c0f6403f8006007201cccad0b1e4b52017c06b004e0ec427486050fb5009603580a30b0a067c00c8053004e0ec40568025034a06dc274860519960bfc0394025807e06dc0564019808a22ec050400f80de0a740354003801e053400a80cf001e053400a80190006009200cc0a30b12161404f8661001e053400a80450042009c009804f0032400c62a80390ce22bdc20f4025801e053400a80250191003e01780450042009c02c809f0152199c00792c52386004c049866f0cda029c50f8a73248e02144ee402f809a010c017808880871be4928808a805f0134002807f002a0094021802e809b04e4928814d004a028c2c080cd06d60064054829500a214149448093009a02349358234819b04e40138c5d000604e4065c025000a032603f802f81260282016c4810cca0dfc3c840038006054a003c00700590006017800080b7016c000405f800e017a063c00702950316003833c8187001c09340c18382000205fc8630001022e003808a817b2b3c00040b9800e3ffa05bc007243102d600390c08167001c5b540af800e4822056c0071e8d02ae0aa8000803300645a540a9880e0002053c8930001028e9f180008143001c4138000802b00040038014813f2c74000409b800e553a04cd0570001025ea228000812b07ec0004093800e0422048c0e90001023e0038f828113001c1254087800e3e12040c0071be101e6003830c80ef001c76e4075800e3bc2039c0071b8101c600382e880df001c7a4406d800e3d42035c00702ad019e0038e9a80cb03cc0004063800e3c9202ec0071bbd015e0038df480a703bc000404580f2000201fc0071be206ec7a34007800e00361578000800f014c0928007007e000400c800d27c60a0c2c28513004e0c5c1d884f1022a47dc3229423079e1b241a69486807f000401f80b100a60112003c00100a600fc058805d04c6014c0a68007007e00349f28192800f014c0068193000220cc7ef803f00a605340528497105a32cc46c8fb90a0a01ac01380f1002600d40f3801b12ca26ac3448111022604741098057000e054c2a985ff17e652d202bc56f062e0ec4a4d401b8346006a018c9f30062272a029cfa70001013608b8000807f00047d38009000203b4006851300ee0c5c1d88079040100e660b8000805700d402640179396276410c89d6801b003400b87cd0f820c5c1d8802700020a8c8a48b1c802f1c8c0068607062e0ec401380010a262c743f6866700f6107c925400d8002005c01c85130e46009c58e8667062e0ec403d848b0cc2))) (q (ReplayFast.packedGroup 4 0x1069778002807f4c140014007800e109201ec06104d100e61488002806f13ac0014035800e26ba019c0071655007e00f80868063007c0404005800a01b2016c01f00e900ae00f8f568053007c7b64023803e018a00ec7210005005602980028017182c0014009801a007c0038003004e0024008800b002a3e92005c003000a001c00f806100fa3d64004800b06ba027c022803501620074047866526a6182c3909369106a20cc448886b00424bbc2a580290c4219fc1428177005a006c1778f0d013202f404a83dd23990086003802102c208740f18091180a112a00ec009002f000c0038015805617fc2a58265217d0046001806100fa011c244848f00f5002e0028f608013000c0418de8800b0a74001c00300720024002808b0e160494003806b01161be4000805f215e20d4448949d105a029400a826302c60474341800b246609e43ae87b1068d001e03b800500ca007c03b8003000e00740088023009e08e4944806b09020b3c3e980050e2a52ec01980370095004600f807702a601dc02c8077000a00ac03b80070a96155402040078042007c03b806b09020b3c01780050006022c37c801703b6060401e801100d201fc1ed80070cf600fc2198001006100fe03b806b09020b3c002803f05160c940188449008604ec80d8a808087) (q (ReplayFast.packedGroup 3 0x27c05186670036002c00885851bf6001c47c816703c636ec04c80c30095006e00b8005803200a401580230012003400f8683013e199c02e8045005e00c400e80050076009c008800b0092009406280b91066006c435802d004201042a590530c4200fc155803d008611a4a8c402b8052027c02e8045005e00c400e8005004e002499793310a9620cc4358011001600940108040805300740178009004e1a64006809f0cce0004008806700521bf401980c3013201c4015846b078e02d406f4029801a00a2017c0090d3200ba004c009006e00e2025c06100f1000e02d800280930184039404780fa000a021c0610179) (ReplayFast.packedGroup 2 0x190026001400b8001003200540078497004e002400280470022002c00680ad00ae17fca1786830a0a23dc29488d9006a030c05f40018006002434c80008007000c013800500121a6400e8011001617fc0338b368007002437e86f9004e001434c800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40499 : (runProg 6 (evenMask 217) (s40499,get4 s40499 0) p40499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h47 h52 h80 h85 h99 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s40499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3310 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4770 u8 8),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1503,Z6138,Z1503,Z1503⟩,⟨(R u47 (R u16 Z2444 16) 47),Z6998,(R u47 (R u16 Z2444 16) 47),(R u47 (R u16 Z2444 16) 47)⟩⟩,⟨⟨Z150,Z3514,Z150,Z150⟩,⟨(R u91 Z982 91),(R (R Z4891 u8 8) u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1620 16),(R (R Z6402 u21 21) u85 85),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2700,Z7178,Z2700,Z2700⟩⟩,⟨⟨(R Z401 u80 80),Z3749,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨(R u37 Z1961 37),Z6713,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2875,Z7356,Z2875,Z2875⟩⟩,⟨⟨Z618,(R Z4026 u8 8),Z618,Z618⟩,⟨Z1344,(R (R Z5980 u21 21) u85 85),Z1344,Z1344⟩,⟨Z2170,Z6842,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7665,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R Z801 u8 8) 16),(R (R Z4796 u8 8) u124 124),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1519,Z6189,Z1519,Z1519⟩,⟨Z2541,Z7050,Z2541,Z2541⟩⟩,⟨⟨(R Z192 u100 100),Z3577,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u116 Z1025 116),Z4937,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1734 u38 38),(R (R Z6441 u21 21) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2758,(R (R Z7219 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,⟨Z1208,Z5437,Z1208,Z1208⟩,⟨(R (R Z2035 u8 8) u38 38),Z6737,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7502,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u16 Z672 16),Z4353,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1377 27),Z6020,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6893,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨(R u121 Z3138 121),Z7806,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R Z4818 u8 8),Z905,Z905⟩,⟨Z1542,Z6238,Z1542,Z1542⟩,⟨Z2577,Z7089,Z2577,Z2577⟩⟩,⟨⟨Z290,Z3635,Z290,Z290⟩,⟨Z1109,Z5067,Z1109,Z1109⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6487,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2792,Z7255,Z2792,Z2792⟩⟩,⟨⟨Z506,Z3835,Z506,Z506⟩,⟨Z1236,Z5596,Z1236,Z1236⟩,⟨(R u121 Z2096 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),Z7554,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z690,Z4678,Z690,Z690⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨Z2336,Z6920,Z2336,Z2336⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3446,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,(R Z4845 u8 8),Z931,Z931⟩,⟨(R u27 Z1570 27),Z6353,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R u99 Z2623 99) 116),Z7122,(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩⟩,⟨⟨Z347,Z3691,Z347,Z347⟩,⟨Z1141,Z5125,Z1141,Z1141⟩,⟨(R u101 Z1902 101),Z6562,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,(R (R Z7322 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5902 u21 21) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),(R (R Z6807 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),(R (R Z7594 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4749 u8 8),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1428 91),Z6106,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,(R (R Z6960 u21 21) u85 85),Z2380,Z2380⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R Z3315 u124 124) 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z778 16),(R Z4777 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1507,Z6158,Z1507,Z1507⟩,⟨(R u128 Z2475 128),Z7014,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z163 u8 8),Z3545,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z995,(R Z4899 u8 8),Z995,Z995⟩,⟨(R u128 Z1636 128),(R (R Z6411 u21 21) u85 85),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u37 Z2712 37),Z7186,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z405 u80 80),Z3756,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1194,Z5279,Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z6719,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2889,Z7374,Z2889,Z2889⟩⟩,⟨⟨Z643,Z4098,Z643,Z643⟩,⟨Z1350,Z5987,Z1350,Z1350⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6860,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7691,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z859 65),(R Z4801 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1526,Z6196,Z1526,Z1526⟩,⟨Z2558,Z7056,Z2558,Z2558⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3593,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,Z4953,Z1029,Z1029⟩,⟨(R (R Z1759 u97 97) u100 100),Z6455,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2768,Z7228,Z2768,Z2768⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨Z1216,(R Z5454 u100 100),Z1216,Z1216⟩,⟨Z2057,Z6745,Z2057,Z2057⟩,⟨(R u57 Z2915 57),Z7510,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z677,Z4453,Z677,Z677⟩,⟨(R u91 Z1381 91),Z6030,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6901,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R (R Z4823 u8 8) u124 124),Z909,Z909⟩,⟨Z1546,Z6250,Z1546,Z1546⟩,⟨(R u116 Z2581 116),(R (R Z7096 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z297,Z3652,Z297,Z297⟩,⟨Z1113,Z5077,Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z6509,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,Z7280,Z2800,Z2800⟩⟩,⟨⟨Z510,Z3841,Z510,Z510⟩,⟨Z1240,Z5634,Z1240,Z1240⟩,⟨(R Z2112 u97 97),Z6773,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2940 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z704,(R Z4709 u124 124),Z704,Z704⟩,⟨(R u27 Z1398 27),Z6071,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),Z6926,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z935,(R Z4853 u8 8),Z935,Z935⟩,⟨(R u91 Z1584 91),Z6369,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u99 Z2632 99),Z7131,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z352,Z3707,Z352,Z352⟩,⟨(R Z1145 u85 85),(R Z5150 u100 100),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1933 101),Z6607,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2841,(R (R Z7330 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z577 16),Z3879,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5961,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2152,(R (R Z6815 u21 21) u85 85),Z2152,Z2152⟩,⟨(R u121 Z2977 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4754 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1470,Z6116,Z1470,Z1470⟩,⟨(R u47 Z2392 47),(R (R Z6968 u21 21) u85 85),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z784 16),(R Z4784 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1511,Z6178,Z1511,Z1511⟩,⟨(R u57 Z2497 57),Z7037,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z175,Z3550,Z175,Z175⟩,⟨(R Z1011 u52 52),Z4905,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1647 128),(R (R Z6419 u21 21) u85 85),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u101 Z2734 101),Z7205,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3774,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1198 u85 85),Z5323,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6725,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u128 Z2893 128),(R (R Z7489 u21 21) u85 85),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z656,Z4135,Z656,Z656⟩,⟨Z1354,Z5998,Z1354,Z1354⟩,⟨(R u108 Z2256 108),Z6881,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3112 57),Z7721,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3375,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z883,(R Z4807 u8 8),Z883,Z883⟩,⟨Z1533,Z6204,Z1533,Z1533⟩,⟨(R Z2564 u52 52),Z7062,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z247,Z3603,Z247,Z247⟩,⟨(R u116 Z1033 116),Z4964,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1763 u97 97),Z6464,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2777 u38 38),Z7236,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨(R Z1225 u8 8),(R Z5469 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2061,(R (R Z6751 u21 21) u85 85),Z2061,Z2061⟩,⟨(R u57 Z2924 57),Z7520,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 Z682 16),Z4530,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1385 91),Z6046,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z6906,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3166⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z918,(R (R Z4828 u8 8) u100 100),Z918,Z918⟩,⟨Z1551,Z6269,Z1551,Z1551⟩,⟨Z2585,(R (R Z7104 u21 21) u85 85),Z2585,Z2585⟩⟩,⟨⟨(R Z322 u8 8),Z3660,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1133,Z5091,Z1133,Z1133⟩,⟨(R u101 Z1889 101),Z6522,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2804,Z7308,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z528 27),Z3860,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1247,Z5689,Z1247,Z1247⟩,⟨Z2126,Z6794,Z2126,Z2126⟩,⟨(R u121 Z2945 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z714,(R Z4736 u8 8),Z714,Z714⟩,⟨(R u27 Z1402 27),Z6080,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,Z6947,Z2368,Z2368⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z947 27),(R (R Z4862 u8 8) u100 100),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1591 91),Z6378,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2680 116),Z7149,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z385,Z3718,Z385,Z385⟩,⟨Z1156,Z5193,Z1156,Z1156⟩,⟨(R u101 Z1937 101),Z6624,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2855,Z7337,Z2855,Z2855⟩⟩,⟨⟨Z593,Z3883,Z593,Z593⟩,⟨Z1307,Z5966,Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6823,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),Z7640,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u47 (R u16 Z734 16) 47),(R (R Z4758 u8 8) u100 100),(R u47 (R u16 Z734 16) 47),(R u47 (R u16 Z734 16) 47)⟩,⟨(R Z1494 u85 85),Z6124,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u47 Z2403 47),Z6976,(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3340,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z793 16),(R Z4788 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1515,(R (R Z6183 u21 21) u85 85),Z1515,Z1515⟩,⟨(R u121 Z2523 121),Z7042,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨Z1018,Z4914,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6427 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2753,Z7213,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3784,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨Z2028,Z6732,Z2028,Z2028⟩,⟨(R u116 Z2898 116),(R (R Z7495 u21 21) u85 85),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z668,Z4297,Z668,Z668⟩,⟨Z1358,Z6006,Z1358,Z1358⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R Z6888 u21 21) u85 85),(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,⟨(R u57 Z3123 57),Z7756,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z896,(R Z4813 u8 8),Z896,Z896⟩,⟨Z1537,Z6222,Z1537,Z1537⟩,⟨(R u116 Z2570 116),Z7083,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3619,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6483,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨Z2784,Z7246,Z2784,Z2784⟩⟩,⟨⟨Z497,Z3828,Z497,Z497⟩,⟨Z1230,(R Z5503 u124 124),Z1230,Z1230⟩,⟨(R u57 Z2067 57),Z6756,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z7529,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4626,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1390 91),Z6054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2325 u111 111),Z6914,(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R Z4836 u8 8),Z927,Z927⟩,⟨(R u27 Z1558 27),(R (R Z6349 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z7112,Z2594,Z2594⟩⟩,⟨⟨Z334,Z3668,Z334,Z334⟩,⟨Z1137,Z5104,Z1137,Z1137⟩,⟨(R u101 Z1895 101),Z6546,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2810,Z7317,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1251,(R Z5770 u100 100),Z1251,Z1251⟩,⟨(R Z2138 u44 44),Z6800,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4744 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1422 91),Z6095,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z6953,Z2376,Z2376⟩,Z3202⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3508,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z971 91),(R Z4885 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1598 91),Z6391,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7170,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z392,Z3743,Z392,Z392⟩,⟨(R Z1169 u21 21),Z5208,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1941 101),Z6665,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2859,Z7347,Z2859,Z2859⟩⟩,⟨⟨(R u108 Z606 108),(R Z3979 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1329,Z5974,Z1329,Z1329⟩,⟨Z2161,Z6833,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7649,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z761,(R Z4766 u8 8),Z761,Z761⟩,⟨(R Z1499 u85 85),Z6130,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2407 47),Z6986,(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u128 Z3299 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R Z3311 u124 124) 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4771 u8 8),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1504,Z6140,Z1504,Z1504⟩,⟨(R u16 Z2450 16),Z6999,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z156,Z3515,Z156,Z156⟩,⟨Z985,(R Z4893 u8 8),Z985,Z985⟩,⟨(R u16 Z1623 16),(R (R Z6405 u21 21) u85 85),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u37 Z2703 37),Z7180,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z402,Z3750,Z402,Z402⟩,⟨Z1183,Z5224,Z1183,Z1183⟩,⟨(R u37 Z1962 37),Z6714,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7359,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z639,(R Z4033 u8 8),Z639,Z639⟩,⟨Z1345,Z5982,Z1345,Z1345⟩,⟨(R (R Z2194 u35 35) u44 44),Z6845,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7675,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4797 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1521,Z6190,Z1521,Z1521⟩,⟨Z2547,Z7051,Z2547,Z2547⟩⟩,⟨⟨(R Z193 u100 100),Z3579,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1026,Z4939,Z1026,Z1026⟩,⟨(R Z1735 u38 38),(R (R Z6442 u21 21) u85 85),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2762,(R (R Z7221 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1210,Z5441,Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),Z6738,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7504,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u16 Z673 16),Z4355,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1378 91),Z6021,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2281 37),Z6895,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3142 121),Z7815,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z4819 u8 8),Z906,Z906⟩,⟨Z1543,(R (R Z6241 u21 21) u85 85),Z1543,Z1543⟩,⟨(R u116 Z2578 116),Z7092,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z294,Z3637,Z294,Z294⟩,⟨Z1110,Z5069,Z1110,Z1110⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z6488,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2794,Z7266,Z2794,Z2794⟩⟩,⟨⟨Z507,Z3837,Z507,Z507⟩,⟨Z1237,Z5599,Z1237,Z1237⟩,⟨(R u121 Z2100 121),Z6768,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2936 121),Z7555,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z691,(R Z4682 u124 124),Z691,Z691⟩,⟨(R u27 Z1395 27),Z6063,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2339,Z6921,Z2339,Z2339⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3447,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z932,(R (R Z4846 u8 8) u124 124),Z932,Z932⟩,⟨(R u27 Z1571 27),Z6358,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 (R u99 Z2626 99) 116),Z7125,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩⟩,⟨⟨Z348,Z3692,Z348,Z348⟩,⟨(R Z1142 u85 85),Z5127,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1903 101),Z6563,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,(R (R Z7324 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z566 16),Z3875,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5930,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2954 57),(R (R Z7595 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z724,(R Z4751 u8 8),Z724,Z724⟩,⟨(R Z1446 u124 124),Z6108,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2381,(R (R Z6961 u21 21) u85 85),Z2381,Z2381⟩,(R u47 Z3225 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R Z3316 u124 124) 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z780 16),(R Z4780 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1508,Z6159,Z1508,Z1508⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7024,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R Z164 u8 8),Z3546,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1001,(R (R Z4901 u8 8) u124 124),Z1001,Z1001⟩,⟨(R u128 Z1641 128),(R (R Z6412 u21 21) u85 85),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u37 Z2714 37),(R (R Z7202 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3757,Z406,Z406⟩,⟨(R Z1195 u85 85),Z5294,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 (R u99 Z1985 99) 101),Z6720,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7375,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z645,Z4105,Z645,Z645⟩,⟨Z1351,Z5988,Z1351,Z1351⟩,⟨(R u99 Z2211 99),Z6861,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z3106 57),Z7694,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z866 65),(R Z4802 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1528,Z6201,Z1528,Z1528⟩,⟨Z2559,Z7057,Z2559,Z2559⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3596,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1030 116),Z4954,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1760 u97 97) u100 100),Z6456,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2771,Z7230,Z2771,Z2771⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨Z1219,Z5460,Z1219,Z1219⟩,⟨(R Z2058 u100 100),Z6746,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u57 Z2916 57),Z7512,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z678,Z4490,Z678,Z678⟩,⟨(R u91 Z1382 91),Z6034,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6903,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R Z4824 u8 8),Z910,Z910⟩,⟨Z1547,Z6254,Z1547,Z1547⟩,⟨(R u116 Z2582 116),(R (R Z7097 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z298,Z3653,Z298,Z298⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨(R u37 Z1881 37),Z6510,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2801,Z7281,Z2801,Z2801⟩⟩,⟨⟨Z511,Z3854,Z511,Z511⟩,⟨Z1241,Z5636,Z1241,Z1241⟩,⟨Z2117,Z6776,Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R (R Z7570 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,(R Z4733 u8 8),Z705,Z705⟩,⟨(R u27 Z1399 27),Z6072,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),Z6929,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3472,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u27 Z938 27),(R Z4855 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1585 91),Z6370,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2639 99),Z7134,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨Z380,Z3708,Z380,Z380⟩,⟨(R Z1146 u85 85),Z5172,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1934 101),Z6608,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2850,Z7332,Z2850,Z2850⟩⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5962,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),(R (R Z6816 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u47 (R u16 Z731 16) 47),(R Z4755 u8 8),(R u47 (R u16 Z731 16) 47),(R u47 (R u16 Z731 16) 47)⟩,⟨(R Z1473 u21 21),(R (R Z6117 u21 21) u85 85),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u47 Z2394 47),(R (R Z6969 u21 21) u85 85),(R u47 Z2394 47),(R u47 Z2394 47)⟩,(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z787 16),(R Z4785 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1512,Z6180,Z1512,Z1512⟩,⟨Z2511,Z7039,Z2511,Z2511⟩⟩,⟨⟨Z179,Z3563,Z179,Z179⟩,⟨(R Z1013 u52 52),Z4906,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1650 128),(R (R Z6420 u21 21) u85 85),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u101 Z2738 101),Z7207,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3776,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1199,Z5341,Z1199,Z1199⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6728,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2895,(R (R Z7490 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨Z660,Z4166,Z660,Z660⟩,⟨Z1355,Z5999,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z6884,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3116 57),Z7730,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z885,(R Z4809 u8 8),Z885,Z885⟩,⟨Z1534,Z6209,Z1534,Z1534⟩,⟨(R Z2565 u52 52),Z7065,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3613,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1034 116),Z5005,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6469,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R Z2778 u38 38),Z7238,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨(R Z1226 u8 8),Z5477,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2062 u100 100),Z6752,(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u57 Z2925 57),Z7523,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4563 u100 100),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1387 91),Z6047,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z6907,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3168⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,(R Z4832 u8 8),Z920,Z920⟩,⟨Z1552,Z6270,Z1552,Z1552⟩,⟨Z2586,(R (R Z7105 u21 21) u85 85),Z2586,Z2586⟩⟩,⟨⟨(R Z323 u8 8),Z3661,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1134,Z5093,Z1134,Z1134⟩,⟨(R u101 Z1891 101),Z6523,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,Z7310,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z544 91),Z3861,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1248,Z5691,Z1248,Z1248⟩,⟨Z2134,Z6795,Z2134,Z2134⟩,⟨Z2946,(R (R Z7578 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z715,(R Z4737 u8 8),Z715,Z715⟩,⟨(R u27 Z1403 27),Z6090,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2370,Z6948,Z2370,Z2370⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3491,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z964 91),(R (R Z4864 u8 8) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1592 91),Z6379,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2686 116),Z7150,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z386,Z3719,Z386,Z386⟩,⟨Z1158,Z5194,Z1158,Z1158⟩,⟨(R u101 Z1938 101),Z6661,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2856,Z7340,Z2856,Z2856⟩⟩,⟨⟨(R u108 Z595 108),Z3884,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1319,Z5967,Z1319,Z1319⟩,⟨(R u108 Z2158 108),Z6826,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),Z7641,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u47 Z739 47),(R Z4761 u8 8),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1495 u85 85),Z6125,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2404 47),Z6979,(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z796 16),(R (R Z4789 u8 8) u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1516,(R (R Z6184 u21 21) u85 85),Z1516,Z1516⟩,⟨(R u121 Z2525 121),Z7043,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3572,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 Z1019 116),Z4922,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6437 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2754,(R (R Z7215 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z441 65),Z3786,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,Z5420,Z1203,Z1203⟩,⟨(R Z2032 u38 38),Z6734,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u128 Z2899 128),(R (R Z7498 u21 21) u85 85),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z669,Z4327,Z669,Z669⟩,⟨(R u27 Z1362 27),Z6007,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6889,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,⟨(R u121 Z3132 121),Z7757,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z898,(R Z4814 u8 8),Z898,Z898⟩,⟨Z1538,Z6224,Z1538,Z1538⟩,⟨(R u116 Z2571 116),Z7084,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z284,Z3620,Z284,Z284⟩,⟨Z1106,Z5059,Z1106,Z1106⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6484,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2786,Z7249,Z2786,Z2786⟩⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,⟨Z1232,Z5568,Z1232,Z1232⟩,⟨(R u57 Z2070 57),Z6758,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),Z7540,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4650,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1391 91),Z6057,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z6915,Z2329,Z2329⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3441,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R Z4838 u8 8),Z928,Z928⟩,⟨(R u27 Z1560 27),(R (R Z6350 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2615 u35 35) u52 52),Z7115,(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩⟩,⟨⟨Z335,Z3670,Z335,Z335⟩,⟨Z1138,Z5115,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z6558,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2815,Z7318,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1252,Z5839,Z1252,Z1252⟩,⟨(R Z2140 u44 44),Z6803,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4745 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1423 91),Z6096,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6956,Z2377,Z2377⟩,Z3203⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3509,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z977 91),(R (R Z4886 u8 8) u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,Z6392,Z1606,Z1606⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7174,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z395,Z3745,Z395,Z395⟩,⟨(R Z1170 u21 21),Z5209,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1957,Z6666,Z1957,Z1957⟩,⟨Z2862,Z7350,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z607 108),(R Z3982 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1330,(R (R Z5977 u21 21) u85 85),Z1330,Z1330⟩,⟨Z2162,Z6836,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7650,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z764,(R Z4767 u8 8),Z764,Z764⟩,⟨Z1500,Z6131,Z1500,Z1500⟩,⟨Z2435,Z6990,Z2435,Z2435⟩,(R u128 Z3300 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R Z3312 u124 124) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4772 u8 8),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1505,Z6146,Z1505,Z1505⟩,⟨(R u108 Z2472 108),Z7010,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z161,Z3538,Z161,Z161⟩,⟨Z989,(R Z4894 u8 8),Z989,Z989⟩,⟨(R Z1628 u64 64),(R (R Z6406 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u37 Z2706 37),Z7182,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z403 u80 80),Z3752,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1184,Z5231,Z1184,Z1184⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6715,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u116 Z2886 116),Z7360,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z640,(R Z4035 u8 8),Z640,Z640⟩,⟨Z1347,Z5985,Z1347,Z1347⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6846,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7676,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4799 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1524,Z6191,Z1524,Z1524⟩,⟨Z2548,Z7054,Z2548,Z2548⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3589,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1027,Z4946,Z1027,Z1027⟩,⟨(R Z1737 u38 38),Z6449,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,(R (R Z7224 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z463,Z3814,Z463,Z463⟩,⟨Z1212,Z5443,Z1212,Z1212⟩,⟨Z2052,Z6740,Z2052,Z2052⟩,⟨(R u116 Z2904 116),Z7506,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u16 Z674 16),Z4398,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1379 91),Z6022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),Z6898,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3143 121),Z7840,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3401,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R Z4820 u8 8),Z907,Z907⟩,⟨Z1544,(R (R Z6242 u21 21) u85 85),Z1544,Z1544⟩,⟨(R u116 Z2579 116),Z7093,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z295,Z3639,Z295,Z295⟩,⟨Z1111,(R Z5070 u124 124),Z1111,Z1111⟩,⟨(R (R Z1844 u44 44) u52 52),Z6494,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2797,Z7269,Z2797,Z2797⟩⟩,⟨⟨Z508,Z3839,Z508,Z508⟩,⟨Z1238,Z5601,Z1238,Z1238⟩,⟨(R u121 Z2102 121),Z6769,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),Z7564,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z702,Z4686,Z702,Z702⟩,⟨(R u27 Z1396 27),Z6069,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z6922,Z2345,Z2345⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3449,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z933,(R Z4847 u8 8),Z933,Z933⟩,⟨(R u27 Z1572 27),Z6362,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2627 116),Z7126,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z349,Z3694,Z349,Z349⟩,⟨(R Z1143 u85 85),Z5136,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6564,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2831,(R (R Z7326 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z570 16),Z3876,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5954,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,(R (R Z6810 u21 21) u85 85),Z2148,Z2148⟩,⟨(R u57 Z2955 57),(R (R Z7606 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4752 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1447,Z6113,Z1447,Z1447⟩,⟨(R u47 Z2386 47),(R (R Z6963 u21 21) u85 85),(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z781 16),(R (R Z4781 u8 8) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1509,Z6164,Z1509,Z1509⟩,⟨(R u57 Z2490 57),Z7025,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z166 u8 8),Z3547,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1003,(R (R Z4902 u8 8) u124 124),Z1003,Z1003⟩,⟨Z1643,(R (R Z6417 u21 21) u85 85),Z1643,Z1643⟩,⟨(R u101 Z2729 101),Z7203,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1196 u85 85),(R Z5295 u124 124),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1987 101),Z6721,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u116 Z2891 116),Z7385,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z647,Z4107,Z647,Z647⟩,⟨Z1352,Z5990,Z1352,Z1352⟩,⟨(R u108 Z2250 108),Z6871,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3110 57),Z7695,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z872 65),(R (R Z4803 u8 8) u100 100),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1530,Z6202,Z1530,Z1530⟩,⟨Z2560,Z7058,Z2560,Z2560⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3599,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1031 116),Z4955,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1761 u97 97) u100 100),Z6461,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R Z2774 u38 38),Z7232,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z481,Z3820,Z481,Z481⟩,⟨(R Z1222 u8 8),Z5462,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2059 u100 100),Z6748,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u57 Z2917 57),Z7516,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z679,(R Z4513 u100 100),Z679,Z679⟩,⟨(R u91 Z1383 91),Z6038,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z6904 u21 21) u85 85),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,(R Z4826 u8 8),Z911,Z911⟩,⟨Z1548,Z6262,Z1548,Z1548⟩,⟨(R u116 Z2583 116),(R (R Z7099 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨Z1115,Z5089,Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z6512,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2802,Z7290,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z518 27),Z3858,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1243,Z5656,Z1243,Z1243⟩,⟨Z2122,Z6777,Z2122,Z2122⟩,⟨(R u121 Z2943 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z706,(R Z4734 u8 8),Z706,Z706⟩,⟨(R u27 Z1400 27),Z6077,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),Z6930,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3473,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),(R Z4857 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),Z6371,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2674 116),Z7135,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z382,Z3713,Z382,Z382⟩,⟨Z1147,(R Z5175 u124 124),Z1147,Z1147⟩,⟨(R u101 Z1935 101),Z6618,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2853,Z7333,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z582 16),Z3881,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5963,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z6819,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4756 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1476,(R (R Z6118 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u47 Z2398 47),Z6972,(R u47 Z2398 47),(R u47 Z2398 47)⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u16 Z789 16),(R Z4786 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1513,(R (R Z6181 u21 21) u85 85),Z1513,Z1513⟩,⟨(R u121 Z2516 121),(R (R Z7040 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z181,Z3564,Z181,Z181⟩,⟨(R Z1014 u52 52),Z4910,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1653 u80 80),(R (R Z6425 u21 21) u85 85),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2740 101),Z7209,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z429,Z3780,Z429,Z429⟩,⟨(R Z1200 u85 85),Z5348,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),Z6729,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7491 u21 21) u85 85),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z665,Z4230,Z665,Z665⟩,⟨Z1356,Z6000,Z1356,Z1356⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6885,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,⟨(R u57 Z3117 57),Z7742,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,(R (R Z4810 u8 8) u124 124),Z887,Z887⟩,⟨Z1535,Z6210,Z1535,Z1535⟩,⟨(R Z2567 u52 52),Z7066,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3614,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1035 116),Z5025,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),Z6471,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R Z2779 u38 38),Z7242,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z491,Z3825,Z491,Z491⟩,⟨(R Z1227 u8 8),Z5488,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2063 u100 100),Z6753,(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨(R u57 Z2927 57),Z7525,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4573 u100 100),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1388 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z6909,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,(R Z4834 u8 8),Z922,Z922⟩,⟨Z1553,Z6282,Z1553,Z1553⟩,⟨Z2587,Z7108,Z2587,Z2587⟩⟩,⟨⟨(R Z324 u8 8),Z3663,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1135,Z5095,Z1135,Z1135⟩,⟨(R u101 Z1892 101),Z6524,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,Z7312,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z3862,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1249,Z5734,Z1249,Z1249⟩,⟨Z2135,Z6796,Z2135,Z2135⟩,⟨(R u57 Z2947 57),(R (R Z7580 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z716,(R Z4739 u8 8),Z716,Z716⟩,⟨(R u27 Z1404 27),Z6093,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,Z6949,Z2371,Z2371⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4865 u8 8) u100 100) u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),Z6389,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7160,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z389,Z3724,Z389,Z389⟩,⟨Z1167,Z5197,Z1167,Z1167⟩,⟨(R u101 Z1939 101),Z6662,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2857,Z7341,Z2857,Z2857⟩⟩,⟨⟨(R u108 Z600 108),Z3886,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1324,Z5968,Z1324,Z1324⟩,⟨(R u108 Z2159 108),Z6827,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z2998 u124 124),Z7644,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u47 Z742 47),(R Z4764 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1496,Z6126,Z1496,Z1496⟩,⟨(R u47 Z2405 47),Z6980,(R u47 Z2405 47),(R u47 Z2405 47)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3343,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4793 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1517,Z6185,Z1517,Z1517⟩,⟨(R u121 Z2529 121),Z7045,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z190 u100 100),Z3574,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1021,Z4924,Z1021,Z1021⟩,⟨Z1712,(R (R Z6438 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2755,(R (R Z7216 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z443 65),Z3789,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1205,Z5431,Z1205,Z1205⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6735 u21 21) u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u128 Z2900 128),(R (R Z7499 u21 21) u85 85),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z670,(R Z4329 u100 100),Z670,Z670⟩,⟨(R u27 Z1368 27),Z6008,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6890,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,⟨(R u121 Z3136 121),Z7766,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,(R Z4815 u8 8),Z901,Z901⟩,⟨Z1539,Z6226,Z1539,Z1539⟩,⟨Z2573,Z7085,Z2573,Z2573⟩⟩,⟨⟨Z285,Z3632,Z285,Z285⟩,⟨Z1107,Z5060,Z1107,Z1107⟩,⟨Z1831,Z6485,Z1831,Z1831⟩,⟨Z2788,Z7251,Z2788,Z2788⟩⟩,⟨⟨Z502,Z3830,Z502,Z502⟩,⟨Z1233,Z5587,Z1233,Z1233⟩,⟨(R u57 Z2074 57),Z6761,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2932 121),Z7543,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z688,Z4657,Z688,Z688⟩,⟨(R u91 Z1392 91),Z6058,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2330,Z6918,Z2330,Z2330⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z87,Z3443,Z87,Z87⟩,⟨Z929,(R (R Z4839 u8 8) u100 100),Z929,Z929⟩,⟨(R u27 Z1565 27),(R (R Z6351 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2618 u35 35) u52 52),Z7116,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z343,Z3689,Z343,Z343⟩,⟨Z1139,Z5116,Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z6560,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2821,(R (R Z7320 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1253,(R Z5847 u124 124),Z1253,Z1253⟩,⟨(R Z2141 u44 44),Z6804,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z7589 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4747 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1425 91),Z6101,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,Z6957,Z2378,Z2378⟩,Z3204⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3510,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z979 91),(R Z4887 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1614 16),Z6394,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R Z7175 u21 21) u85 85),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨Z398,Z3746,Z398,Z398⟩,⟨Z1180,Z5211,Z1180,Z1180⟩,⟨Z1958,Z6667,Z1958,Z1958⟩,⟨Z2863,Z7351,Z2863,Z2863⟩⟩,⟨⟨(R u108 Z611 108),(R Z3983 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1331,(R (R Z5978 u21 21) u85 85),Z1331,Z1331⟩,⟨Z2163,Z6837,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7661,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4768 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1501,Z6132,Z1501,Z1501⟩,⟨(R u47 Z2437 47),Z6993,(R u47 Z2437 47),(R u47 Z2437 47)⟩,(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R Z3313 u124 124) 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z776 u111 111),(R Z4773 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1506,Z6157,Z1506,Z1506⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7013,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R Z162 u8 8),Z3540,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z992,(R (R Z4898 u8 8) u124 124),Z992,Z992⟩,⟨Z1634,(R (R Z6410 u21 21) u85 85),Z1634,Z1634⟩,⟨(R u37 Z2708 37),Z7185,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z404 u80 80),Z3754,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1193,Z5264,Z1193,Z1193⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6718 u21 21) u85 85),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u128 Z2887 128),Z7371,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z642,(R (R Z4039 u8 8) u124 124),Z642,Z642⟩,⟨Z1349,Z5986,Z1349,Z1349⟩,⟨(R u108 Z2200 108),Z6857,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7685,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3355,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z840 1),(R Z4800 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1525,Z6194,Z1525,Z1525⟩,⟨Z2551,(R (R Z7055 u21 21) u85 85),Z2551,Z2551⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3591,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1028 116),Z4948,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1757,Z6453,Z1757,Z1757⟩,⟨Z2766,(R (R Z7225 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,⟨Z1214,Z5452,Z1214,Z1214⟩,⟨Z2053,Z6742,Z2053,Z2053⟩,⟨(R u128 Z2905 128),Z7509,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u16 Z675 16),Z4446,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1380 91),Z6023,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6899,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3403,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z4822 u8 8),Z908,Z908⟩,⟨Z1545,Z6245,Z1545,Z1545⟩,⟨(R u116 Z2580 116),(R (R Z7095 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z296,Z3641,Z296,Z296⟩,⟨Z1112,Z5073,Z1112,Z1112⟩,⟨(R u37 Z1879 37),Z6496,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2799,Z7270,Z2799,Z2799⟩⟩,⟨⟨Z509,Z3840,Z509,Z509⟩,⟨Z1239,Z5606,Z1239,Z1239⟩,⟨(R u121 Z2106 121),Z6771,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z703,Z4690,Z703,Z703⟩,⟨(R u27 Z1397 27),Z6070,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),Z6924,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3469,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,(R (R Z4849 u8 8) u100 100),Z934,Z934⟩,⟨(R u91 Z1580 91),Z6364,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 (R u99 Z2630 99) 116),Z7129,(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩⟩,⟨⟨Z350,Z3696,Z350,Z350⟩,⟨(R Z1144 u85 85),Z5146,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1932 101),Z6606,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2832,(R (R Z7329 u21 21) u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z576 16),Z3877,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5958,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,(R (R Z6812 u21 21) u85 85),Z2150,Z2150⟩,⟨(R u57 Z2956 57),(R (R Z7609 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 (R u16 Z728 16) 47),(R Z4753 u8 8),(R u47 (R u16 Z728 16) 47),(R u47 (R u16 Z728 16) 47)⟩,⟨(R Z1469 u21 21),Z6114,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 Z2388 47),(R (R Z6965 u21 21) u85 85),(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u16 Z783 16),(R Z4782 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1510,Z6170,Z1510,Z1510⟩,⟨(R u57 Z2493 57),Z7034,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z167 u8 8),Z3548,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1006,Z4904,Z1006,Z1006⟩,⟨(R u128 Z1645 128),(R (R Z6418 u21 21) u85 85),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u101 Z2732 101),Z7204,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3769,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1197 u85 85),Z5316,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1988 101),Z6723,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u116 Z2892 116),Z7395,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z648,Z4131,Z648,Z648⟩,⟨Z1353,Z5997,Z1353,Z1353⟩,⟨(R u108 Z2253 108),Z6872,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3111 57),Z7720,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z878 u85 85),(R Z4806 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1531,Z6203,Z1531,Z1531⟩,⟨(R Z2563 u52 52),Z7060,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3602,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1032,Z4962,Z1032,Z1032⟩,⟨(R (R Z1762 u97 97) u100 100),Z6462,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2776 u38 38),Z7235,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z482,Z3822,Z482,Z482⟩,⟨(R Z1224 u8 8),(R Z5466 u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2060 u100 100),Z6750,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u57 Z2918 57),Z7519,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z680,Z4525,Z680,Z680⟩,⟨(R u91 Z1384 91),Z6045,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z6905,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,(R Z4827 u8 8),Z914,Z914⟩,⟨Z1550,Z6264,Z1550,Z1550⟩,⟨Z2584,(R (R Z7101 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨(R Z321 u8 8),Z3658,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1132,Z5090,Z1132,Z1132⟩,⟨(R (R u37 Z1888 37) u38 38),Z6521,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2803,(R (R Z7307 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z522 27),Z3859,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1244,Z5661,Z1244,Z1244⟩,⟨Z2124,(R (R Z6793 u21 21) u85 85),Z2124,Z2124⟩,⟨(R u121 Z2944 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z707,(R Z4735 u8 8),Z707,Z707⟩,⟨(R u27 Z1401 27),Z6078,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2355 u38 38),(R (R Z6946 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),(R (R Z4861 u8 8) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),Z6377,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2677 116),Z7146,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z383,Z3716,Z383,Z383⟩,⟨Z1148,Z5188,Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z6622,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2854,Z7335,Z2854,Z2854⟩⟩,⟨⟨(R Z589 u44 44),Z3882,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5965,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2156 108),Z6821,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2980 121),(R (R Z7630 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u47 (R u16 Z733 16) 47),(R Z4757 u8 8),(R u47 (R u16 Z733 16) 47),(R u47 (R u16 Z733 16) 47)⟩,⟨Z1483,(R (R Z6120 u21 21) u85 85),Z1483,Z1483⟩,⟨(R u47 Z2401 47),Z6974,(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z790 16),(R Z4787 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1514,(R (R Z6182 u21 21) u85 85),Z1514,Z1514⟩,⟨(R u121 Z2519 121),Z7041,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z184,Z3566,Z184,Z184⟩,⟨Z1016,(R Z4911 u100 100),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6426 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2748 u85 85),Z7212,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z434 65),Z3782,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z5352,Z1201,Z1201⟩,⟨Z2011,Z6731,Z2011,Z2011⟩,⟨(R u116 Z2897 116),(R (R Z7493 u21 21) u85 85),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z666,Z4290,Z666,Z666⟩,⟨Z1357,Z6005,Z1357,Z1357⟩,⟨(R (R u108 Z2272 108) u124 124),Z6887,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R u57 Z3118 57),Z7746,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R Z4811 u8 8),Z894,Z894⟩,⟨Z1536,Z6211,Z1536,Z1536⟩,⟨(R u116 Z2568 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3616,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1036,(R Z5051 u124 124),Z1036,Z1036⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6481,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨Z2781,Z7245,Z2781,Z2781⟩⟩,⟨⟨Z492,Z3826,Z492,Z492⟩,⟨Z1228,Z5490,Z1228,Z1228⟩,⟨Z2064,Z6754,Z2064,Z2064⟩,⟨(R u57 Z2929 57),Z7528,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z685 16),Z4598,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1389 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z6911,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,(R (R Z4835 u8 8) u124 124),Z924,Z924⟩,⟨(R u27 Z1554 27),Z6286,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,Z7110,Z2592,Z2592⟩⟩,⟨⟨Z331,Z3666,Z331,Z331⟩,⟨Z1136,Z5098,Z1136,Z1136⟩,⟨(R u101 Z1893 101),Z6538,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2808,Z7314,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z548 91),Z3863,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1250,Z5736,Z1250,Z1250⟩,⟨Z2137,Z6798,Z2137,Z2137⟩,⟨(R u57 Z2948 57),(R (R Z7582 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z717,(R Z4740 u8 8),Z717,Z717⟩,⟨(R u91 Z1421 91),Z6094,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6951,Z2374,Z2374⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),(R (R Z4866 u8 8) u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1597 91),Z6390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7161,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z391,Z3742,Z391,Z391⟩,⟨Z1168,Z5204,Z1168,Z1168⟩,⟨(R u101 Z1940 101),Z6663,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2858,Z7343,Z2858,Z2858⟩⟩,⟨⟨Z605,(R Z3977 u8 8),Z605,Z605⟩,⟨Z1326,Z5973,Z1326,Z1326⟩,⟨Z2160,Z6829,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7646,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u47 Z744 47),(R (R Z4765 u8 8) u124 124),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R Z1498 u85 85),Z6129,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2406 47),Z6982,(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4795 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1518,Z6187,Z1518,Z1518⟩,⟨(R Z2537 u97 97),Z7047,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z191 u100 100),Z3575,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u116 Z1022 116),Z4925,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1726,(R (R Z6439 u21 21) u85 85),Z1726,Z1726⟩,⟨Z2757,(R (R Z7217 u21 21) u85 85),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5432,Z1206,Z1206⟩,⟨(R (R Z2034 u8 8) u38 38),Z6736,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2901,Z7501,Z2901,Z2901⟩⟩,⟨⟨Z671,Z4346,Z671,Z671⟩,⟨(R u27 Z1369 27),Z6018,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2276,Z6891,Z2276,Z2276⟩,⟨(R u121 Z3137 121),Z7805,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3386,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R (R Z4816 u8 8) u100 100),Z904,Z904⟩,⟨Z1540,Z6237,Z1540,Z1540⟩,⟨Z2574,Z7087,Z2574,Z2574⟩⟩,⟨⟨Z287,Z3633,Z287,Z287⟩,⟨Z1108,Z5066,Z1108,Z1108⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z6486,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,⟨Z2790,Z7254,Z2790,Z2790⟩⟩,⟨⟨Z504,Z3833,Z504,Z504⟩,⟨Z1235,Z5591,Z1235,Z1235⟩,⟨(R u121 Z2093 121),Z6762,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z7544,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z689,Z4659,Z689,Z689⟩,⟨(R u91 Z1393 91),Z6061,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2335,(R (R Z6919 u21 21) u85 85),Z2335,Z2335⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z930,(R Z4843 u8 8),Z930,Z930⟩,⟨(R u27 Z1566 27),(R (R Z6352 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2621 116),Z7118,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z346,Z3690,Z346,Z346⟩,⟨Z1140,Z5123,Z1140,Z1140⟩,⟨(R u101 Z1901 101),Z6561,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2827,(R (R Z7321 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z5849,Z1254,Z1254⟩,⟨(R u108 Z2144 108),(R (R Z6806 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),(R (R Z7591 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4748 u8 8) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1426 91),Z6102,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,(R (R Z6959 u21 21) u85 85),Z2379,Z2379⟩,Z3209⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨(R u91 Z980 91),(R Z4890 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1618 16),(R (R Z6401 u21 21) u85 85),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z7176,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z400 u80 80),Z3747,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1181,Z5218,Z1181,Z1181⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6668,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2869,Z7354,Z2869,Z2869⟩⟩,⟨⟨(R Z612 u80 80),(R Z4006 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1332,(R (R Z5979 u21 21) u85 85),Z1332,Z1332⟩,⟨Z2168,Z6840,Z2168,Z2168⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7664,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4769 u8 8),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1502,Z6137,Z1502,Z1502⟩,⟨(R u47 (R u16 Z2439 16) 47),Z6995,(R u47 (R u16 Z2439 16) 47),(R u47 (R u16 Z2439 16) 47)⟩,(R u128 Z3306 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40499 ok40499)
