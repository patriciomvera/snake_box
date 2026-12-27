import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s25423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 10773132748219717271556) (lf 954865384912748602) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57730333745223) (lf 9371972909123995729972) (lf 57730333745223) (lf 57730333745223)) (lf 128108474212521)) (node (node (lf 1400971) (lf 3457383) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 1080980468130512980) (lf 12550758563) (lf 12550758563)) (node (lf 122609976533143) (lf 78074452492296) (lf 122609976533143) (lf 122609976533143)) (lf 958547)) (node (node (lf 14429642899) (lf 1143997877564981272) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741415444) (lf 6641584554839210524696) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101288605) (lf 93468018163726) (lf 15101288605) (lf 15101288605)) (lf 17249050875)) (node (node (lf 86441664369572614550798350) (lf 954870334661230632) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 13134604255219359170596) (lf 122060286967896) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141303956250849))) (node (node (node (lf 1204363) (lf 3473719) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 1144016569262653498) (lf 15369281669) (lf 15369281669)) (node (lf 1794255) (lf 9298122889031309770816) (lf 1794255) (lf 1794255)) (lf 16040943787)) (node (node (lf 10738581640) (lf 3375481) (lf 10738581640) (lf 10738581640)) (node (lf 97318524477583) (lf 1135024763170685014) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426882073) (lf 8560181037701221892104) (lf 66526426882073) (lf 66526426882073)) (lf 8389566517)) (node (node (lf 88520954929289) (lf 1008892087766876188) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 8265105198911463276568) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 8191093040436098662420) (lf 69825498701855) (lf 69825498701855)) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 1144021519011135528) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 7084306415907579953182) (lf 12819325087) (lf 12819325087)) (lf 131407277777095) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 1116998270033264704) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 9150593976835685220424) (lf 5839167571) (lf 5839167571)) (lf 69826572574767)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1035953271707844708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622509769) (lf 118757591285786) (lf 123709622509769) (lf 123709622509769)) (lf 13872528070710125199448)) (node (node (lf 1269787) (lf 810734803673841694) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9150341751067296202780) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 8560181047596826542106) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023808609)) (node (node (lf 10625756950164884652056) (lf 1116988374428614702) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197630113) (lf 9150449844055423057960) (lf 141300197630113) (lf 141300197630113)) (lf 62129454243881) (lf 3195157))) (node (node (node (lf 79791760605869319544422404) (lf 3227993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 1080973871060746312) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416725) (lf 9372063005305799114848) (lf 16443416725) (lf 16443416725)) (lf 62129856913457)) (node (node (lf 6641530511650192507012) (lf 900827138058944536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 1117024658312331376) (lf 132504104607919) (lf 132504104607919)) (node (lf 8265118743802991411352) (lf 1622086) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1121530463204868280)) (node (node (lf 1946378261) (lf 1035914785042776094) (lf 1946378261) (lf 1946378261)) (node (lf 104466155389082) (lf 7084387479601361141788) (lf 104466155389082) (lf 104466155389082)) (node (lf 141302345490593) (lf 140748897910826) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002361)) (node (node (lf 15100813469) (lf 1026919680415924276) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 7084387489496965791790) (lf 56630687899719) (lf 56630687899719)) (lf 108807751488355205353373736) (lf 3359007)))) (node (node (node (node (lf 286727) (lf 3326251) (lf 286727) (lf 286727)) (node (lf 10773348927599102173188) (lf 1008908580441292858) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5973286921) (lf 7822284280641524072506) (lf 5973286921) (lf 5973286921)) (lf 136904835670185)) (node (node (lf 148437156880390) (lf 3342697) (lf 148437156880390) (lf 148437156880390)) (node (lf 1450149) (lf 1135023663659057236) (lf 1450149) (lf 1450149)) (node (lf 999917878962077846) (lf 7305577260705321746440) (lf 999917878962077846) (lf 999917878962077846)) (lf 2007251)) (node (node (lf 7895918115861830975622) (lf 810733704162213916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101167217803412) (lf 7822284261949826400280) (lf 101167217803412) (lf 101167217803412)) (node (lf 16980386005) (lf 118756785979406) (lf 16980386005) (lf 16980386005)) (lf 17249050869)) (node (node (lf 88521357582479) (lf 1008913530189774888) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 9371954881531346681884) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 140753058660456) (lf 16443580645) (lf 16443580645)) (lf 9482770506747171700960))) (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 954868683447631936) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 9371954901322555981888) (lf 1925315) (lf 1925315)) (lf 1974507)) (node (node (lf 11812470920) (lf 3473785) (lf 11812470920) (lf 11812470920)) (node (lf 131403519221903) (lf 1026943873429831776) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972287513) (lf 8560289124092278980616) (lf 48933972287513) (lf 48933972287513)) (lf 16712114405)) (node (node (lf 119307817394325) (lf 1035935127148740636) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825639465) (lf 9372026936926361485336) (lf 3825639465) (lf 3825639465)) (node (lf 1576329145255452702) (lf 8560181044298291658772) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 140203773386943)) (node (node (lf 1318945) (lf 864786795295408174) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 8855220868584682405918) (lf 17114325151) (lf 17114325151)) (lf 1071984270166999238) (lf 3178761))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 1144019867797536832) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430134419) (lf 8855473093253559795784) (lf 14430134419) (lf 14430134419)) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 1117018065000661092) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441666201) (lf 1310752) (lf 119311441666201) (lf 119311441666201)) (lf 13872528070709319761976)) (node (node (lf 1270046982769180699) (lf 864777999202385950) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416524441) (lf 7895990175650529263644) (lf 12416524441) (lf 12416524441)) (node (lf 53332690018337) (lf 8191120068630932701216) (lf 53332690018337) (lf 53332690018337)) (lf 70927023611969)) (node (node (lf 10625756967207516209176) (lf 1144009972192886830) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1153027620231053472) (lf 8855337967672552390696) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 66528037642341) (lf 3326229))) (node (node (node (lf 11342520455) (lf 3244383) (lf 11342520455) (lf 11342520455)) (node (lf 128104984289417) (lf 1135017066589290568) (lf 128104984289417) (lf 128104984289417)) (node (lf 52232641470535) (lf 9150666049822886068324) (lf 52232641470535) (lf 52232641470535)) (lf 13577380161132323209264)) (node (node (lf 7822230220957683957892) (lf 963877532842246168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686377) (lf 1144046256076603504) (lf 16174686377) (lf 16174686377)) (node (lf 9150593986187708924056) (lf 1900648) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8389615675)) (node (node (lf 10537361557) (lf 1135014319085289502) (lf 10537361557) (lf 10537361557)) (node (lf 1126004372998013082) (lf 9297996768450533867548) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345441441) (lf 118759067680816) (lf 141302345441441) (lf 141302345441441)) (lf 141304358969585)) (node (node (lf 123708011454617) (lf 1080962875944468532) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468229559387742214) (lf 8855301942174068244526) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 128108608659625) (lf 3277089)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 1035930178205564986) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125705) (lf 9298059835337991585850) (lf 119310502125705) (lf 119310502125705)) (lf 9150666052579047833768)) (node (node (lf 13892837519) (lf 3285391) (lf 13892837519) (lf 13892837519)) (node (lf 61026184060971) (lf 1008923977362178134) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106603593) (lf 84671522357256) (lf 48934106603593) (lf 48934106603593)) (lf 137455329886418)) (node (node (lf 48930482233365) (lf 864776899690758172) (lf 48930482233365) (lf 48930482233365)) (node (lf 134152566636692) (lf 7896107267041817853976) (lf 134152566636692) (lf 134152566636692)) (node (lf 138553499271380) (lf 84672327663636) (lf 138553499271380) (lf 138553499271380)) (lf 70927023726687)) (node (node (lf 122608365609119) (lf 1035935127954047016) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 9371972895929856196636) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 9482770504547611443392))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 1008911878976176192) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173398139018) (lf 9298239982621621616704) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 16980517093)) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 131404458746027) (lf 1080987068958376032) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526963769369) (lf 140747018862606) (lf 66526963769369) (lf 66526963769369)) (lf 16980549845)) (node (node (lf 101715631349897) (lf 1116999920441557020) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 8264852999531353325596) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 8560289130689348747284) (lf 140202833862815) (lf 140202833862815)) (lf 1153061708313116862)) (node (node (lf 35736342749209) (lf 954870335063883822) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543153) (lf 9150593953745941037086) (lf 4362543153) (lf 4362543153)) (lf 1071983720075411622) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 963880280748900424) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7852433429) (lf 8265105231896812109908) (lf 7852433429) (lf 7852433429)) (lf 9372026984762366017742)) (node (node (lf 83418980840616371454885892) (lf 783709907374686232) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1369155862660497448) (lf 1144039662764933220) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709622493337) (lf 1343524) (lf 123709622493337) (lf 123709622493337)) (lf 136905641238713)) (node (node (lf 120409073901723) (lf 954849991749959710) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 9150368772665060474908) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 127554087092256) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 70926889525345)) (node (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 1728707) (lf 8486529186987256873000) (lf 1728707) (lf 1728707)) (lf 66527500738601) (lf 3473689))) (node (node (node (lf 92919001325701) (lf 3375457) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 963886877818667092) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12617996333166656798742) (lf 9372063014101892137072) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 141303419363561)) (node (node (lf 5838675991) (lf 1026927927625547800) (lf 5838675991) (lf 5838675991)) (node (lf 12953460905) (lf 1144050654123114616) (lf 12953460905) (lf 12953460905)) (node (lf 1794203) (lf 140752387571806) (lf 1794203) (lf 1794203)) (lf 17114816747)) (node (node (lf 18144022454287) (lf 878300894658461736) (lf 18144022454287) (lf 18144022454287)) (node (lf 3959857181) (lf 8855301932278463594524) (lf 3959857181) (lf 3959857181)) (node (lf 15369789603) (lf 140749300564016) (lf 15369789603) (lf 15369789603)) (lf 141304358904001)) (node (node (lf 2885984291) (lf 1135006071473012788) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 8855274923874838855732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835915977) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 1116994971498381370) (lf 15369314469) (lf 15369314469)) (node (lf 118760746303624) (lf 9371846814931498893376) (lf 118760746303624) (lf 118760746303624)) (lf 2056427)) (node (node (lf 11879440521) (lf 3482023) (lf 11879440521) (lf 11879440521)) (node (lf 61026049810447) (lf 1080981567642140758) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769431) (lf 8560027915313891016712) (lf 66526963769431) (lf 66526963769431)) (lf 8121131093)) (node (node (lf 84628054252196339615170568) (lf 954848892238331932) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515687) (lf 8265096191712208519192) (lf 1515687) (lf 1515687)) (node (lf 138553499222172) (lf 8191075026037589147668) (lf 138553499222172) (lf 138553499222172)) (lf 14093889002893577404478)) (node (node (lf 122606218043535) (lf 1116999921246863400) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (lf 13208337187768711561254) (lf 3260675))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 15503515783) (lf 1035933476740448320) (lf 15503515783) (lf 15503515783)) (node (lf 16040845519) (lf 9372081002112122585152) (lf 16040845519) (lf 16040845519)) (lf 138554573144292)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 7010555477762724118670) (lf 1135030264486920288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709622509781) (lf 130851816718356) (lf 123709622509781) (lf 123709622509781)) (lf 16443416757)) (node (node (lf 7969714099905612644488) (lf 1144021518205829148) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639513) (lf 6420223628153316507676) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 8191075029336124031002) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841393)) (node (node (lf 53328528777241) (lf 1026916381881040942) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862469153) (lf 8412526037910170271784) (lf 70922862469153) (lf 70922862469153)) (lf 57731273498697) (lf 3260687))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 1026930675532202056) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916693) (lf 9150593984532266614870) (lf 14295916693) (lf 14295916693)) (lf 9372026984762097385646)) (node (node (lf 99516339658901) (lf 878304192119652376) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 1117019164512288870) (lf 106114751783081) (lf 106114751783081)) (node (lf 136904298930377) (lf 118759067680816) (lf 136904298930377) (lf 136904298930377)) (lf 136904835801273)) (node (node (lf 8043618172539877081226) (lf 1008893187278503966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11585104751532957843482) (lf 7084360458003596869660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248821471) (lf 127554355527716) (lf 17248821471) (lf 17248821471)) (lf 70926621089857)) (node (node (lf 10805813401) (lf 954870335466537012) (lf 10805813401) (lf 10805813401)) (node (lf 6778691657) (lf 9150620980841263448104) (lf 6778691657) (lf 6778691657)) (lf 62129453998121) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 3375461) (lf 110512261243017) (lf 110512261243017)) (node (lf 163831125229611) (lf 1026937272601968724) (lf 163831125229611) (lf 163831125229611)) (node (lf 122610110881943) (lf 84671522357256) (lf 122610110881943) (lf 122610110881943)) (lf 16175145137)) (node (node (lf 10268893331) (lf 1116976279800709144) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 6641530511643681980440) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 8781316789903305113614) (lf 14698569883) (lf 14698569883)) (lf 16846119099)) (node (node (lf 52229017165839) (lf 878307491728326696) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389140533) (lf 9150485866255372320796) (lf 8389140533) (lf 8389140533)) (node (lf 1876069) (lf 122059079008326) (lf 1876069) (lf 1876069)) (lf 141304224751809)) (node (node (lf 11476983971) (lf 864793392365174842) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8265006135112823734324) (lf 1646665) (lf 1646665)) (lf 132506789388489) (lf 3408169))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 10773348927599102173218) (lf 954870335869190202) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 48933166964745) (lf 9298239976024551850036) (lf 48933166964745) (lf 48933166964745)) (lf 136905372803273)) (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 8633913991695749628042) (lf 1080980471888609364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999917878962176198) (lf 8559928836122088685576) (lf 999917878962176198) (lf 999917878962176198)) (lf 1666398940121808978)) (node (node (lf 10671546503) (lf 711654512359882780) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980336853) (lf 96766553096206) (lf 16980336853) (lf 16980336853)) (lf 17249050875)) (node (node (lf 88521357615247) (lf 963862688562855976) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 9371909845535072895004) (lf 4362592315) (lf 4362592315)) (node (lf 15638241507) (lf 127557845188696) (lf 15638241507) (lf 15638241507)) (lf 141303956250817))) (node (node (node (lf 1335435) (lf 3506487) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 1144021520219095098) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925327) (lf 8855446067257749012544) (lf 1925327) (lf 1925327)) (lf 15772442795)) (node (node (lf 11812323464) (lf 3408249) (lf 11812323464) (lf 11812323464)) (node (lf 131403519221927) (lf 1135024766928781398) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526963769429) (lf 118756383326216) (lf 66526963769429) (lf 66526963769429)) (lf 7852564565)) (node (node (lf 119307817394327) (lf 1026906486276390940) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465954029718) (lf 9150548914451132366872) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825364418591) (lf 8560027921910960783380) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887615)) (node (node (lf 8191210140627843104910) (lf 810743599766863918) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 8855193846986918133790) (lf 17114325179) (lf 17114325179)) (lf 128108608413863) (lf 3514795))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 1116999922857476160) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 9371954905720602493000) (lf 14430150867) (lf 14430150867)) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 1080989264223535204) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 140747824168986) (lf 136904298930391) (lf 136904298930391)) (lf 13872528070710125199416)) (node (node (lf 32437673631771) (lf 878300893987373086) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 127553684439066) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808577)) (node (node (lf 87046201075363972919820312) (lf 1116999921649516590) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 869299194036617376) (lf 9371810772940340330536) (lf 869299194036617376) (lf 869299194036617376)) (lf 66527500755017) (lf 3227925))) (node (node (node (lf 9740205152083657170950) (lf 3342681) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128105521160357) (lf 1080973874818842696) (lf 128105521160357) (lf 128105521160357)) (node (lf 1098997070630109332) (lf 9372081019704308629600) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 70926084202545)) (node (node (lf 7822122132367603810436) (lf 954846693215076376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686383) (lf 1117024662070427760) (lf 16174686383) (lf 16174686383)) (node (lf 9150593986187843240088) (lf 130855172161606) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1153058409375531192)) (node (node (lf 2214830101) (lf 1080950781316562974) (lf 2214830101) (lf 2214830101)) (node (lf 137451705688234) (lf 7379535384781250838556) (lf 137451705688234) (lf 137451705688234)) (node (lf 17248821465) (lf 8560262121186212380714) (lf 17248821465) (lf 17248821465)) (lf 141304359002353)) (node (node (lf 123708011454621) (lf 1026927929504596020) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468229559387750471) (lf 8264979110216524578862) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 132506789404901) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3359023) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 1008913531397734458) (lf 11342749859) (lf 11342749859)) (node (lf 7047028745) (lf 7896071256936496496698) (lf 7047028745) (lf 7047028745)) (lf 9150666052579048063176)) (node (node (lf 148437157003279) (lf 3162479) (lf 148437157003279) (lf 148437157003279)) (node (lf 11812552868) (lf 1135023667417153620) (lf 11812552868) (lf 11812552868)) (node (lf 999917328870719638) (lf 7969660047360073564168) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056419)) (node (node (lf 1253401) (lf 878300893853155356) (lf 1253401) (lf 1253401)) (node (lf 134152768102564) (lf 8855301930079440338968) (lf 134152768102564) (lf 134152768102564)) (node (lf 15101239453) (lf 127552879132686) (lf 15101239453) (lf 15101239453)) (lf 2105597)) (node (node (lf 122606352326807) (lf 1026913083346157608) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 8855464061865049227292) (lf 4228341807) (lf 4228341807)) (node (lf 15638241445) (lf 140753461313646) (lf 15638241445) (lf 15638241445)) (lf 9482770506747171700928))) (node (node (node (lf 1597603) (lf 3244349) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 8855464081656258527296) (lf 1925339) (lf 1925339)) (lf 16980467941)) (node (node (lf 1204243) (lf 3506553) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 1035951068926492768) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426865689) (lf 81373390077966) (lf 66526426865689) (lf 66526426865689)) (lf 16712114389)) (node (node (lf 101715094446217) (lf 1080949681804935196) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 8781541973183208931348) (lf 140202833862875) (lf 140202833862875)) (lf 1153061709118554334)) (node (node (lf 18144022470681) (lf 878307492130979886) (lf 18144022470681) (lf 18144022470681)) (node (lf 9371810785588751483038) (lf 8855301933377975222302) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1071984270166999206) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 1144021520621748288) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 9150620998433449492552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192058031)) (node (node (lf 83417800140907063963435012) (lf 711652313336627224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 1135032459752079460) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043033) (lf 118757993938976) (lf 136903762043033) (lf 136903762043033)) (lf 141303956283625)) (node (node (lf 1270046982634954770) (lf 878307491057238046) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 16711622825) (lf 8412499009715336232988) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 96767761055776) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590897)) (node (node (lf 10805829789) (lf 837768496066019380) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933327044768) (lf 9150485872852442087464) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129454227529) (lf 3375385))) (node (node (node (lf 13490004103) (lf 3277151) (lf 13490004103) (lf 13490004103)) (node (lf 6789194545579406164104) (lf 1135017070347386952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12617996333166656897094) (lf 9372026978707803340900) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16175194345)) (node (node (lf 7822230220957885309060) (lf 1008889888743620632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581233) (lf 1144046259834699888) (lf 1581233) (lf 1581233)) (node (lf 1827035) (lf 1949806) (lf 1827035) (lf 1827035)) (lf 8523833403)) (node (node (lf 10805813397) (lf 1144001176099864606) (lf 10805813397) (lf 10805813397)) (node (lf 4362559541) (lf 9371783744745506291740) (lf 4362559541) (lf 4362559541)) (node (lf 1153045214564909216) (lf 122057602613296) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304358969569)) (node (node (lf 15101075617) (lf 1080971125033140276) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 9372026949020989390894) (lf 127007486189767) (lf 127007486189767)) (lf 136905372803303) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1035935129162006586) (lf 125906229436579) (lf 125906229436579)) (node (lf 128106595147913) (lf 9298167921729048674362) (lf 128106595147913) (lf 128106595147913)) (lf 9150666052578913616040)) (node (node (lf 13892968591) (lf 3309935) (lf 13892968591) (lf 13892968591)) (node (lf 61026184060967) (lf 1026938372113596502) (lf 61026184060967) (lf 61026184060967)) (node (lf 66526426882133) (lf 8559982879317617229832) (lf 66526426882133) (lf 66526426882133)) (lf 2007157)) (node (node (lf 48929945329673) (lf 878307490923020316) (lf 48929945329673) (lf 48929945329673)) (node (lf 466967) (lf 8265042148516679974936) (lf 466967) (lf 466967)) (node (lf 123159933780124) (lf 8559982885914686996500) (lf 123159933780124) (lf 123159933780124)) (lf 70927023726655)) (node (node (lf 87421577519247) (lf 1080956278874701864) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 9150666010240467468316) (lf 8523341871) (lf 8523341871)) (lf 61029942616135) (lf 9482761497348356702400))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 1008913531800387648) (lf 11745419427) (lf 11745419427)) (node (lf 14966972615) (lf 9372026958916594040896) (lf 14966972615) (lf 14966972615)) (lf 1974501)) (node (node (lf 5570256915) (lf 3391869) (lf 5570256915) (lf 5570256915)) (node (lf 131403384971407) (lf 1117015862219309152) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426767385) (lf 87970862596116) (lf 66526426767385) (lf 66526426767385)) (lf 16980549813)) (node (node (lf 119307817394313) (lf 1134992877333479452) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120705081) (lf 8412426952121298173980) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 8781650059574266019860) (lf 122610245099679) (lf 122610245099679)) (lf 1148555359906676926)) (node (node (lf 53328528793625) (lf 963877534318641198) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362477601) (lf 9298167906335885885470) (lf 4362477601) (lf 4362477601)) (lf 1908841) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 963880284506996808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12544308436063486623764) (lf 9150548947436481200212) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9372026984762366017710)) (node (node (lf 83418980840616371656237060) (lf 810731505138958360) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1369155863667154990) (lf 1080990363735162982) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 136903762026697) (lf 1392682) (lf 136903762026697) (lf 136903762026697)) (lf 136905641107641)) (node (node (lf 8043492070650799079562) (lf 954870333990141982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341803) (lf 9297942725255005323292) (lf 4228341803) (lf 4228341803)) (node (lf 12987084341976450662432) (lf 140748226822176) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 70926889525313)) (node (node (lf 12953329823) (lf 900818890849321012) (lf 12953329823) (lf 12953329823)) (node (lf 1859779) (lf 8855464068462118993960) (lf 1859779) (lf 1859779)) (lf 57731139051561) (lf 3490073))) (node (node (node (lf 11342651529) (lf 3440993) (lf 11342651529) (lf 11342651529)) (node (lf 8560118009301034107016) (lf 963886881576763476) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122610110882003) (lf 9372081028500401651824) (lf 122610110882003) (lf 122610110882003)) (lf 132507192074417)) (node (node (lf 5838659603) (lf 1035911486507892760) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607913) (lf 1144050657881211000) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070931) (lf 5682263785514463297550) (lf 14967070931) (lf 14967070931)) (lf 17114816731)) (node (node (lf 34636831121435) (lf 837761898996252712) (lf 34636831121435) (lf 34636831121435)) (node (lf 8389091381) (lf 9298023790048298139676) (lf 8389091381) (lf 8389091381)) (node (lf 15772475619) (lf 8560262124484747264048) (lf 15772475619) (lf 15772475619)) (lf 141304358772929)) (node (node (lf 11208532131) (lf 1135014320561684532) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9297996781644673400884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835915945) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 1116999922454822970) (lf 125906229469349) (lf 125906229469349)) (node (lf 127556839325832) (lf 8855392024062220468288) (lf 127556839325832) (lf 127556839325832)) (lf 1925291)) (node (node (lf 11879587983) (lf 3359091) (lf 11879587983) (lf 11879587983)) (node (lf 91277957943850287122169894) (lf 1080981571400237142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348761) (lf 93467615510536) (lf 53332287348761) (lf 53332287348761)) (lf 8121131061)) (node (node (lf 84628054252200188107210760) (lf 954870333855924252) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515671) (lf 8855392002071987912728) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 8560009907512451268628) (lf 1826911) (lf 1826911)) (lf 14093889002893577273406)) (node (node (lf 122608365592719) (lf 1134999474403246120) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (lf 13208364209916567142438) (lf 3318163))) (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972559) (lf 8855392028460266979400) (lf 14966972559) (lf 14966972559)) (lf 1957999)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 1144037459983581280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441764553) (lf 140747421515796) (lf 119311441764553) (lf 119311441764553)) (lf 9298276040562678857908)) (node (node (lf 7969822190145161576596) (lf 756691608145297438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526453) (lf 7379454319987958022172) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 8560009910810986151962) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841377)) (node (node (lf 53330676293661) (lf 1026927929101942830) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268019740704) (lf 8855247895680004816936) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 57731273498665) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 1026930679290298440) (lf 97318121824393) (lf 97318121824393)) (node (lf 16443449557) (lf 9150666047623862812768) (lf 16443449557) (lf 16443449557)) (lf 9372022478413690945710)) (node (node (lf 117108525703317) (lf 864774700667502616) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 1135033559263707238) (lf 11879702697) (lf 11879702697)) (node (lf 123709622395033) (lf 122057602613296) (lf 123709622395033) (lf 123709622395033)) (lf 1153058410180968664)) (node (node (lf 1286173) (lf 1008913529518686238) (lf 1286173) (lf 1286173)) (node (lf 138001528610987) (lf 7379508363183486566428) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101321377) (lf 8781623046772594769956) (lf 15101321377) (lf 15101321377)) (lf 70926620958785)) (node (node (lf 106113677893785) (lf 963869285632622644) (lf 106113677893785) (lf 106113677893785)) (node (lf 827477) (lf 9150666016837537234984) (lf 827477) (lf 827477)) (lf 66527500509225) (lf 3244315))) (node (node (node (lf 7379454317793297612932) (lf 3391845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 163831125205026) (lf 1026937276360065108) (lf 163831125205026) (lf 163831125205026)) (node (lf 119311441649815) (lf 1114120) (lf 119311441649815) (lf 119311441649815)) (lf 17248952497)) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 10671562903) (lf 10671562903)) (node (lf 3825639461) (lf 7822122132363240767512) (lf 3825639461) (lf 3825639461)) (node (lf 16846119067) (lf 84671925010446) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026)) (node (node (lf 52228882915351) (lf 900812293779554344) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389140509) (lf 9298059818845317169180) (lf 8389140509) (lf 8389140509)) (node (lf 6778806309) (lf 127556637229126) (lf 6778806309) (lf 6778806309)) (lf 141304224686305)) (node (node (lf 15235113123) (lf 878307492936286266) (lf 15235113123) (lf 15235113123)) (node (lf 5973286983) (lf 8855301945472603127860) (lf 5973286983) (lf 5973286983)) (lf 132506789388457) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 963872584167505978) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803241)) (node (node (lf 25840603750407) (lf 3211625) (lf 25840603750407) (lf 25840603750407)) (node (lf 1450155) (lf 1117009265149542484) (lf 1450155) (lf 1450155)) (node (lf 999917878962176150) (lf 5682263782215928414216) (lf 999917878962176150) (lf 999917878962176150)) (lf 2056437)) (node (node (lf 14429708439) (lf 756690508633669660) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025317) (lf 8855247886883911794712) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698586269) (lf 108861181181966) (lf 14698586269) (lf 14698586269)) (lf 2072827)) (node (node (lf 105014166282395) (lf 963877533915988008) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 9150593952646429409308) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 127558247841886) (lf 128108474425509) (lf 128108474425509)) (lf 141303956119745))) (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 900825487919087680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695883) (lf 9150593972437638709312) (lf 1695883) (lf 1695883)) (lf 16846250155)) (node (node (lf 11812470926) (lf 3424633) (lf 11812470926) (lf 11812470926)) (node (lf 105015240155279) (lf 1144031962425442390) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332287332377) (lf 127552476479496) (lf 53332287332377) (lf 53332287332377)) (lf 7852433461)) (node (node (lf 119307280507017) (lf 1026927927893983260) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515577) (lf 9150593950447406153752) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452758) (lf 8781388850795878055956) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 141304358756543)) (node (node (lf 8191210140627843072142) (lf 878300895061114926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 9371702681051725103134) (lf 12819226783) (lf 12819226783)) (lf 131407143526599) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 1135012668542779456) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916691) (lf 8486529204579442917448) (lf 14295916691) (lf 14295916691)) (lf 1648379043718676526)) (node (node (lf 46731190542357) (lf 3309953) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 1080989267981631588) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622509721) (lf 96767761055776) (lf 123709622509721) (lf 123709622509721)) (lf 13872528070710125068344)) (node (node (lf 10404224882845128286226) (lf 837756401438113822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526425) (lf 9371702679952213475356) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 140747824168986) (lf 1843297) (lf 1843297)) (lf 70927023743073)) (node (node (lf 10625756967207516225564) (lf 1135002772938129454) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027620231119024) (lf 8412616109902717845544) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 66527500754985) (lf 3277077))) (node (node (node (lf 9740205152083657170948) (lf 3162463) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447385737) (lf 1117002668079775816) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (lf 70926084153393)) (node (node (lf 7822230220957885309074) (lf 954870333587488792) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460905) (lf 1135039056821846128) (lf 12953460905) (lf 12953460905)) (node (lf 9150562459341049888920) (lf 1769560) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2056315)) (node (node (lf 88521223397525) (lf 1116979578335592478) (lf 88521223397525) (lf 88521223397525)) (node (lf 137451705688218) (lf 8412553052910864777244) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101272225) (lf 108863462883376) (lf 15101272225) (lf 15101272225)) (lf 141304359002337)) (node (node (lf 12953329817) (lf 1035926879670681652) (lf 12953329817) (lf 12953329817)) (node (lf 1468220762355195910) (lf 8855274920576303972398) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 136904835916005) (lf 3211553)))) (node (node (node (node (lf 1161947396767268868) (lf 3178801) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 99517145063587) (lf 1026922978950807610) (lf 99517145063587) (lf 99517145063587)) (node (lf 57730333745161) (lf 8265006138411358617658) (lf 57730333745161) (lf 57730333745161)) (lf 9150666052579048063144)) (node (node (lf 1215997190170861574) (lf 3211631) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 1144030862913814612) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 8191020976244990836744) (lf 1777753) (lf 1777753)) (lf 2056403)) (node (node (lf 48929945346057) (lf 837755301926486044) (lf 48929945346057) (lf 48929945346057)) (node (lf 134152768102548) (lf 9298023787849274884120) (lf 134152768102548) (lf 134152768102548)) (node (lf 16980385949) (lf 140747018862606) (lf 16980385949) (lf 16980385949)) (lf 2072821)) (node (node (lf 105014166282383) (lf 1026927928699289640) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 9150611967044938924060) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 8560289168072744091736) (lf 16443547813) (lf 16443547813)) (lf 9482770506747171569856))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 963875882702389312) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 9371972915721065496640) (lf 1794187) (lf 1794187)) (lf 1925349)) (node (node (lf 1543675923) (lf 3539321) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 1035951072684589152) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769417) (lf 96766553096206) (lf 66526963769417) (lf 66526963769417)) (lf 16712114357)) (node (node (lf 119307280490633) (lf 1080971123422527516) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 122055723565076) (lf 140202833862871) (lf 140202833862871)) (lf 1153061709118554302)) (node (node (lf 35736342749213) (lf 900827139535339566) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 9150449838557864919070) (lf 1581121) (lf 1581121)) (lf 1044962122311188646) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 954873081494143048) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 9150666034429723279432) (lf 1744981) (lf 1744981)) (lf 140203907735727)) (node (node (lf 83418980732527781374738436) (lf 756688309610414104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369129474381430824) (lf 1135032463510175844) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123709622493385) (lf 127554087092256) (lf 123709622493385) (lf 123709622493385)) (lf 141303956283609)) (node (node (lf 1270046982769172498) (lf 900806796221415454) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16711622809) (lf 8486285986010308657180) (lf 16711622809) (lf 16711622809)) (node (lf 70925010280481) (lf 8560181050895361425440) (lf 70925010280481) (lf 70925010280481)) (lf 70926889590881)) (node (node (lf 106113677910173) (lf 878304193998700596) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027619828400288) (lf 9298167911833444024360) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 62129454227497) (lf 3408153))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 1144024265844047944) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12617996333166656897046) (lf 9150666050922397696102) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 17248952559)) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 1135043454868357240) (lf 16174817457) (lf 16174817457)) (node (lf 1794259) (lf 2097280) (lf 1794259) (lf 1794259)) (lf 17114833147)) (node (node (lf 87971467575444) (lf 783718703467708456) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362559517) (lf 7822284264148849655836) (lf 4362559517) (lf 4362559517)) (node (lf 6913040483) (lf 127555160834096) (lf 6913040483) (lf 6913040483)) (lf 141304358969537)) (node (node (lf 8265006124671624773784) (lf 1116991672963498036) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023060679) (lf 7379535397975390371892) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404873) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 12148088997) (lf 1080966174479351866) (lf 12148088997) (lf 12148088997)) (node (lf 128107668906121) (lf 9298239979323086733370) (lf 128107668906121) (lf 128107668906121)) (lf 1958123)) (node (node (lf 7600842271574514024582) (lf 3342703) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 1026938375871692886) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603545) (lf 7305649318299359805448) (lf 48934106603545) (lf 48934106603545)) (lf 8389599349)) (node (node (lf 48930482233353) (lf 900805696709787676) (lf 48930482233353) (lf 48930482233353)) (node (lf 1396149973103722518) (lf 9150485864056349065240) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 138553499271324) (lf 8781343814799604269076) (lf 138553499271324) (lf 138553499271324)) (lf 70927023595583)) (node (node (lf 105014032031887) (lf 1080971124227833896) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (lf 61029808365639) (lf 3195139))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 15503515811) (lf 1026926277485690944) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 9298276011418640646208) (lf 16040714439) (lf 16040714439)) (lf 2072817)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 1117015865977405536) (lf 131403384938639) (lf 131403384938639)) (node (lf 103971162662587912732344344) (lf 1212436) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16443547861)) (node (node (lf 119309428007049) (lf 1135014318951071772) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 8855148809891132719132) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 6493974574551758274586) (lf 140202699612319) (lf 140202699612319)) (lf 2105473)) (node (node (lf 53330676293663) (lf 1008901983371526190) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575985) (lf 9371954882630858309662) (lf 8657575985) (lf 8657575985)) (lf 62129454243941) (lf 3211535))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 1008916277022687304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14564368595) (lf 9150593983432754987092) (lf 14564368595) (lf 14564368595)) (lf 8855513644349823500462)) (node (node (lf 99516071190675) (lf 878300893584719896) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369155863667154984) (lf 1080990367493259366) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 119311307448473) (lf 140748897910826) (lf 119311307448473) (lf 119311307448473)) (lf 141303956185305)) (node (node (lf 8043618172539944263818) (lf 963857191004717086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3959775259) (lf 9371729701549977747484) (lf 3959775259) (lf 3959775259)) (node (lf 1585337444088872992) (lf 8560262115688654241824) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 70926889394241)) (node (node (lf 15100813471) (lf 900827139937992756) (lf 15100813471) (lf 15100813471)) (node (lf 696393) (lf 9150611973642008690728) (lf 696393) (lf 696393)) (lf 66528037642313) (lf 3522841))) (node (node (node (lf 13490135177) (lf 3490145) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 1008922874092453972) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 9372081032898448162936) (lf 119311441748167) (lf 119311441748167)) (lf 141303419363505)) (node (node (lf 2080563207) (lf 1080947482781679640) (lf 2080563207) (lf 2080563207)) (node (lf 16174686377) (lf 1144052853146370172) (lf 16174686377) (lf 16174686377)) (node (lf 16846151899) (lf 5903624714399380570126) (lf 16846151899) (lf 16846151899)) (lf 17114816699)) (node (node (lf 52229017165851) (lf 878304193193394216) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389091357) (lf 9371810766343270563868) (lf 8389091357) (lf 8389091357)) (node (lf 15504007331) (lf 8781695110963702595632) (lf 15504007331) (lf 15504007331)) (lf 141304224751857)) (node (node (lf 11476967587) (lf 1144013270727770164) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 7822284277342989189172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608430249) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 1135009370007896122) (lf 12148056197) (lf 12148056197)) (node (lf 127557845983368) (lf 9298113881832055013440) (lf 127557845983368) (lf 127557845983368)) (lf 16040943843)) (node (node (lf 11879587977) (lf 3391859) (lf 11879587977) (lf 11879587977)) (node (lf 91277957943850287122169870) (lf 1117010364661170262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526426882121) (lf 108860778528776) (lf 66526426882121) (lf 66526426882121)) (lf 8389566565)) (node (node (lf 84628054252200188107194376) (lf 963856091493089308) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564839) (lf 9150539907251877609496) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 6493992585651732906004) (lf 69825498701911) (lf 69825498701911)) (lf 141304358985967)) (node (node (lf 7010483411371519295630) (lf 1135014319756378152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (lf 131407277777123) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1080969473014235200) (lf 1384489) (lf 1384489)) (node (lf 16040714383) (lf 8265105225299742343240) (lf 16040714383) (lf 16040714383)) (lf 69826572574823)) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 1144037463741677664) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136903762043093) (lf 96767358402586) (lf 136903762043093) (lf 136903762043093)) (lf 2039929)) (node (node (lf 7969822190145161576584) (lf 878294296917508126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622761) (lf 8412471988117571960860) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 93468823470106) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023841345)) (node (node (lf 53330676293657) (lf 1035923581135798318) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 8265006128515753967656) (lf 141300197744801) (lf 141300197744801)) (lf 66528037642343) (lf 3326223))) (node (node (node (lf 9740205143286557491204) (lf 3490135) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128104984289447) (lf 1035937874786959432) (lf 128104984289447) (lf 128104984289447)) (node (lf 14564368533) (lf 9372026976508780085344) (lf 14564368533) (lf 14564368533)) (lf 1974385)) (node (node (lf 117110136316053) (lf 878307490654584856) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 1135033563021803622) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930329) (lf 127555160834096) (lf 136904298930329) (lf 136904298930329)) (lf 1153058410180968632)) (node (node (lf 18143888236565) (lf 1026907585788018718) (lf 18143888236565) (lf 18143888236565)) (node (lf 138001528610971) (lf 8264952078723155656732) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345490649) (lf 8781650068370359042084) (lf 141302345490649) (lf 141302345490649)) (lf 70926084087873)) (node (node (lf 123705863938201) (lf 1008905281906409524) (lf 123705863938201) (lf 123705863938201)) (node (lf 1459221260487163908) (lf 9298275998224501112872) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 108807456308923179341512744) (lf 3277083))) (node (node (node (lf 1171595) (lf 3359079) (lf 1171595) (lf 1171595)) (node (lf 1342104577880973346) (lf 1035944471856726100) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 122609976631495) (lf 127552476479496) (lf 122609976631495) (lf 122609976631495)) (lf 141303419314353)) (node (node (lf 14429659287) (lf 1134990678310223896) (lf 14429659287) (lf 14429659287)) (node (lf 3557072917) (lf 8855139800492854706200) (lf 3557072917) (lf 3557072917)) (node (lf 15101288661) (lf 9445426598155821203470) (lf 15101288661) (lf 15101288661)) (lf 2072701)) (node (node (lf 52228882915343) (lf 900827139132686376) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389042205) (lf 8412670146501176623132) (lf 8389042205) (lf 8389042205)) (node (lf 7047258149) (lf 140750776959046) (lf 7047258149) (lf 7047258149)) (lf 141304224686273)) (node (node (lf 1351717) (lf 900822189384204346) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 9298059832039456702516) (lf 7047028807) (lf 7047028807)) (lf 136904835899593) (lf 3522857))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 963877535123947578) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159881) (lf 7379562422871689527354) (lf 7047159881) (lf 7047159881)) (lf 132506789159081)) (node (node (lf 148436083138566) (lf 3309929) (lf 148436083138566) (lf 148436083138566)) (node (lf 1400997) (lf 1117009268907638868) (lf 1400997) (lf 1400997)) (node (lf 972895731106496662) (lf 6051198663690790535176) (lf 972895731106496662) (lf 972895731106496662)) (lf 2007267)) (node (node (lf 14429642887) (lf 783712106397941788) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 7084387477402337886232) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980336797) (lf 8560181040999756775438) (lf 16980336797) (lf 16980336797)) (lf 17249050869)) (node (node (lf 122606352326811) (lf 1008898684836642856) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 9298167905236374257692) (lf 4362592287) (lf 4362592287)) (node (lf 15369789605) (lf 130856782774366) (lf 15369789605) (lf 15369789605)) (lf 141303419248833))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 9298167925027583557696) (lf 1794243) (lf 1794243)) (lf 16980517099)) (node (node (lf 96767761825928) (lf 3449251) (lf 96767761825928) (lf 96767761825928)) (node (lf 131404458762415) (lf 1026943869671735392) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526426865737) (lf 130851011411976) (lf 66526426865737) (lf 66526426865737)) (lf 16980582645)) (node (node (lf 88520954912905) (lf 1035913685531148316) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 9371954879332323426328) (lf 4362543157) (lf 4362543157)) (node (lf 1576312652513853470) (lf 8781442893991406600212) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 140204578824415)) (node (node (lf 8191210140077751713934) (lf 837765197531136046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 7084333437505344225310) (lf 17114325167) (lf 17114325167)) (lf 131407143297191) (lf 3383707))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 1135014321366990912) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (lf 1648386740367253550)) (node (node (lf 46732801155093) (lf 702645114081869848) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 1117018061242564708) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762043081) (lf 108862389141536) (lf 136903762043081) (lf 136903762043081)) (lf 13872496542763149099064)) (node (node (lf 1270031589472165906) (lf 878304192522305566) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 16711688377) (lf 7822203199355556839452) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329689) (lf 8560262112390119358490) (lf 70925010329689) (lf 70925010329689)) (lf 70927023743041)) (node (node (lf 10625756967207516225560) (lf 1135014320159031342) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1153027620231119008) (lf 8486403086197690269736) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 57731273269289) (lf 3293461))) (node (node (node (lf 10268778631) (lf 3211615) (lf 10268778631) (lf 10268778631)) (node (lf 128105521225897) (lf 1117002671837872200) (lf 128105521225897) (lf 128105521225897)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (lf 13577380161132323209264)) (node (node (lf 7822230218758660702340) (lf 963853892469833752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450153) (lf 1135039060579942512) (lf 1450153) (lf 1450153)) (node (lf 9150593986187843141784) (lf 1818718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8523849851)) (node (node (lf 10805813403) (lf 1134993976845107230) (lf 10805813403) (lf 10805813403)) (node (lf 137451504222362) (lf 8855274910680699322396) (lf 137451504222362) (lf 137451504222362)) (node (lf 17248821409) (lf 8560181059691454447664) (lf 17248821409) (lf 17248821409)) (lf 141304359002305)) (node (node (lf 15100813465) (lf 1035935128759353396) (lf 15100813465) (lf 15100813465)) (node (lf 1468229558448218118) (lf 7822284274044454305838) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 128108608659657) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 1026927929907249210) (lf 12148056227) (lf 12148056227)) (node (lf 128107668906183) (lf 8855301948771138011194) (lf 128107668906183) (lf 128107668906183)) (lf 8855486620552901755048)) (node (node (lf 11745353871) (lf 3244399) (lf 11745353871) (lf 11745353871)) (node (lf 26941189349391) (lf 1144030866671910996) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332287348821) (lf 8559955857719852957704) (lf 53332287348821) (lf 53332287348821)) (lf 1859795)) (node (node (lf 18143619751945) (lf 878304192388087836) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296204436) (lf 9371810764144247308312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16980287645) (lf 5903651739295679725588) (lf 16980287645) (lf 16980287645)) (lf 2089087)) (node (node (lf 122606352326799) (lf 1035920282600914984) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 9298185919634883772444) (lf 8523341883) (lf 8523341883)) (node (lf 1099005867797004452) (lf 8781695132953935151192) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506746634698944))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 963877535526600768) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 9150666030031676768320) (lf 1925259) (lf 1925259)) (lf 2072811)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 1080987065200279648) (lf 105015105904783) (lf 105015105904783)) (node (lf 53332287234073) (lf 1163278) (lf 53332287234073) (lf 53332287234073)) (lf 16980549861)) (node (node (lf 119309428007061) (lf 1116978478823964700) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543145) (lf 7895918118056491204636) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8781623037976501747732) (lf 123710025162911) (lf 123710025162911)) (lf 1153061709118423230)) (node (node (lf 53328528793629) (lf 954858787842981934) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592305) (lf 9371846796239801221150) (lf 4362592305) (lf 4362592305)) (lf 1071984270166769830) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826477860678582308) (lf 954873085252239432) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5973385237) (lf 9372026963314640552008) (lf 5973385237) (lf 5973385237)) (lf 140203773452463)) (node (node (lf 83418980840616371656237074) (lf 878294296514854936) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333678120) (lf 1144039659006836836) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136904298930389) (lf 130852622024736) (lf 136904298930389) (lf 136904298930389)) (lf 136905641238745)) (node (node (lf 102815008792731) (lf 900827138461597726) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 8855220867485170778140) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1585337444088922200) (lf 122056528871456) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 70926889590849)) (node (node (lf 10805829785) (lf 864790093830291508) (lf 10805829785) (lf 10805829785)) (node (lf 1630403) (lf 9371954888128416448552) (lf 1630403) (lf 1630403)) (lf 66527500738633) (lf 3424537))) (node (node (node (lf 13490004101) (lf 3342687) (lf 13490004101) (lf 13490004101)) (node (lf 8560081976655523119240) (lf 1144024269602144328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12617969311018801217558) (lf 9298276037806919712880) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 16175194289)) (node (node (lf 2080579607) (lf 1026904287253135384) (lf 2080579607) (lf 2080579607)) (node (lf 1974449) (lf 1135043458626453624) (lf 1974449) (lf 1974449)) (node (lf 2056411) (lf 122060286967896) (lf 2056411) (lf 2056411)) (lf 16980598971)) (node (node (lf 1302559) (lf 810740301231980584) (lf 1302559) (lf 1302559)) (node (lf 8389140539) (lf 8265006121918684200988) (lf 8389140539) (lf 8389140539)) (node (lf 15504023779) (lf 130853695766576) (lf 15504023779) (lf 15504023779)) (lf 141304358904033)) (node (node (lf 1335331) (lf 1116999922052169780) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093634) (lf 8264979113515059462196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 132506789404841) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 11342749829) (lf 1080971125435793466) (lf 11342749829) (lf 11342749829)) (node (lf 127557845983430) (lf 8855337980866691924032) (lf 127557845983430) (lf 127557845983430)) (lf 1925347)) (node (node (lf 10805698697) (lf 3457393) (lf 10805698697) (lf 10805698697)) (node (lf 61026049810471) (lf 1035945571368353878) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348809) (lf 7969732104954111623176) (lf 53332287348809) (lf 53332287348809)) (lf 8121131109)) (node (node (lf 84628054252200188107210772) (lf 900827138327379996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 7896161310237346398232) (lf 1564857) (lf 1564857)) (node (lf 138553096568988) (lf 6493974571253223391252) (lf 138553096568988) (lf 138553096568988)) (lf 14093889002893577404510)) (node (node (lf 122606218076303) (lf 1116985075893731368) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 9372026939125384740892) (lf 12953575611) (lf 12953575611)) (lf 13208364209916567371814) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 9372062987713613070400) (lf 13893165199) (lf 13893165199)) (lf 2072805)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 1135030260728823904) (lf 131404458745999) (lf 131404458745999)) (node (lf 103972048137830297449857048) (lf 122055723565076) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16443547829)) (node (node (lf 6789122479188201341064) (lf 1144000076588236828) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 87971265249306) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841401)) (node (node (lf 35736342732825) (lf 1008913530592428078) (lf 35736342732825) (lf 35736342732825)) (node (lf 8657575969) (lf 7084360464600666636328) (lf 8657575969) (lf 8657575969)) (lf 66527500755045) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 1008916280780783688) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530389) (lf 9150666041026793046100) (lf 119311307530389) (lf 119311307530389)) (lf 9372026984762365821102)) (node (node (lf 117110136283283) (lf 837753102903230488) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450159) (lf 1117019160754192486) (lf 1450159) (lf 1450159)) (node (lf 136903762026649) (lf 1441840) (lf 136903762026649) (lf 136903762026649)) (lf 141303956185273)) (node (node (lf 8043618171440365453450) (lf 963877533244899358) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8254873643) (lf 6862999529118679597084) (lf 8254873643) (lf 8254873643)) (node (lf 15101321433) (lf 8781541981979301953572) (lf 15101321433) (lf 15101321433)) (lf 70926621089889)) (node (node (lf 123708011454623) (lf 954862086377865268) (lf 123708011454623) (lf 123708011454623)) (node (lf 827465) (lf 8855473075661373751336) (lf 827465) (lf 827465)) (lf 66528037642281) (lf 3162395))) (node (node (node (lf 13490266249) (lf 3514795) (lf 13490266249) (lf 13490266249)) (node (lf 163830319898658) (lf 1008922877850550356) (lf 163830319898658) (lf 163830319898658)) (node (lf 122610110881991) (lf 81372987424776) (lf 122610110881991) (lf 122610110881991)) (lf 17248952553)) (node (node (lf 5838725143) (lf 1080971123154092056) (lf 5838725143) (lf 5838725143)) (node (lf 16174817457) (lf 1144052856904466556) (lf 16174817457) (lf 16174817457)) (node (lf 14967070875) (lf 8559955861018387841038) (lf 14967070875) (lf 14967070875)) (lf 16846250171)) (node (node (lf 52229017165847) (lf 864783496760524840) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362510365) (lf 8412616103305648078876) (lf 4362510365) (lf 4362510365)) (node (lf 8634112179769926238370) (lf 118760544075846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224751841)) (node (node (lf 15235063971) (lf 1144021519816441908) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 7896071253637961613364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803301) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 1135014320964337722) (lf 15369412773) (lf 15369412773)) (node (lf 1695939) (lf 9371900858127027437632) (lf 1695939) (lf 1695939)) (lf 16846282987)) (node (node (lf 96767761825928) (lf 3252619) (lf 96767761825928) (lf 96767761825928)) (node (lf 97318524510351) (lf 1117010368419266646) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106505241) (lf 8191246156226359771144) (lf 48934106505241) (lf 48934106505241)) (lf 8389566549)) (node (node (lf 84122774184073) (lf 963877533110681628) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564823) (lf 9371900836136794882072) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 7969732111551181389844) (lf 53332690001951) (lf 53332690001951)) (lf 141304358985951)) (node (node (lf 8191075032088930599054) (lf 1144006673658003496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 6420223629252828135454) (lf 12819325103) (lf 12819325103)) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 9150548940839411433544) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856897071)) (node (node (lf 945840594210685075) (lf 3473791) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8781505959783715651726) (lf 1035953267949748324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441764505) (lf 1261594) (lf 119311441764505) (lf 119311441764505)) (lf 70926621024345)) (node (node (lf 7969822190145161560200) (lf 783713205909569566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 8855193845887406506012) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 96767358402586) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808625)) (node (node (lf 10625612834976808796184) (lf 1080959577409585198) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197695649) (lf 8855301938875533361192) (lf 141300197695649) (lf 141300197695649)) (lf 62129454243913) (lf 3178773))) (node (node (node (lf 9740205152082650513412) (lf 3211609) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104984289445) (lf 1035937878545055816) (lf 128104984289445) (lf 128104984289445)) (node (lf 134704738771093) (lf 9298276029010826690656) (lf 134704738771093) (lf 134704738771093)) (lf 70926084202601)) (node (node (lf 117110136348821) (lf 900803497686532120) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460911) (lf 1144040758518464614) (lf 12953460911) (lf 12953460911)) (node (lf 136903761928345) (lf 140749300564016) (lf 136903761928345) (lf 136903761928345)) (lf 1153058410180837560)) (node (node (lf 2214830107) (lf 1026927928028200990) (lf 2214830107) (lf 2214830107)) (node (lf 138001260044443) (lf 9297969746852769595420) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025179297) (lf 96768432144426) (lf 123710025179297) (lf 123710025179297)) (lf 116061638510497148122693696)) (node (node (lf 12953329821) (lf 1008913530995081268) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 9372080988917983051816) (lf 1630279) (lf 1630279)) (lf 108807751456828358694338600) (lf 3293467))) (node (node (node (lf 1269899) (lf 3408231) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 1035944475614822484) (lf 12550791339) (lf 12550791339)) (node (lf 118211661586583) (lf 5460875831733246869512) (lf 118211661586583) (lf 118211661586583)) (lf 1153054011731804336)) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 7852171301) (lf 8264852997332330070040) (lf 7852171301) (lf 7852171301)) (node (lf 16980386011) (lf 87970459942926) (lf 16980386011) (lf 16980386011)) (lf 1711438235534573684)) (node (node (lf 86440483642843358226989070) (lf 954855489308098600) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1423172670513905692) (lf 9298113862040845713436) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 7852564517) (lf 8781623065464292442182) (lf 7852564517) (lf 7852564517)) (lf 141304224555201)) (node (node (lf 55528894308389) (lf 900827140340645946) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528713) (lf 9298167918430513791028) (lf 4899528713) (lf 4899528713)) (lf 136904835899561) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p25423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ea23cce03130e11b44c9808100fe008c00c848d068e1b7434286930d521a9c355898b133625fc39d899f073a1cbc39683690a3619343248973131e08ec374856d064603b423c8983088236ec6d44e0388da264c00c801109ba136403d8e029c4f08dc32585ae9c0701f417780a28f9f1f3c453883088db0064008846d130e137426c807b136a380c4bb83470dba1a143538df113361ce44cf4e038ea61d1c4cd899f0d4e1bb436e83170e5d26d603e855f014111b63ae875112ee266c1a381d18d4e1b7207cc46d03a2265c4da80f91c05225e44c889681f3137426589870eba1d444bb899b073a1bb407c872e9c0701f470180a1014615944c3875d05d625da4dac07d133e1d143a3898712ee13747018e2683a311b44da81d115e21d143a38ab3148201f40f58e0585d602920e8c07d004200440e88e191c0a1d1c51884dd099e136446d8e0314522894050805b0abe07540f089491c722442702c07d0042004455d84dd099e13647018901151a29b4050805b0abe07540f0896b01c6381449b4e198eba1d1452441d19c76137426f84d703ca38640e84e3981c63812719c33504a6046c3fd88990fa126d67198e031c7226d271dce031c7301f417580a29c6f1bb43484e03803200447014e33936a0e741a28e3302660bac1e54e33936a074603e81e5014103e6216842500fe01f401280230032004429d80f903a20672713c1eb014138160628c8c936b38146ff85651369323603f807d18fe32340be8c849bff00640088415190304cc03d49b588da38943768e210d9e381432e842f084a37fc16b89b51c661caa4dac42d084a389c71b8729075214ec2638e390eba26d44758c8114a938e64d488db144a320602d8c809c6f389437686cf0cba10bc212872d1c6719542ce85f10bca38cc71ac4550d2138ce717875d1c6329d455383d914a938be5148e2d946a38ae1ec8a249c4f10b421281cf099614ea70bc07d01413816236807d00320044050841500f638347028e2109ae385a712ce250eba1d445224e2594621d4c55b4e2194821d745594e0588da197426e861314821d4c31b8aec9bfb04241914c7982ba31e2695c3e11a5511b66fe8e050b6610bc2128e2108da19cc4c98ae10caa08a436c86cf0be217941758a3d065e38947134e298eaa2aba713c42f010201fc31c8bc1142a0dac18589e89c4b29844c982c300fa008c008848d03fa089412787fb061a1e840608e0d0fa202840d4812911ea016c08e4e238f461f4a710c2ef137d11b66fe846d05de2b8270fcaed1782286270ec537034d386e559842d084a2904139875515da1bb4395872d075214ea653c6f50d2111b66fe82ef0586264c114846d194e134c26b8a6100b623d2653c07d00b202840d4842d1502329c530805b11ea13740ec8512994f1b3c36c85b3091a136426f84c7155e23d454c80f1194e1e9c42a8da90a36147c28e896315d238561d48730994f0cd43e587f7022e093c06080c703fa0c3c4f4446d932608a416185b300320044246846d194e137426788f500f62a0419a82530ff61e843e88e14994f329c26b8c81013a38667068e17885a01fc0b68512994f0064008807b1903020403e8ca719020a6464d4e1580fa02840d4811b023a03bc0628963039624aa236c5b3091a136426f84d3098e2abc47a8a8115320cd422080f104a61fdc3fd87a70f4221543e8846d0a96046a709c99b12ee1d544c34e1191d623f43aa88da9c1f2a4c1ec8a709c1b00640088e0b825a01ea704caed15e21cf45204e078eaa2bb2702c2d71bf9380e20a807a9c0301f470080a29bfb01f400c80111bfa37fc03d8e01826602926ffc07d014537f603e8415014537ee3a48a3c9bf322e442a42bf8dda1cb215ec2bd063a0afa6fbc83d0f8b22443e24df58886118a5e1c4f102a52f063778366960b03f457ec44309090f365858b0506ee2bf209fc2350aea16aa09cc13f063604e21e4c3cd062e0f225decbc3177a1d045e04df3985231743ac8c6098df30bc637873d18e137c63b9839d0e5d0d261a48270910f11dc1f8479b8f36221a41dc89f107537be18e83c49bdb0d1c37143f3879e0fca6f5c34b0dc509ce5788ab30e922902137c26f063209ca58ec34b0dc103e607d80f90a7610b40164b1996322c74591848f164937a606e84629bcf0d343714de5869a1b8258ccb171642124c58c4b178932128c58b4de38d521b6a6e1c4051b85378645787fe9bbf0cec1e34ddd82e2376e02480869bb300cc125805e900f1e6c4034dd78c2a10c26eac83f0fe721b43f94dd38e1a1a426e8cdab04ed200645888009b9f01140444dcd8092372e14a80889b9302246d5cdab1001371e27b84309b8b00ec12283ff1b87011c02f4dc1852209da6dfc6a70dbd36f601d82470afa08126ddc68310ae36e645a889c908722bc4214db7862a20546dac8b9103936ce02480889b4f0ea43768da69b6322bc3d9412182420c8a6d7c8af0fad36b63ec8dab91621ed23f7c89f0fdd21d643b88749b5311042364da78a621d943974da587461bd41b24da3887a02526d0c34503b604ea6cfc387036a0eea6cec64f1b3708dc2d84d998c7e08b414d4d979b2e31b42e68bd89b2f16d42dd8bda9b2b08c42d54d938906122c07e84e884cf03f4242425d84ce09741914d9180aa0fda10bc56d0b2d082e10582170059) (q (ReplayFast.packedGroup 6 0x148c6904ad395a629d45578aa7018e17340ff8d2295a70ca40de875d02362a0456187cd0d4a031c0ff8aab8f3e205c1804a398c6e18cc7128ae51c5228f2508c465004a0084216844b00220be4073831b062e008c1128a110836261c51c8a550b4a192434886ed1c4a38a45724a5586320c5c396868b0b5528e6216842500fe01f429c81a714aa1d2453a8a3912b12956546896b1473031c6464a118042004417c80e71452236c51a80c703fe321a473c34d068e0c6418b82f908f2119423680f9084a009401180190022123403d83f111ce133c67b80f114aa016c6508a111472324c1128d671469284602d8425003200941f8831b06320c5c216807f00fa2b4c5088539034e320c6498aab0e922b7a649c56f0b59320e17c80230022089464185d3159e1d245534c8380fe01f46418c93195232640be81ff12b92b4e56985d919492b4e17c802300222b4c2d6856f044a2b0c6b3c1ff1c61284618c83170652020403f8d13155606f43aa811b15b61f2c37687a706d21cb440e8a110c9a0e0c70189bc9a2719242d74ca18b8e0f846504a55810201fc5128a550eaa1d245348a6d0dda0da41b589fc99ef11942128019004a0fc446d8e1111d6237c3ae874911ea2404376872d0c92193447988d10b8e0f8416282ef1acd239e23c8465003200441a6807b068e11b417c80f900fa008407384e111ce236c05081e106ee231a647c8b5102d321618d831700fe01f40ce855f034d239e0128465084a00641f88319062e0ca424680f111ce2934514805b132e26bc08d87cb0f4e207418a838907060e1c5468a0112a214c463fc6f50e5d26be18d831700fe01f40d481b1033a25424cbc22b045229f44d785af1c4e193c54087471519239e0788465084a006401283f106360c5c194807f00fa123435280c71b76289447389b5034e25341c382431a6233dc0be8d1284870ca412582431b6e0c024c7c7a7103a0c52473c0f106360c5c03f807d023231fc64287cb0f4e21546d4851b02fa069c4a6447988da03e42128025004200640088e130dba0d341a08479099e130c26c80e714e2276c47383f114a201ec4b6c0c71b7511e607c8e130dba0d041a38479098e263a23cc0f91c261b744b68341069a0d1c2368019002201ec23c84bd131f263c4ed44798dba0d041a6831b062e01fc03e80210022039c270847913ba29d44758a55018e03bc02d8c8f132e256223cc6dd069a13841a0834706360c5c03f807d1c8211e44e788d30e9203bc4fa8e1d128111e600880210dba0d041a680e7068e0c6c18b807f00fa11e451488db144a031c077805b1c8625224cbc997034d11e600880210dba0d041a680e706360c5c03f807d0eba1d2472280ef08f2254470e8a8c9c8b1d241a68317010201fc48086ed06d20dac46b487d917221f223cc07f00fa03bc063847914da25ac02d8e43834e323c4cbc477132d11e6376872d0e5e14dc4a6896308f219244b04e41885a144271fca890eaa28a271cc9f10eaa273a709c42d0d4e1aac3568e131c72276a709c6ab0d4e10b47098e3989861442471c8e314f229340ff805b1c63174c64c4e138d561a9c236842d0a221aa454981ff0d5629c401186ad00220894010801909ba136407388e700f62944063805b190d25b623683471c2625b425e898e92db11b47098347062e020403f896d14e228a42618a750eaa1d245448a8d0dda0da41b58a009c270d041a68347064a0c5c040807f091a234c4e789db098e130c4e989dd00b61d743aa8749037a27a44f889f502361bb43e583690e5a1e9c4e5864d103a0e0c4d18e0384520c524b6c34712da263e516836b1c2525b607c846d12da38e4063802100220d041a680e7068e0064263807b131e289402d8c8f0bb2174c51e86331469263e0088019069a131c03d84c301f211b44c7896d1c72031c010834101ce0c6c18c8317084a01fc03e80251c621a2c2d685ab110e069c701875d0eaa2a5c376864915c9380e52a8e0312b12a5e3aa87491c761bbc57a498f92da00840088341069a039c18d831700fe01f44c781a7152d38c618b808100fe0da42618e311c7638f61b58a089c771d241b58a209c630c5c040807f06d2131c26186d30e5a1cbc32484730d2215bc718875d06d6285271cc34d068e0c5c46d88f311ce130c4c3c8eb1c221d743a488f512021bb4324872c92db00840088341069a039c1a38317010201fc4b6836b130e384e18b808100fe28141b486f50dde2a9439e8aa0952f006400888f3152e258406384c700f62974701c05b1919263e010801106820d340738019131e23cc54b80c7098e11dc03d8a5d1b77016c647899787fa32224c7c02100220d041a680e7068e0c5c040807f12da0dac4c789878986261c46b8e110dde0da24c3c0c7130d263e18d8317085a1094040807f00fa28141b486f50a72150c2af819c930f0d3418b808100fe006400884c7098601ec23c8a5513fa1d241b486f514d925b61a683470032004451688db098e031c03d8a2508f3016c2e38c8e88db03e4040807f091a265c23689931c06261c23c89771c261d24353899f0dba1bb418b8325069a0d04397872d06d223344b7851b0c9a19244b981bd12da263c1c1822d1b76260c25e853712fe24ec06380ef022e36d618a8db50f9536ee24680f1062a208c3d1885d1b5211c44bf83e109a6) (ReplayFast.packedGroup 6 0x3814520419f833e0c7c0d14c99848611e407c89ed125e32cc2128025003203240618a8511f212fc26a83f114ca331c1fe8ccc94eb073413989af875226ba475c92f13da020403f837d06e2387a23cc8eb048632644978479085a29d42b285110d660c3419d8ca891d7090c64c892f11d6299423c8a8508da01f424680c101b223e419a816b194213042868a9d15da1104078869f08a6213c3cf87cd023233de02c80a0994310b4040807f0a222f0450c8ca11953388431a8ae099432acc2168425010201fc19d83c7073a0e6c578853f12ca14840d98d3906aa3522419c35514311e963d288329933090c4758a6508f210b4010801102b6326407184db0a2532660ad824311d6299423c8a85085a144c26d88f9018a32d2647c2f70149323617b8c87873a0f2a53ac07f02d923ae121847911d623e453a83f90266383419f807f14ba320c0b6892e990710b454bc15b0a2d29d6121847911d623e403e8a750252028253ac33f1472295452ec6b3061929562168516947301f40ec80a091d700441fc8019021601ec47584e8930f087c2c748eb80fa15940504479848611b407c8425010201fc01280190022123435c847909a2133425c88f914ca0fc403d8a9d01e2016c6508ad7130e31f44758a19136b0e5c1b048eb8bb2174c5708ac71c4e324c4e0831d11d5261e12184791482261c578873d0a122bb24c3c243148203e423684b9153a13345328425003200941f8801109a201ec47c805b19422b5c078848d130e26d4324872d0d1616a24dac48d01f211b412184d111f2133453284b9084a006401283f1153a03c4008807b00b6328456b8a41130e2b843a98aed0dda26d4397498780b60c741d383a91a2627044b28ae1058e08a40d885d91c6511e635c824308da1234559898715c211e454e84bb097e110c53288f900b625b452082730eaa06f457686ed0d2228e41d383a91382259411482c501de38cc2e385d315ae15bc5634a3980b626bc39689650c9219340778ad7138208ac2e382c51c6526be03f807d020a38724b6c33b0d7225b223cc243130e11e457049878d72261c710447984861ae423680f908f2261e19d896d88ba0c32475c335067608a41c58315103a1e9c3e583c7061a06a4060811688f3119455986b9148209cc70d875515da1bb423c88eb11f2037418648eb8c9a27041c2864915ae08ac2328425004a00641fb832f1566123408580f1037a139c47589599b6a046a475c059083511e6232842d084a020403f807d062e0c6c1b4872f143214ec0ce836d039624ba121c46d01f210940128019002211e4232824311c623ac26984d70d56133c1f889d311a601ec36e89dd00b60c641a38ca1139e27943ae87490b5e27a432489f491d703e4471824308f211b447589dd12b21aa436e8347139e38e43ae863113d1256647189dd13ae11940128021085a112c2178023091a27844ac84df11a603c44b686dd062e0d1c4e78e390eba1d244f489f50dda1a4439686490aed25b634286a71c7227c43a8873b13d227d41ce872d0e5e18ec324851b13ca36a411585bb042e216c440c8991101256647189e113ae0f644e948eb91c6275c2328425004a006400884dd09b201ec1f888d313a6016c65089e511ce0f644f048e78d52324c18c86dc91c71ab41a086dc848711e4232846d01f2109401280230042006400882f904861b7434386a90d56089447384dd09b2039c03d83f111c623ac477896d14b123ae0ff83d911be031c6918c870b9a16ec1268a6114ba347433785a891cf03e412186dd0d4e1aac720424388da0ca417c847908ca03e4216842500fe01f40108011091a0c5c18d83470da60d3447384d909a6039c4ac88eb145228c446d86a5018e03c44c389f90486292472086ed0e5e146c29d8da9033a21540d487a70f96045a121c465085a1094387851d071e14e41218d30930f020403f83690dde1bd4522873b149123ae2328025004210b4225831711d6261c4d7868b06d628243778ca7156e1cf455d49af810201fc1b48e3c91371e9c44d8682930f03c418d8319062e0ca4232808100fe06f43ae8749130e26bc1b48a3915022a343248a54947306f407880c7022e38ec3e5872f0f4e146c42a8da8935f03c434589af0b5a110406383df022e11bc4cbcdf90f95261e3a48025004210b422589870d1626bc4cb8ca7152d26be71f86ed1519265e3aa81bd0652031c08b8e3b0f961bb43d38adb143a20741158c8c930f1094216808100fe0da44c3853b0e5e38ea4c3c07f00fa067421681cb0a2523ae0128021085a112c21780231c2223ac4c389ae92b311e42328025004210b447384d3089613641a686d3068e11b419480f9085e10940118019091a25641fb8c83132e384447589af8eba1d2447a89010dda1a443188576932f0c6418b8329010201fc0788a3914ea265c4d78e3f0e92046c54687cb0dda1e9c1b4881d140232361c18314990728a446d8a3988821a9406380f102321f343cf8a11909e114a4acc8e709a613641a686d3068e0c6c18c831708da0ca417c847901f2020403f80230022123451c8225142210442d6868b06d2256451488db146a1a9406380f103fe04641808ad3991e1f324acc02100220be40738465085a109403f807d130e03c45698d130a72069c71d842d08ca109429c8a75154e2aec4ac80c703fe))) (q (ReplayFast.packedGroup 6 0x11e44824255823a131426d84d101f2123419b825508f2246448a891d0d32176c36388a10f4e21540f3844108d60f844938673120603dc6d4851b0a4624dc376872b1be21924340c9110eb224aa339c07f00fa067c07d8531033a24dc1cd8743122111ae03f807d08de11ac07b851b033e240a23cc1e708f20574664447980fe32fa12ac11d09a229520d5c3451919047607c807d0032004424684790ce604740d583390d0223d43a18737148a266c48089330f9a133425c807b14d22a8402d85db01e231dc061893f13e2046c19d86b90fa20c3c3d081fd0ff6095416181eb014923d60d5833900320044246899f15ea1d3c34a8a490f9a133425c88f500f629b4552805b0bb603c436388ab0f461f4c08d893f0a1624da49fc07f18f11f3603f87cd14a9240603f87cd83c605b2340c0f90ce604740d58479004200440608681133e2bd43a7874b0d2a292457487cd11eb0ce424684cd097229b4552805b0bb603c436388d19a420462340c0f90ce604740d584790e7e1d0c39b8ae5148a008400886810f9b038c0f187cb85ee0f22340c99b01820ce400c8011091a133425c807b14d22a8402d85db01e231f408c87cb0fa61e9c3d1885511561b1c340869708de2b2c1f085e315b506ae47e873712010476339847901f2234408e89010e7e23d403e8e1e823b11e446881eb19ee03e419c88d108f20084008848d0f9a047428681ab018203840718119067612e41e3839b1c2106ae23c88d1091a03e419c87cd023a320c0d5811900fe01f400c801118ee155c03d819f098238420d5c47911a2123407c83390f9a047428681ab190a24261cd83c683570ce424681ab1212031c28489188357030c4a080ef0356046a08ec1a903c6075c08e811b018203bc6418903018625023e6c0f9067223443398479091a1f343e9879f0f46213c455893f0d321b1c4c9844d0042004428680e3190629d44b049938e7e175c4cf49618d3212344c989e911b6031c260845308822a6249fc8d10ce603e449f8961151a1cfc540807d191d320e19d8a5c92c3142423c493f91a2241e0f5847891e729b439f8a6091b7175c2ed8a6091a311e42b2867308f203e403f807d004200442ab850d0a12067c07188cb0e86240449b8a8d11a225aa465c0210022038c03f807d033e244451488db119a2522339c47901f200840088c830dda19cc2b285570a1a142470d8df101c6232c47989111452236c466c1ab119923ce010801101c61d6447a892b150223460d888cd818a33d2465c9490eb2258a339c5650ce61a4c34b86990d361bb401080110aae1434284872f01c629e44eb8317043e0c3a339ce251c361bb403f8021002212342ab850d0a121cbc39580e307020e8c1d38649119a241c46d88cb11a2235c46388f3058a050c0d685c51a6a19cc69d4907920e252449f896112a2240c16285c5036e031468b86731a35241e48381b103562442483c0ef19ea34646878907018a28a268cc90d018a2802687c0ef06da241e19b8907124e08a42e2881c99eb01fc03e8cf51a3205f468748cd80420044071807f119a25dc4b9893b120a25fc0d88143018a343a712c6ed0aae37c240ec3150d8e2074702c8b91141320e23c8c830aca01f47024cf780fa33da641c0f9190637fe6ff874f0e9628f26ffcae50eb229123e7c7cf022d333619b8ccc913322643fd4c8388f203e403e80190022123417780a5014606a40f080591bfe01ec33f84cd0c921934641899b11fa38344e28adb148a0b1411485c51c65320e3a78c831221387e0f58c8e9c3b2a243a58a809c3701fc03e8531033d37f62988dfc86d3020403f86f506d1384e19d83c49c2303c4077895494eb0204011801105da29d2706c0f101de2a844d78966914b229c4524ab79c1a2aec39b8ab69c1b1d343a08af49c07380c557874d15c9380e3a58757156d34e6557873f157511e607c842d08f2144c69c816b085a14446988d6785d60f226a4c7570e820bb45744d3981f211e421685110a2601fc0b681df1a63068c68e4d238236348671188aa88f303e422e845b08f132a632682bc936b020403f89b488f311e465481af1a3b28c43ac8d138c6a2aba654c0810046004423682eb051608946548633156e1d2c5574ccd84a61b1c659c7fb113222a223cc42d0eae1d340d1846d08f2056c28a82eb1953020401180110516328631b8224993318d4574447988f23262236c33b0619068e23681a299333264287863512553266040802300222b9453ac28b0c66089223cc4790a1e0bb4572447985da24aa236c7570eb6090e31a8a3c835f068c55b874f1461068e3a6875b148903e603f846d048611e44f680f9034606bc53a845d02d929d603f80210022039c0b641af88da090c23c89ed01f2068c03f807d02da04b405041a383b2159455988f90346031c542850f035d068e2b28ab3034606be576875503be29020d1c8f90aca06a4194848d0a1e2a1427186a514ea259407781170f9a1e7c40b830103fe18dc56340f9848611e4216892f034603e42b2851513da020403f8bc106e228620d1c0210022117407440f9848624bc23c89ed08da03e403f807d1932068c6508ab3037206bc0dd88f912ca290407d839b0339328621280250032004426884cd097223e403d8a6507e2030c6dd41a3925e10b403f807d0a26155c0cf8965035a) (q (ReplayFast.packedGroup 6 0x19cc4b5424380fe01f40cf8a8513da2594064867283af03e40a1850d013e008400881d70bfe0b64074863f11d61cfc12147cd8aca0b941e44693925e1cfc49b463f813e050c07c82f103d20d0c1e5831f0ff5182e18f813685b31abc1a1821b0615075e04f814301f214340eb873f151a2b3c12184db07b223ca121c937010201fc010801101c6320c4fa8371178228820ebc50d085e10b4212808100fa008400881d702de182c32887cd0486038c641863f0c12130c2a188510d2629e45468a4d05b229c2428c425085e19442868923122a24dc16c891c8d2701fc4288d2d1a2205f43494851818a0324469469380fa32aa31fc0210022038c03f807d15e22a1449788f90aae21440628d1519f205f4699460b8be617d45428ac707b229920ebc07f00fa182c2f981d68c1710bc212808100fa194412187cd0c1627245468acf15be18fc1ec86928c17143401080110f9a038c64184250032214434983f907e6182c2618e0f05b2278455f8a7911de031c69548518c8218f44de47cd89ba136c30546938a1a01fc03e80210022038c641869309b2075e4b2855703ae067a349c0210022038c4e98a4d11be031c65c42d9884a009400c846507ee0b641f0863d19c50b661ec8a7c84870b6415e41438486050c07c809f0d26290430484cf0bfe38ba349c243028603e404f873f149214242ab86928f4f160c348469394521f342f485f51c59090e0a180f9013e123446d8a410e7e29243768da71292090c34386930d621acc3578a29139e28d419685c90d8e22843d3885510a21cbc3e6831d0b5a0f7c42b8a2d098238aa42bc0f7088211ba428c51b0a5a11ac51642438dda090c51285570e5e1f3418e88f5146a14241ec8a288487155c26684db0aca1434465414381f2027c3ac88510dda090c46d8143099a136c2ab872f0752259446d88f9150a008400885650a1a24bc07188cc8287090c46d8857046215940a148f5884a009400c856f19261a4423a83f08287215c53281dd14321bb42128025004200640088e1b12ca050c44383f10f4212e426284750b4a2a1447c869103621acc4f680e7018e33d20a1c07f19262b1c2e5850d125e06b40a18d3a90af1f342af852d0a62215a46dc34b03a1215e00c842507e601fc03e8a6515ae2a744b285bf07c235346a081711a0d090e12185e910ad090e12185f510af155c3e6c6ed085e10943e64243885e10b401280230042090c2f98a650a122b1c1ec8a8484871bb430586a7099e130c225824290a31d1c3ac80f9013e2bc41a586a70dba1824267881b14da2a341ec8ace909f08bc16c82b8903717fc36e481795c22bc43a28ab28ff701cc09b47d186961a9c30286dc8357181447140f9813e03e40d1c33d023b1acc10a830a81f3027c217842d084a00940118021023a03e41a586a70dba18143e887fb155e068c0d547fb834606ac518874715751f461a586a70dba17cc30286ed0486112c23987cd8e5e1e843cfc3a70ca9068e04082e503460a2a07cc09f0c6a09cc1a187cd0f3e2acc3a280f915e11e7e04f863504e60d0c3cf47cd813e18d4139834315c21e7e07c825e84e709cc5578ae10eb628f2139ce2104e61d5c51842738eb21d6c557411d8a1e047212fcd390eae1d0457441ab9c3237ec57441a380fa099412f80a2823b1ac403f80811782027c21780250046068c0d586ed08aa090c31a8ae1023a3882121c34b0dba17cc2ff85770d2106ae04f81ab04e60d2c36e86050f3e090c5188747155d06ae04f834303561b74302879f048628244ee837112411e7e51089f506e224da121c74513d224ac1b88a14835728644f68371125d068e69881a303561d5c3a08c9883572aec39f8d128347027c08ec34301f30e7417883c4813f03e404f81a301f2027c12181ab023911e634c8da90d8e381442a41ab868a0f241e3839d1a91027e121809f023a03e423c879f15761cfc5578a75013e04740d58479085a320c4b680d90a251e7e1a2839d078d11e607c809f1a3a06aa121c1ab013e047448382431462020403f81d912420db45e08a08848703e43ad890703561d5c121446b81ee36a212ac9f501922a320d5c09f023a03e40d781e5023a03e404f81af1c0606ac55b409f823a03e424684d109b6095404f850d120237fc23584790bb628e402c8e0105c60b0c3cf8ccd045226a43d1c74f13891e7e34a8699151111e6534874f144911ae4cd874f12ed0da61148ccc83bb0e8c1b4409f80fe077403e8557033e131426d84d1091a030406c812d013e1a6434d89d6813f11ac04f897f12f6260c49d844101ee28443cf8857114611bc1fe86c6813f11ac2128019004a0fc403e84791282275c4e989db01ee176c22086c711421e9c42a8da908de148c1ff83e107b227d44f289e10ade36744d18229199a0b0c04f447988f214343e68301102e206c3cf87a31146214436384530bb6110452847cd83fe1f342208453109e1e7c45186c70bb6236c3198a588f9b2a84549874b0c662a6223cca4d0bb61b1c451879f102e0c040ff8a790a1a18cc70e446b866e0cb44b74255823a079c12a811d098a136c26880f908f211aa3d0c6ed0e5511ae03f807d091a155c0cf8673127625444a68955066e1a64235467399ea32dc03f807d02f205d46794479825a385a235c5db08821b1c22988a3116a213a12ac11d04aa) (ReplayFast.packedGroup 6 0x1a42642c87f10da160263fc63914131c343828a2914121a4263ec5890b0628a428a85130e0a38d263cc17d010d31de40387c697bf00241f34bdd8e0e1a425e6c70b0c712f0e36a85690f252c5e27185f109c12c16376873295eb072c04a4af187461bd439947a78b121e9a576c56f0b552ba61478db28263220440f412182620482572c48102112b7e421883695b711ec0844ad78a4e21ac424484190861ea23cec79d10812aee3908538956f1be44f84ab381fe040c0164aaf9b62021a552c7dd0f72021a550c0af028d06160c2815706c625ec34686850a2a145c2b28462953b37440464a9983e209da546c5a107dd2a2621c8dc6950b0d944c94a818f52210c1f2458583ee161253ec29904ed29d60f9802c829702bc0a54a718b260f9a536c3e70c8a260e449884a92c302dc0a949418b421952462c045010d22e621a83f08b0b16142ce8576916b10dc02980949167099403d48b18b420fca457c43d0f8111e624984788e4710f439147c181021f0244fc0811281227621c8982910f10cc44348778d7237a241ac4b1162d20b60b289608c4310f431047fd906a1ff23eac8350fa91e76416879c901320b440447f5905a1fd23e4c82d0f911ef641687bc8f2b22c43ca47ed91621fb242ec87710b9222e45a889c90f722d4459486d916a21ea405c8b910151f8645c87e090cb21b44624797913e1e5a430c89f10c1211e44f8846904722bc4454821915e219218ac8230629207e41083148f33207c18a400d8f3200323cac79500191e763ce800c8f2f1e5c0064933872624ca49dc4491275206e1a5881a91cf17944734a6980fe2f0a0aac07f02a9055e03f815682b301fc0ac43f7879e0fda1f7c3cf07dd295603e8da2812b01f404a4a51879e3642141c0810505054e03f815288970f4422543f5879e0fd21f8c3cf07e115de1e98576932702044c947d18eea1f4207cc73501f1027e39a809e912312fc582486b912221aa140c07f004e0a040ab4a4d886a10c2514c4ef1451258603e896094931084289489390da224a522c7110c8d252621d84eb0ab625224aac08112a9290621c84eb0ab614ea51cc031022601723d8c82d0f6128160238a048d070c543418db9103d28c61318322945b064c1914a2989da1a42512cda50c420d841b3861f0e4501960328cc89443201c3ef4825862a20d441247d991621f62310c2b30c41264e31189929423184c308856f0b6128261e88430940b0454201805c92a301fc4a8496183062582500c6f30e5d27d65ee8bcd0e822f7a157c2af06451c8e39182b70cad27a61cd89e9034927c61d0836493db0f0c18d81a093d30c6c1e146258c4a1a424f2c4430d21277636b832293b709346e1489d913a1a0a310c6210cad269e6a283551ac11f061598621134d01960af8cbe80c722c43e0400180ca000403149d7863e0f0a453c3a90e5d1f0e44f87c290e722944394859914e21623ebc1bf0fae22bc3f149d38ce21b543c4490589d624124e4c61f0c3a1a424dec3b30389269e141801d0129267e19d83c2933702bc065499383f60a0a4c1c7290a7d25fe390865692f71bbc1b14977886225ce1e9869092df0d141e1496d86860f123f4c8910fd11ffe3ff88af101925ae275853e92cf012c054496589d6156429f496380fe258605b8bc292ab18841414951816e13dc0a946d18da21a423eec8910fb925361de83bf0645204e43688129293063c29d49418c3610c22a0c22b042d14f62a084210a7924fe211842b0a7514ae379876f0a561caa49dc101090924de1d18c7e92671b9c39c86410e3124ae06c8927867e0c32490c07f0102241a48cce091232291439b8a4892331d0c3a78af4919737fc5208aed0ea62b823d9c7b3115e1ea20d7c8cb035e381c559491186360c5c0d349058ab614523e6c07f197a1f344828cc4920f0e841b0490582b610b428a855b11d601f40ea8cad19b605f44a4837b12cd23ae475890383d610b4480c1df0a2923f6040807d028523e626c882691eb017c3d6c89f0f5923ce15c82370ca123ae3e68cc491bf0d346df419d80fe01f41cd81050339235e302885691a701fc03e88cd86360c5c0ce48b7917222da465c1af1481215e1a586dc90ab05f40a3485183c60f22427c1df079120e64588838904f18246f547fb908e227c3db463f8c7e027c66f863f0ce61fec0ee882706de269a413c2c506de25ca3fdc99b058a2712339c08100fa32a231fc63f0c0a0d2c36e86a90d56077403e80a300ee1fec1b786728ff727f450083d9141918fe0ee863f14320dbc57647d39172209a3e6c07d0d2706a4052463f80fa18fc052467381020dac4f88215051518fe31f81a906660774246807d1c02028c02c80770ce622ac43b87d30d26235c1b788fc8d27077408d80f11c1a03bc1b78a05135e2512339c6c90d8a16cc34a867f14d219242e18ada8c7f0eb40ee874f035e28740f0836d126504761d282b881f3047407c809f00fa15940eb42f585e60b660f583c884ab17bc0d642438b86173c55f41d785ea02920d6c2310b59047608e809f01f21f3451e807f00fa15942ab850d033e24ac4b181ad1991047607c85090239050e1cc884e823b027c0a1834301f20474376839d1be2157c17883ca823b027c0a1834301f2075c46d811d0a1a1a4c03f807d0042004407485650aae067c121873f04aa)))) (q (q (ReplayFast.packedGroup 6 0x38ba74bc4eb113d394e1958e529d2b1b9c38b4e91865a1b12696c0551a593a1645686c69cc713ac219853892db0bc44b64da9808e0ffc02e4c59804e00540734c55895a173c36344538882114a526c3cf14991a0e2b686829897014c21b83f0951b10d454643c7868a0f1a620c0fd090d30fe173826a987b011c656400f801e3502305c3450c160f1a5dbc2fd048a2eda0a2c17102892f2e02080e71647009c1124b198706387a557c4ab0d321b1241ac4dd11bd1f062988e148e13123424288348a0f312c5e585bd178d0ac60228aaf00bd0ab61ff8d768247048c652402f8e1600ba091c4091b0500be017812303ca19b43c941238e1200bc1a684f1085610843e0812309ae28a415689931b4a195c3ba8507005d0ab615682b106451f06384802f069a1b84746842b145216746874709805e1c24355850783b21462017c7c1005e141c3368e850d52077c3c94a25848e0bf410447c1884213c401787c1144a2c8c58c4b258fde1f6a591c16b02b60a3465784eb09e2339c65f8c5519692c56080802c962307ec5144a2589e213bc01785071b4a398c336878e8f830acc57a801d12aa19b4512402f89de13c4210802f05661f043858e85156e2c4c58c402f96222c4c5148583005e33a2589c7090d6a1462588c66d1c6112be2578b1116462c4c24c8b149647128424d8c40962312bc61e8b11096230fa257cb25095e2c842568b22895f12cc2578c58964b125c24e849f164900be0178a518e161462438c51d1b5101be45b8870805f01bc27884eb1d2200bc0d383a507422c62017c06f1d22140c22684f1084e10b42108105020603fc51481fb14a200b4336802f02de10ac55b89550c720a342bc8e8b19c23a5441b83dc9d2b36c46578e9380920232528c5a514a130461be837118213a462818e9080df1c2c28c806f1d231ad4742c42b0cda18e2037c70b03da13c42778e6307820ef41df828716320ab4146806e9c1f1a6c7074c4b8bae1704625406f814619b4185842b0c7214641d684211d1a01bc7428ce89d1f16fc2ea85d917b13a166708cd719a2091c7424e8d8b0628a2037c04d0b1e15bc19183f307ee01bc208810101c237d2745c3fd19c13a26022805e9d0f01040704dad8be2134c3704c55815e314e6668c519b5a215258cc993145120d658c883518a2126c24a8c5498a3314c2528c58906b12ac41a84a118a13a16166880d1b6236cc65747c183da398c3e04e8380920f9a740c6ef13e139fe0ab8e4502a539f6388852894d3059c5344e7b88ce39e602483e4830b06140a94b1d808e0f92265c41100f6132c1f846098c12134c58e4e778d2e1b0273ac3ff194537c62968df09ce713dc0aa4e71888612fc2434e6f81de06cc08d4e6d87261c62735c5b7042d39a614882789ccf104c02688b09ccb1a6c3634e63872e0d920f1c1e3078d398637387189cbf1d8c1d3864d057d397634c84ab022e34843624e5b8d0a1a242968485063e1cba72cc4931b51395e25186c49cab1acc4954e53818e045a4f8c14f13e1311e6238bcb178e16dc5e24c47988e17442e28c44988f312c2dd8c469ca31bb43974e4f89d610e42184aa580922a92726c66f087a1952725c5930bba1e6c4254e498ac638ba723c4231c0f24fc29c83a90e59206644c881892c3381c4b047f9849e1fe42c04e45874225ea715c4eb1c55390e0b38e4189e2144a436c70b0f251fe643687f89c7f10ac2894abb8ab22aea71ec4551c77116c65e4abb88722aea557caaf0f5138e60b2818712c138c638585670a2a10ac31c4e2f8e161442716c1f1040938ae21d853a9c530b440458e279b622032712c5590a29006e00d807a9b47368c2184e218c2a195a4a8c19712a1386635b8e18940b100c5024e1f904a22b270ec47b07e1386e3de80869c33087c1854e17852a022a443c04d079e10444434e11801609da6e8c1f1051e37445744e0f865a1b0a706c0cd000e0172705c0af1a99382637a83a30e59381e1d081569c0b0a646e4cdc914f9380e1af86fa9bff174425b43ef80ae16ac1f748c582e223126fdc5570a2137a617c8200826b04142444125826a049419149778e0a32f44bb4dd387b228da15ac2b5056e0c8a6e3c45919790abe27585570a250aae15582ae9b7312540e041998332066c1914dab8892121a540c169016e055a502ca05008e119c5404da382ae1bdc1b14d9188fa112a36cc3230db2184a6b0c2890151084e109802c9a9b05d40a34d498ac61442028c04f00a20c8a516c195145935161d186f506c52a9655281469a8300741124d3b931e1fdc1294d39853234ce53e8dab011533d61e78cf49a37113c68d4d31807a382a696c0570645347605780cc810f05e40434d1b8222033268cc0b7007a345e22e812d01c53456239844a9a271c3423085169a231854544c07f1511343e0fd85769a0f092c6e14cf9845e0aea458c435116133de147808899eb18545264cf38e1a118a671c6ad06821b7a66dc46707c533360be808a998b159c28a43e38b260f8a65ec6190c2e1a4265cc6b7062132de1f3828d0b221952656c46707c929f60f88a7c81d703ac1004cab8862145430c8dd2995328a434886190861323e03e843d0cd618542c58c8e9683173c5a04c9988ea112a4a0c615086a19ac4a040eb85f20396075801301c9323e2c28c7e8c5718ac2184c8d89f2) (q (ReplayFast.packedGroup 6 0x2f04506836b13c20db44918e5511de0a4c55381bd06623b144c58243159e0e3c008873515860b2c1dd8ed9105d0a4e03f808102862b2c5e08a0d06da1434491424380fe02040a18acb1782283400887350ece1d943b08763146a2a9c5638ac306da0e0c1b582430666248c4f088ad1caa3b143d288ef131606f416583ba8487050c56580110e6a3b8c24687610ec62b1c56183330d8a1b2434d8ef0834f00440a18acb0ece2b3c3be8ac30e6a067c1c786eb077a1c640d386411371067e0a18acb00221cd43bf8767033e2a9c567895d071e3b320a1c42f0dfa050c0088243146a1dc431c4243828607747774143828628d412189b906de2482121c143146a090c1bc8ec513c1090e0a18a3513160cbc1628acf0712004439a8ee30526248c12181a90ad20eec553882f116e3b5429081cb12b9090e14989230dfa00441218ee28527050c1bd8a34848710b403f816d0ac611742884143959e004439a8ee3091a090c4dc839302860c941a38345077e0d0c4698ac711de262c4ae86950d8a08a40778e1e84872b3c37380110e6a3b8c246807f010201f447e83991316090c3c182e1158e0af415c8695066e18ec19086c5114222dc38c8717072a146c4d4424387320b7c0d3c42f084a020403e88f30579050e56786fd085e18e41c986e70dfa004439a8ee3091a01fc03e87870f062a9c56386950286262c19b86c5114222dc38d851b0a4214744ae8a93073604140d3414380221e0c5638787154e1cd4771848d05e623ac0a189e1052639b445e88a510b21b143608313067216cc47782e90462090c52c84d5099229e44388a9285d301cc13842938c862afc2f78231042a09b20a1c39300221cd4771848d00fe01f41968e91114222dc38c871b0526146c290898f12ba03b41cd81a680233b8c217801100321094040802100fa199c04f80f915960ba456787390e7a1cdc39d8ac3146a2b1c5538143068606ac30284dd09b2133c26189b913c21b744778a5914f2039c54983f10d0e031c12a8abf0cb6190c69542e99dc6199c07c809f05d20d0c1ce863f12060f2a4dac1df0f9f07ac28a463f9dc6199c04f82f105d33b8c33380f91596027c51a875315860ba431f46679df2199c66f89b513720a3c3e749b58102199c1458cdf0046004403e8ec1141a26d451a81430732384c11249b59dc20dbc4f08acb1d8a18d44c582cb158524867608a0c8f9f01f465846678cce0b0c771848d00fe02047768215131633f450689c5136a0d841b38921159628d418b83810d0a25741bd832f061a248c06080d911de03bc0d887ce99fb3be403f83551985199e16182eb146a3b844f08ec7158e33f4506836f159618d433382d7137133f603f80811d85199e762898b066e3be4771848d085e01fc03e8ac30c723bd44e286c9141a22a41aa88970cce33f277cc08119a93bd62d985d711c62b1a776c023002227841128ee105ca28d276cc8b71db13b8e7718eed1df228d46b3884f136a07ac0f28923141a2a9c477837113c233946718ef49df33b8c7768ee113c2338c7628ac71df2262a770c36b1dc13be677c8ac30c6a2b2c1b7874f141a337c76082c513713be6165875919bd3b8e1758a351df22b2c4e28a0d05123b8a77dc05b04a53be6177842f1def1bf431c46098d56182277ac4b1158d3bce34a85d70d853bb62178eed17993b663758383010201f476c8719137218ec16b82bc9de327842eb8ec513153bb603e867b014a3bb47788a0d1de628d40ef877d12460dd45654ef386de18d45654ef180fe02040ee89b517821e3451a8acb03c20dec4914eed8cee1e0c3ba8a3515963bb4777c36f14193bb603f808106c20d9c18b86850dc13bae3028dea9dd30cec773c6b306153b963bc83471b7d3b8e1b589e10d663b1c563836b06da27844918ce50622395406f88ef095629e2770c379141a27145654edf81b205b276ec4b11db71a6c7484ed98c821d1c3758e6c9d8301fc0408ec09daf0e9c3984ed58e7a3b4e373871a9da30e7c32b4a1d804600446718deb0449271603f8081178126a60d3895c934701fc04089cb06c20e7c4d489a306f227124e5c9f913960de450e49c18b1618e240bcde104f11e8e2ad81ec8ce7232c48c867313521e8c4e0419f80fe01f40cf842d084a06743bf87670a71097e12f88169d9f1ae46fa430f867a1adc10d830e9d9b1bac290871a9d931ab476447cf8f9e0eea765c34106193b261a086e08ccf0a643334ec786821ab418546818d0224ba762c42f01020cf410a828b06160ba435b86b30c713b0e1b08367062e1a14185446d8d72037c2364ec1873e0d8275fc3cf07a2310275ec725032214fa3fdcdcd00921fec538486f8f7a21ba68bc03d0036345a75dc08b1c4e0b4a75cc1f11b813ade25e8df49d6b07c413d4eb39c4e0b42758c4290cb5368e0ca80b71b452a860ae8aa09cc711dc7314eaf86aa09ea756c04914e13aae356892a9d5313746f3401d803a04fc1f94d078066341a44ac6451013202444a4ea7809a0fca030c84100c1370e02384051b8621045384ea5867a0c22751c58d0b0e1a42750c1d501290e361c688249d3f08ac2ccc56d0b31386e30a8e4f140210c265bc0491b62210c65b808895af39ec0248e1b10990f96201804708ce2b5c1f24e9d8856189c28b43e7808e0f9a74dc3b90a9a072274cc4eb0ab2) (ReplayFast.packedGroup 6 0x150c20c8ced1a8a183c1db82e5180d00365388cc9008e0ffc01d8bdf03e232d4087816305fa0184674800d015e32fc27880b1040e1fac3f88de110861f1475a8a9907ce034c1a8835306ae0a5c2ca8451015902c617e803b0afe15ec1ed80b118ee034a058c2fd1d6a2a641a8835306ae0a5c056400d801a032a056c099015602c405681591116064c0ca879904ba0c941248309026e2c025efc28519a529c604c8c7a93271bf44c9427d801609f2030c405008e092c0308a70911f0cdc12748898d660c4213bc645111a223c400884717be09da3fac5dd0fea2222797ca210295336e2008cda912b225454c40cb806e058c17e80ca9e3b03f4244486985fa081a0afc54908ce05d4699815f10ce21a43ec88471e3a051a600c2fd18013cb601d8cd090c733943e4c3fb19c112d625a87c910c53cae27184ed09153ca622e8e489e4f0d1409d40b988b202e40714f258a0e313462485c517913c8e2da8e82924701344914f2188aa112a782c4eb1e09208e4118a449e3f0c8418c813a99e702f46794f1d800e32b2757c04d082201ec42b84e892f707c4757492789d605ac49343a1950224841d0828506c625ec30c86389e3710ac28b4f1988260fc247ec41511f939f60be8e7c9e2f338c36f86a904493c561ce865685470a8c15383229e2702f434846d984ba1b62722c921150239144c948a7916e1c6a33ec67d114d3c463bb8ce29b0335e41fd8d809e1f0c742d84c97992e0fec64a43f5809a0fd2786c59f0c453c2e696848107ed3b8625586c6802b009c00a80e89b0704a40b5845d1dc23bfa6bbcd83080e0ff46bb4d839b060fec6bd4de58d56135c6f24ae595ca0562682cd0907f63412784c7b7108e39ea783c97b1a8a1e3a782c477086614ea453c6d50c2512de35e84b688bf0f3c52686571c9e13bc453412f825e117c2744e5d8a2238d622d8e349b5b014c1f8499382d236b2312c28313261892075c00901d536e62a48e5c891f123c6dc481786aa205a4a8c16912a13c0e09688b29d3f059c0aa40b5816a3a7a780c56309d13bfe2b2845d0a3107b6094856502d614640f68ee901c933f60b384f119f93bb6094845d1dd9370e1268dc2945b28b445a4efd87a607dc0164ef98566295277ac16d0a313bce27881589ccb08f4732406f8e3601bc2a84ef1825a11742744eef82d60392651c33b0645048e09184070816328a44ec55b09d62272734c3551cd1193e326864f0c193bb60b580e29d1f10dc7474ee387320f12770cee701c9266e0af810f05fa266a6a9c3b51aa51f5e0ba87d70ca53b6622184868c7f113c31f4ed58f0e0f220e4c11103913b362b1851493730e74398445788ae26e2762c6f706cd14a60ba85289d87144425e87889d83169c1fb4ebd82be0d546464e9f816e06824dcc0b9137138960fb85769a570a44695475f89d638921dcc3b90e221d7a748c7270df5321614882d28b2f15b464285969d1f103c1f94e4d911621fc2a0412b82563932459c03f082a22ca745c31f06420aea73ac2151d49346e2c98d1a9ce300f408f80b501c5095e13082570645399620a8d309cbb119c6994e5781f60c8a726c3031d0d26f60ba89bc9c7314dc3c649bd82be26f270fc3a707321e32705c93b005932761568a791939191e14886469463002c06841f383e628b20e2c3b90a96071212cc259146137ee05d81589b5b13c428b41c982c607226d1c15f06aa39a45108c8c9a6705d42934d2b87660d5416988171019055627881549a3b158c6874d1b85221912652cca507fa102c64e4ca59af60ffc6524d199d1633a268bc3b905a93456411880c9a1f145428c845b145129d630a8a74959f13c45674a8189e22a02111c3b70389084e111821299fb060c0aa4cdf8c7210ac28849a9808e26a2646c1750291315607f80fb1d0d314e21d819705ae0252572c4fb19192b3e03e892102d2368a565c43b01292b1e35b830a95871a14345858e957f04141914a758b4229d2512c0371449132e02684ca956f0ce472e4aaf8072346a50ecde314392a9e2b08ebc95271d2c7794a8d8d2e3152156c409055929e61fd8e7490e3123c43845079d1e141a017c567005d078e19d81e294eb0aa47264a598d32395a02ac05515c90ba624782e8946b0e2476a4a0d8b763a7a4f0c6ab1b5927161968e64937313cc68a45418b7615020cdc43b03360e9c04a48358eee20d2311c6231a1d187607e8e708b0b18742c2481b8d52206a4d4c3fd14e1262e14c81791a6525ce0b48d1892c71c2c28a495d89e2059c28a479f8f3e1942493c55b0a25248e2088d30801b1f14006492182d2258a13dc7eb1bc209ea481c4eb1bf523f60968d1691e702bc477c29518a523ae2198430905f1fbc401471789fe10c2333c477081e2a3232cc3d112e5194e0ae8e0a8c7f057468e461f8d561b6a2f7c655077a0ea430f84c98a621cba217c4f71c7105460a88ab6884b0914022803300be1ea46d88cf68783110c24143bf898a099a1cfc39f12f50ef632c84230ca50e3e1e7805714e90ba628f846a85271ae406e892684871a5c2e8819f866e1b0a0a1c339155d00460a18acb00221cd4771848d048628d43be877915862b1c0cf88bd114a069c4c58ec51db627820d3c3370bae1b220cfc07f0102050c5658bc1141a00440cf83c1034d090e0a18acb0c6a050c565807f0102))) (q (ReplayFast.packedGroup 6 0x228445b8ed31cc2146c291863b0c7a2d245a684c5077e3c7434783ed0c2616aa09ec33f05260e0470c86eb027a2d945998b9116fa2e2c5c689331a2a22f40bb88a5167a1b0410a8c2704d601e45bb413d867e0a4c1c08e190dd61a7409e8b9316ce2cd45cb817716fe2cfa0bbc6e904520cdc0cf88a10fa622dc4c78ed31cc205dc0bd8d3505220d6209ec33f05260e0470c86eb027a2dac3738b52827b1a741c0833f0dd22d4c5cd8b3716fe2d141148337033e0b1c45088a9131e226407b825317060164262813c96ff0854039826a96a71a7449988bb91762d0e43d86fe8dd72da45ce8b5316fe2e3c5ca8b990dd61a8c3208719117a229473b819f091a129c5a1813d00f22dea76ac3c902521b7a68ac6990d3e2e620edc1db1dbd2d063a6873b1735176659e8b770bb22e2a2e9cd150ba62d0268acb8d0bb62cf206cc2931a2a395463482eb1a2a0cfc06c81db0276158c1e44bd18b6616b45e84ec183d23b526cbc1e507912cee59d8b769a2b3c84705839b02a9331e1498cc705d607a41e4877f02b63c6c19f82eb198e07a41e487870efe333e70c8638998f056c175829303ca29441e44ca39a2a32125eac2eb067e0e646224b898736068206ac33f01aa2f525c3c74117392e165c28b870e6e2e2264cc057086a3b02636c33f1c3131a6278851098cf109c2894c4999220d5464d4c478f06238a5edcccf001a331a5ebc52308d50fd61fa83f1086a04fa5e9c58b0c25141e5e98f250a0e170c2ed8bd697b30e746514bd39e4a141c63685c717b5272621a8657085632644e445cd8af22f4c2e64b799de605b259dcb3b0ba22de25e8cbd1188d2f561868689017d2f465e885b90ba6173c5ec4bd197a2170c2e38bd497a32f442ed8c6697a717442e489948b9b266457185cd159122fe45f8d9718d22f4c6334c4583ca0f0a5e3c5bb0ba631222dfcbc70b7e17042ec8c448b7f2f1c5e285bf17a12f1e2da85cd0b962f1a790c3971c17079419f8b8185d60f0a597cb2f1c162e042918b889c17148428f8b82965f2cc4597851d166d084e1098ac6845f08bc0478e0a95cb009c5724dd78c9622d256bc3fb15ad319622e89268ae315c40164c2796fa129c5c64bff8de21caa4bdc07d087a375a392c56714a1082639283a50a7d080e104800504051f7e75e87df100e25ea297cbff06d6309a09ac52f02692f4e2e08bd4917f22fc6328bd30b6e2f5a632c5d10b8a319245fc5d70b7a17245e848978be606b2334c63d0e3219a444b88be9e0f174c780c1ff1ab109ae18e831704d50ac60be82b09dff238c2744adf95be0f72766c48b09cd39ee1fd8e7a9d6b116c4814a55804e056215bc2b714a935061178d40960b0e9c5824eb3842a3b1a6d6c7691c7931ce0f583c28c4b0d7c3124c6f9a2e31bc6398c329a2f1c3c6d64cc58e8633124b0c1a9001904be369812e83db11740f6489d8b0e345a27cc0b712c10c063528300840b13e4102419183222272747c16b1dfd36ae0298e8e95270cdc5494101820236aa706c0311c193a363788430987b100c61e4e8582de29a2726c033048a017a1f2c58307c9345e0fb85a512a11656330859498af108c31c4c3b8cca345a58dcc3b163612cc62b4e3d8c9a0e9c3964e2798e631bc703cc731c0d36b67138c6f18e636b2713c73f0e8e1ce461a4e0b874a0b02703c75318e931ce3ac874318e536b639f8737186131ce3a78c729a830e9455f4cc58e6e1d046134c8d9d660222166c28f059a33da51cc403008e30f44208a3898ef13c40b48512980f1c2c6624bf18e163b32475c09b001913de27b807f079e23aa5b9cac30c712d8640982d29603061c5344acb80962b2a2bac2350aea16b2538c0ef09660e3474249a989ba338a4bfc3470d521e1436f43018656031c18049778ada39324b3c96712ee30943a38c6092ef1d143ae8c3692cf1d643ab873f1851254630b857690d700fc6a0807a90d3112408080be90931aac36f47ff80a610dc1f9479b82d604a43ccc45d01c9177e21c897e8bbb185472745959b820a443ff82d08aff1ccc3c4457b92ce2952166ce27059915661bc836f17e114960f88475806e21a2239c2a9087a1854337865488af2dcc1b98b6088a3038c19f80e887cb162465443db80a610dc1e7807d1b5a0074705435785ae22d2171c2e311690d4e0828484864b384406642ff8ae616aa17dc6b70d210a5e16f8f06840b11d410242498b123a32103c07d0876081a11fc4210a2d081e275845d08ae240c386897680c307c4030400d85120032102c0bd1e4106560cb809482e7108c2ab84731c0d04de23284e681e719ec059400d801a3342059c5630e16337c71e8638816310ec74b40ad88ce30f4388884910d61492030c0af06aa1e5c4018eb4801b00345388cc907fe00ec1ef8099015a106c674857d0b26092c4d480611096042c08a879b19ca17742ef845d0cbe1af47808cec815b0a1466981f1008e0ffc01d80ad0af2160c31b8589145202c465f806506aa3ad440188050fde20ec42387970fba081c10283dd07ce2c7405580f30166052417f82fb047e11342ca846502e61e64225888b0dca1a42058c92102d22544722816f0a2a339c22e854507ca3392056ccd30cf20f7c04c83a1197e01941aa8eb51006201442387dd07ce2c740a48c8d0b2211940b78ce71c5610ec27585570ab2) (q (ReplayFast.packedGroup 6 0x3d863e78abc9ebf14c449b4f4587a60f3c7a24dcb933a29ac5668f0713e517362e68dca9ebb01ec0544abd9eba3d7c55e873715713d7e3a0874d15ed3d765778af30e762ad27adc429084e0f441ce83971eb31bec3d34f5787320aea6cdc3d3079e192c6cd4f55948e33b41e883cf1dbe28fc47387510e7228ec5198a4b07c23cfc5174f53944e3d4c2fe8ede9ea717e42fb8f109dc33b845354f519ea22bdc3a48ab89ea31d5439e8abc9e8f3d1c577875b15713d3e2498a909e9b2bcc39e8aee857f0ea415f4f4b99da291c52187370e9a292c3e08a329e9310a430285ff0c713d1e3a7875515693d1632485a89bdf0c646f74f4387a60f3c51d81ad12f13d061e983cf158206b44c64f3f898614b42414f3d95b217245604f2583d63bca744ce891e4a2b8a79dc6ed0cb13cc652185b7146d16ae79885ab14b53cc62dc8f309e73293c2dc8a7a9e6f17142e38a669e6b0f3c03b841a988f311c4d54f219e422672799c6a90b1d3cc62db8a669e4b17144ca4f199e322b72790c9790e9e266278ccad90e9e28ea788ca2714ce1d3c5354edf9dbe2b9c571874f147d3bce7798ab515721d2c5584ef39de62b9c3ab8aee9de71d443a68ae29dc73b8c3a3875315ed3b8e575873d15cd3b8602d88fe9dbf3b7c523874b14853b7e3ac875315dd3b563ac8ab49d970d0c13544979d9612b424b8a9e9d97299c24c8a528bd317a42f986ba9d6f109c20f853f0a863ac62628ebe9d1316f42e089989c671ae41884e2793a2382e1b989fa9ba7374c5154dcb958a26342eb8ac89b2f233c0de89889a77291c4f9836b143d34d65298ebf11c1348e53b8a8718830f441e784b1093223946208a729a43244c4fd8375148d0876107821d005923460788339094223443624d15809a3c6222bc45716d30dac1bc8b68998f01fc2788cf495db162c6744ae18a22037c28a4a65827e2bb4112457187a615c2530c01114c2172c2e48a6494c329842e78ae098db0a2c484c61b0c712336466890885830c5c18c808f169a0b0428d863b1d2907361cd81cd07850b861708ee298c70e6416f8c6183ca25ba623c9c70e9e270a622c33911a2309e34c8ee097b303c42508e3290330cd4128881906012f5634a874d0d892f1e3c188d6977b12540788e5285cb0d0c17283c2973b09fc4fa4b9b89d614525cac1eb0f0e359a5c7cd2d07ed2e362468ded095d05fe18a885d08e103d62588d23171901460288094810b021407a817e8193032406288d48aa308b42a847cf85ee1dc45c786f30dda213c3e78d66972303bc1c64b8f85ee0e743b8884f1ace1cbc31a8904971b12c436342378ca208dc32b4b8b8aea16b41e9802c97070e14114832f1a752dfe30a866b0ca11c0633b87010c712df601d8e2c96ef00ec2994131865604c25b5c659145225ea5b3cb4b12f52d9620885a51d4d2d46603867716a12d56399878c96a719243c64b51849238c25a7cc6118c61d3c6144b4d86360c5c0d24b4b89da10b421083e48e0f1c0438386588a6715f471643538a660d4a447c229058e223a5a4c22d0c86085a037c4a500dd2d1e11482c5049d2d162678f1096870134209807a967f11f41fb4b3d8f6a169e3ec814880af015c2d383f2912b0a4444a4277852209da59dc0451d121ece3d98dca80df06cc39d806e822f12c406181171a423b6a59cc3a71ca2177415f4b378ec2394236ec3470db92cd61a38785132d2cce1ce8a0080cf019c054488b8d32110444544d789a6187a1a6c6ab069a135c36f4b2f8d5612f436f4ad386022b4c7294b2b893e046e078811a9183148c1ca8bd71da6217446046e9869a1ba258ac6ad1d9527d60a7890689671a5c25986c6820f041c58a49978d56133c36f411981e21104063846f132e04624e4c6ab1d6d02b62a380ac929b0a7c45a40ad880602b248bc4cd0f25245668b8e27187121ce21d855b031e25aa3e9c43700a6312c2f683f68ef316ec78046eb977a27d439e874f0eaa3182374c4dd0dbd17663fe88ad033d174e1da82d28b7f0a5464645ab8b862b222b9c53707520414397868d091515461c880ef131d0d2637d865884b70c7412d83ca867f0c74136426b87320b7c1e5420d87320b841e541db873a1db41e5418191461b1a0bbc04b012904f627880d989da02fa033c0a500ce0252036c33f05d601b418e8c4480df1b9c290839500dd035628d818080f314841ca8ed280e3128c36088730aa101b61758293067e2f645ea8cc701b203540ed813d0b6601b435688e31d92311c186877909be04b470c85b304e201c40bb85730c7101c62ec85bf178e2cfa036c13d01b2076c06a8cc705d609ac2d9833f04da0d24038806d00f2086c10683bf0b56173c498892f005916ae492801100590efe48a8917005909ae09e80d903b6331c1758c6d0ba62cec03a826a86b3107c758426b83ca02a20bbc5ab139216b209ec2eb067e04f43598c8302ee1de476a417785d604f41358c8301b2076c6638e0b07362f545ec8359129a1df41df80a9025a05dc45a80a4877f02a403a8073014a2b2c2bd88b5142236121acc2eb1b2d09ae0f4877f079105ee5a188a282ef146c78e8b2e827b04f406c81db0526146209ec33f1c3203640ed8cc71c160e6c1c08bd517b20bac790829303d23b041e487350f0a1bac09e8b4716562d545a88b4b169e1a8c5bf8b39033e) (ReplayFast.packedGroup 6 0x3afc78b85eb06b226c44c08a7314fe190c0ff83e11aad032625e89d9068e03240fe81ff13020bb4302826d04de07ac12d40c9897a0d1c4ec82e1098629cc00b802901ce18cc1e983cf071a2604179860504aa29fc2dc83e11a520324428891a871b23944ec802b002e007c1e7823d00b6089403d8c951e0e0f842f58a7e85c323940158017003e0f3c7758f17130201ec0ff805b192d093e52b84bd149d04d6676873b07060d1c38783d1079e11341ec8a57074e16cc2f5860514be25f411581e313aa0ca40ff824f14a6130c2438ebf026a03b4470894f06020e546db424f83fe0ca41158ced0e760f6452b82e10ffa0e3412788e105863b020f1c429084e005c01489a90d5a196437d839703c6114e0718b1485c3220c5a482e113590e9e1ec869d1bda3aa4471848d098623844ea8a53018e0e344298452871b1f545de81a90f950e0e387817f19da291c7b78739097a28fc16eca2b0c663da451b822787b2289a0bfcced075a05fc387873d1ede3d347718f69097a18cc5358a8b07b22b320bfc3ad19da05fc57b83831dbe2bbc1d38acd044e16cc2db8f451e31089e0bf8af719da0e0c7a383ad15de0ccc1d38acd071a3c442388aa31dbe1a5c1e883cf044e193426b8c47110621f43fe88a10d8e12342508493082e23fc545860710ee3c844f981ff168d089e0bf8af719da0e0c7a383ad15de0ccc1d38acd071a3c442388aa30d2e0f443e08e0912d2287c1c380f7044e209445686c7091a128424988ff151621dc1b589f2844f33b476f83d3079e089c26385b11e423c64303822d0cfe0b74623447187a20f3c29684c109050e365778ced07a20f3c2e783d9151612cc45088ad10fa37e426b87c112d2382450f838d154614b425c8482871b127407b838d19da0f4c1e782270b623c6411683e1188e11c428d8ed689af3b7c31d864d0c92311c78c822d042d12ce2e78697079e12cc36388ff093a187455143a799da0eb41c183a6899f178c7a244c79dbe08ac1148f191b36311a1d3c6331dbd0e0e0bf8af719da0f4c1e883cf074e206c35488e70c6626746538add1eda2b9c19782cb0456287c2e08f3f0dd20e0c55188ff01e2263c3fb82531dc217f47b343a782fe33b456683a71eda2b9c25e8a8b0d460f645358f6711f213642d985f1133a338c56e832f059608ac4f9856d03fe1fe225ec01707a200a425e43a782fe2b3400b83d100520e9c55c8f6914d60f6454584bd869a1aac4cb84cf0a160d047b143a782fe2bdc25e8add159a0f4c1e884c70c0a180c4ce8a6b07b22a2c1a686ab11fe329c0de83a7143d131e0bf8af7097a2b7447189f3064e166453584d71516171c41388d7091a131c26f8685154623fc6d680f1037a271c7298385045a36d22e3c9f3159a00ac00b899d044a1de22ccc8e3159a00ac00b83f907b22a2c35588d7044a372a25ec5eb1e89127e30184d6874f08ac1c1834d11fe0cc402d836b13e6338c25e8aa301e236d459541ab8d560e9a0bfcced0eaa06ac0bf8f511eda38f437a836f14150e9e1a080df061905fe0d5837b0e9e3d942cc85c71ed2366c2b98f3f074e193471e87c10e621a1437286f50a361ba446b85ef12be0e1c341898114fe2394539832f045603c424f817e8d070f644c68ac111e22a54197822b01e212540bfc3e102fd17be4be8a4f14b6238452989ff14be0cbc115869f01e211041c186828b8f166467687531ee23dfa2cccced0ea60f4c1e886a90c66285c77141ab86f61d3c676875312b606ac7b285990b8e3b8c7b486330ae5171e67687530852107c1e78f3f0f82132434286e50dd217bc2e388e70c6619522f7c41f1ece3da42f885ee8b8f18ec2e38a6312fa293c52d8a530c921a7c220897714bd171e7b88649151e0f644dd898d158223c454a82c50b8e26da547c9b1130229fc4728f3914e60b144dbc05b01e22e0a2ccc81b11f215cc264868511ae215c7b98a628ae729bc56883d9151d06ae6768755079e3d447b689b70ae62a440d58ced1eda3d444c48f83065e08a416285b30bd617dc3018aad1552295c7bb83e1069a166447688830ffa3bea4adc37b0e9e33b43aa8f7d1ea23db44db895b1f0226247c28f839f0618cc5544f85858a33b47b685b30c06295c7bb834d11da03bc02d8b829f0715e44c4802b002e238c7a2822513be1de45564f8199da1d540d5c1ab06f2277a7bec37b1efa3e027b2c50b1ec93e063a78ced0ea60f4c1e8892d1dc6142c5418f81158a1aa450bcca706de285a7c0cced0ea60f647bfca6309b2338c1bc89ea9efb0dec7b2801f083e3df24afc95f07b2254a7bdc3d3079e297c12a897c8e9f33b43a783ad003e107c4988edf1e8e3d347bd836f14361bd471e8f7d812a078417780a49ef733b47a68f470e9e3d7c7bcc36f143513261d484c89eef33b47b68a770bee3dd61ec8aa89ee7206c3028f71958a0f645414f67879e3d9a064c0c913b2030c4724f6f9ea2292c523873b14652d1600b8029106a2d140714f6d9eda2b9c3ae8ab89edb1d4c3aa8ab089a3134443b4f4d9e9a1d3c3a18af69dab3db476a8ab09edb1d743ad8ae29ed72aa43ad8ac89ed30f3c3018f6789b2105a79fc3d1079e3cfa7b2cced084e005c1e880290a2a24d428b874f1262133c1a68ce30d563d8e070846295d72b8c575873715cd3c56214841f07323c52569c0ef15a5))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e4b8837912f10e461e98f328233046474485d715a905ce2768172871b10ac72341e9873a07a21c1c48d1a450d662518c4086a70ddc5b4434d806a36a21a4c6190e0102161c880848683175c4474335809a0fd2176c74705d90b7608882dc80f31cec03c432b886a2d9216dc5571e0908be16d822e8653111c1a94057886a015a086c6fd02190c5621a845e8603158c76141738d1a05ca179c31b1e150bb632e8e0685c300cc4cd42dd807218fa156c15d0fad096e1e983cf112d09461e784db00ea106208cc3d3079e16cc74485ad15b1043608c82eb023204341e441db868e0bac0ed41ab9eea29da0c0c4d310910466064817f19da0f4c1e88a4b030227440d5811914661d4451f8633146e09441ec8a2b0d56329c705425182fe06ac676811914661d4451f842704b6289a08cc1ab02fe06044e886a119da094451f8119144e3d9c47c85fd0b6617c44bc8a3714760ca40ff822b0ada1fe43318596823305fc12880c914963cfc51784bd14560f642488a3710361aa47aa89790dd20ca446e805b0231094625e82dc835705fc0648a4b030227440d589371c15089e0be8d36835705fc6768a430e9a28cc0c089d1065a0324525851b0a5a14c4517894b1c1603dc0bf8a4319da3b7c0648a4b07a60f4437a8ca71c1238f431d8649188e3c641c8822d103e0c54440885d1cd6396451b86b514550606064817f149633b41e983d10356290c34a874d146606041138ca71a41089e0bf81ab14861a54676874d1466060421386b90a2d06060bf8a4319da3b7c0648a4b079e142c51582271e2211c451781810d0a1adc2648a37129603dc1568f45082e3c6426d8f3111ba0ce41288c26855b05fc521849319da3b7c0648a4b0b66181c79083370d8e094623c88a10a3621f426b872a8303290c7888471145e124c76f86590dca09442d98f530c0e17b451b8f211e3215b419b888b0301094632c86e508e228bc76f8a43079e3d1420b841b1e32136c02c88dd0672094451b8f310ada309c44588a284a30ce456181fd04363c8426385c504a232cc613422782fe142c51583d307b2089c51b86b7130d089e0bf80c914960f4c1e883d9146e1adc65389fb044e24ac46e422799da3b7c2fd8f21098e05fc52183370b6629c44a5866b1e9506ae064817f149633b41e788e319c616cc24682ad035628fc3a88a33097a3cfc4d484d9145628bc46e8a2707b211040788a371036239c7aa8979147611bc19a822b10b6220444c859b0cc63bea0d5c8e30c66180c0d58227146d0ab60bf88e319da0b845198751147e180c1568a2685c3005c01484bd1352114a156c17f0682109c3198a3707b228ac4cb8514821b109c170851502fe0ab40868ced05c228cc3a88a3f0c6628dc17688e30356180c113c22714550bb60bf82ad13a205fc15680c91496059c6d28e0a85c3078408684bd084e145a156c10d01920ab41ce839703d2288c356837313ed0ab6175810d068e0f12086cced021a1d340d480c902fe0b8476f8a4b14660bb437a89371c123d7c71e852d0abe19244a58c47145e3c641c880f7045a0ab417981e711b90bce19c84a112b10ab61e78059055a106478842ed82fe0b84676810d0e9a28cc0f0817f1a410b8667681eb157a1f3c7794135872e384a086c0c902fe290c579839d021a384c0bf8a4319da0bdc792410d93de05fc521837d03be24c2064c17f19da1c3c0648abd021a2bac09a8737148608360f587ca83d310a421383970691078e1e884d0826b03240bf8a4719da1c3c0868aeb172a2af2086c73f0e722bba064c70f19da00ac00b8383019204d425e81e903c608344f986a505c237b44bf85b3159a0f640868a6a85c30f3c24684c309b213745518a6b11fe0f641958acd1036239c4ce82e115b9078e25e81e2841b33b439c80c9026a12f40f483cf13d6083424684c309b2137454d8a6311ee3dc4195881b11ce265456a82e180b60f8408c420d99da032409a84bd03d21a7c39c83830056005c6f6897f0b663dc4531810d91f217c4112810c83d32a2c39c8a82821b1c3c20f84290ca233b40868acd15ce27cc4ce8add065207fc31e85411ab621fc2278aaa821b1c3c20f84290ca21ce437389eb158a265456a81ff0ada08ac0868ebf1536110444d88790b0104364f58329089a005c01480e711ee031c18088191a4a347c40a8713021a263a09ac1350e721cec558413595ce1d1455c40c9884e0b843198135159a0e0c1a3870f084e005c00f841f079e29ac1ec8599151603242f58605069a2cbc55c8add133a01ec7708aa30a7214741f08c9e826b18cc1c183470e1e33b4214841f079e1cec09a8aa9097a3da40f18a7b14b60bb40f484dd1d52083475f85eb1376196c54a8ac10c8612441f08d7e85db18cc4f18f6914b612f453d8017003e00a41e788f101ce12a406382ed0bd61814560807b131a016c6458c8909860f8454a42ed897a29ec47880c70656296c25483cf1bda130c54a82ed1e820f8408c840b1a510bb600b801f079e08f403d8dba826b109c09a82e19ed2096e24f8510826b33b439d8383068e1c3c2138017003e107c1e78135049e032453b834d0d562cbc47686dd178e2a4429c85eb131201ec0788aad00b60cd41f0822b141a327c4418715104903261c183470e1e00ac00b83cf097a078c4ec80c903d21374754820d1dd6) (q (ReplayFast.packedGroup 6 0x29ac086842701f61e0c18040fb896612345358a6f0dce043439a8a5714ce1e2479b869505ee1b0445088b708be01e44d6894f1c3e03de0e982c1078501b65358a6f0dce043439a80ed14ae08f41a180f714c61e0c7bd8a670d2a03ec259848d00da228445b845f00f226b46a0894e80db3b6c24d89d511c203f403640fb94ce1a540868735092e294c28e80fb117a229442c8bd50d823b6c24d83130b5627544708871061e037452740fb8dce043439a845f05ea3a544d6894f0c7608ba07bca6b021a03b4214865d0f12129431c40ed81da298c106813114ce03dc537873f19da068c1998339065a289c47089d50efe078c0368a6b149e03f407d8a53129e124c46041a394ce298c537873f19da096c0d18a2705e207ac3bf834314d61a5436188a1116e24cc4d683990785068e5338a6314de1cfc67683ad0f16068c0158017003e00a41bb850d077d068e0d189d481ef03b4531820d0262299c12187650ee629ac513821b067a03da12dc3d3079e16cc2de81ad14bd086e0988a6701da298c10682430ee61d9410d424f994e0dbc4ff421b944e29ac214837913aa18e410d8ac6848733b43ac8a2705e207ac1a18c86826304c4537876b021a16b45354131841a096c52f834b01da298c1218a6b106a1ddc6df81d111c233b440d84c30b661d1c52d8a53144e03c417881eb1d9616641e589ad13aa0e0411681311691090e076820d04b6298c52f863d021a1ce437384a50f0a296c513869d071222ec730420d81da298c4be820d14ce090c535810d0e6a1e143b58a2714de0b2c3738389049e160452f85c10cd1093e076824314d60834533810d0f0a289c1bc89d50dae14c2121c20d14ce25f40768a630a8a10a400b841f005220d43bb88e119da12f412785ad14de1d1c51381eb068e166413589d501ce195c4d680c70c820b1c1758d26841b25f40768a630056005c35e85d7041a184c52d838714d6090c67687590e7e289c53781eb073a377c4ea82251e01090e53187350eca090c53785811142150452f438781da10a477b420d841a03b45318ced021a1cfc5358a6f05b31abc79d420d81da298c4be820d144e1dfc3b98a6b14de2a4c45088b712660b644d642f5872a148c76942d987320b7c0f58017003e31847ae420d81da08343838a6a841b0eb435e86fd0f160dbc4ff86f505f603de1bc89d481db03dc24680ed12fa0b645338337041a1cd43bd876f14d629bc34a86c5114621ec3738a670d2a1cd437f42d98f020832076c0ed14ce1e043e8810d14d503b607b80ed041b043431a8a6a81db08f47bd848d07a20f3c39a87870ef61dbc2ae8a2714d629bc19986950dce0e2436288a1116e28d438c845f0c7626b4117894f0a46294c26284b90916238452780ed03620de455b89d5018239d207bc2d912fa3dec2e38a6701ee1cd43c3877b0ede289c5358a6f0dce15b422f8469135903de16c897d0b8e299c7bd8ced021a29ac10682f514b616ac513869706661d0c5378da71cbe3cec4a789ad0d62396c1c3822d149e294c2e680f71039171e3c08eea8adb043439a8695117511a61c486e7021a1cd41e883cf146a1c6428d863b090608bc5298523129d0bd63bd82f485b3171c53385cf058618cc2348a6b0ef633b42b682d9144d15b63a182c514de397c4d644698b8e299c52d869707a20f3c08687350f0e1dbc1218a2714de228416286e710fa22dc4d68a351b36146c52f84830ada28345298469113508363bd86af19da3cec5378743041a289a2e7c5cf0bb2142453545d98056005c00f8029021a1e1c513850b06f60efa2e7c5c714ce293c2e682ef1ad1173624984ab1a69171e11e85450056005c1e88029079e1e0425e863319c6093c0868a5b13aa089453581ff106a36fc07388e10636031c2438d1f092a294a2dcca8714ce0f6456444df8b66290c7988a370ba23d0a263c5b307a60f3c35784c709bd08c61e983cf046116de35986908b6b2a1c53f85b714f5128e69f83551abd0e0e76a8a3314861d5c51f4359891a0d641c18ebf09463d3a290c521134116b63538f3a8b371ac479d45998efe320c7748b450512214226fc3d307a2137c2e685810d5e38da2c0c3d3079e08dc2d444d98dde1362290c5810a4224f22cbcac90b8a2b02129c337045617142ec82528b03146c28e849f1309157e28d85210a3a25a424f8aa28a8321f431e85408a6310a4667452d94760de44f343a7874e267226fce8913222b542eb8ad889bb132469d411982323a244c844d9872e0d8a26bcacd13c60de451b42378852005c012801f083e00a41e7823717161942263c1ad098d134613f8d4485f70f4c1e882fa89930fd471344c7898e2b542db8ac4898f3cf42da85bd159112962ff83908933126414a82911a01126668182991abd08c611885f50b5909c618d832104e10d661c183590956129455a4359891a23b41ac88fa88f3126423c8a9109622a7a24cc8ed11f6126447444b3884e0f4420f83cf0906121c082853e893f0f441e781050915126e19c86c486630ce41988a4289231a8434a89ee88f3128424d8ab488df16ac7a08a5f0b9e2b6222fc6431cd9114e0bf83d1079e0414243848b0aba38e20bfc17f021a291a064c10d01922bda1c8c219072111064a3837312850fd61bc836f13990f86197836f07c2286c1298cb315250f86115836f1425) (ReplayFast.packedGroup 6 0x16c03c808513a101e603880d513de016c03880d513d601b42ea807881ab043402d808587a60f3c17d86b70e3a087c70c858f06320cf4508407980e2016c03683d100f2132437a87a680f3043439a83330d2a1b0c1e9807912e208642c786b507aa276203cc9eb1142202c1e983cf05960dbc4e68d4509a209d44d28229070a0a6c6cc863b0b5214b2038c05b13e601bc35b83d300e2087c70c858f067a1842038c2fb02fe1c741e983cf0b620c6470c406f8676386202dc7cf00b61dbc31a817e80b703b40d1837906de016c4f780f71435016e03681a301da0de41b7837b0482016c1d983af0762050c67687630cba0f4c1e7807107ea01bc37a83a31b4a27c426888a10282250c4d2887d0fc20b1404283a704aa279c2e1822d00f2085c31984d680f318ec2df80d50e6501c634a806d028633b41e983d1079e059403c86c3114237e403886b901be0a4c3488463061a1c7c0dd416585f6087c11740718d2a01b40a183d1079e06ac03c821b0dea27c44af816507b201c4174851b1b262a520b2c6f513e23694161801f083e13444d88095058a260473a8165014909061e983d11216243c37a8ca705f61ae4106406f93be27bc199806e845f19dc561421b94060f64507420d92360f6449241a381da016c319806d028633b43b18aef15720ccc03788a107a60f441e78acd07b22a2c0d189f30d72329c3488a1f0e3e0db4149893501be0c3423181bb86363b320d1cced0ec621f419983d3003e107c1e783b306ee0dac49a8a1f0dea13444f889c712d20254162899d04aa2b7411685511cd623fc14a81d919fd03b603680ed148e166c16c8dd281db28cc0368a43095a016c37e874d0c6628dc03c83d91cee28ac45088ab115a388c07689fb09921ae4690821b1256037c0e588dd1cea252c1988e6f172209044bc40ed946e0f6451583d307a21bd465383a30d7213444d589d1065a28dc08683cf06fa0d941b18913029e252c33b82871e0e3d0c65289790aa201cc46e405b8c6606ec519806d148612b41e983d1146e01e41ec8a2b0b3605fc39a81a31cee22ac71180ed0d7208bc6538d210526072c06f8e7511ba252c4bc805b066239ba076ca33095a0f64515859b02fe1cd473b88ab10ea291c264820d01da2bc2117c59b07a60f4435c8ca704371ae41e880291a420a4c06f846316f2114c273420d8b36291c5198427083e0f3c4e884c90dea0e8c578837d06ca244c0a7894b0a7606cc30e88dc837701b40a18ced00da0f3c33b867b1ada0ff46b240798b66176c03c41a38ce219d43248d6d0bb611ba0a1cf471e76166c3578f6b07b229dc3ad8a8681fb3cec35886af0b7103de1e983d10dea329c17d86b90b7103b628d855280f33d14237406f99da1d8c2568a8d17aa1b2456685c3099e2b72036c0ed14ae01b407b806f00f2068c07e41318dea27c207eca2714ae01e4533875b19da00ac00b801f00521e3407e81bb036a06f41df894f11c2395474089d506d627fa07eca6f0712295c533875b06660eec41888a514b2293c0a1813080f3289c10d8a6f0e920e24676877514d601e41bc88c313aa1e9475980fd12fa0cbc1dd406f81ee01b4076806f041a086e3b485ad02fd0836076806d01ee068c03741e3884e14420d1ca67144e295c3ad8ced0ec6109c2888a2714ae299c3ad8ced0ec629ac1e983d106f20dbc4ea89ff0d72329a037ca2714ae29bc3a48ced00de1e3452b8a6f00de299c1998749084e0f4420f83cf0262050c527835914b222846fc8c671caa27541b589ff1d0214fc4a78d9317ae294a0a1c02b002e007c014850f05260efc1bb89d48263295c537874907a600ac00b83d1003e00a409886b10d221bbc4ff836d0a1e0efa098c8e114ce29bc52b8a4f09d2050c25988a114a637e428e80f11cb101be3a48ced0056005c00f80290eea29ac1bd837906de0efc4ea89ff1d663aac58a897d11c2037c1628a4f135a01bc5ce894e80f328d403c851b0a3a253c24f8a5281ef03b452b806d144e298c3ae8ced01ee1c1c3c740fd8056005c00f8029037606f41df8eab11c103de03680ed14ae289c531875d19da10a41e983d101ee29ac3c986390d52093a07bc06d144e03b452b8a630eba33b43b08a67066600ac00b801f00523cec35984c713aa383c45687a506d627fc26889ad0592367c1bb894f1d020efa036c0ed14ae01b407e87cf01ee298a07ec2eb00da03b452b83d3002e0f440148a6f01fa1df4676874114ce3b9435386910dde04c46418eed079104c64ff89d50056005c00f8029109e0dc41df40fd80da29bc0768a5714c61d143838cec81ef1d9c79d8ced0d4e1d5c533406d85d601b4535839d002e007c63080f701f70f0c1a18f5c81ef109c0158017003e00a40e981df077e054c1ba8da513fd01b6535810d0e6a03b452b8427083e29bc373806d12fa03ec29c8a530a3a03f452f813114ce1e2479b84970d2a0bdc36088a1116e117c17a8ed3135a253c1c080f68263297c5378a570a3a10a420f878314c6194431e8d8681fb03ec535810d085203f43c185810bca18e207eca6f14ae294c28e8a6b0dce043439a8a670f12125c19b8d9b17aa26b44508393114d03ee5358a6f0dce043439a8a570966123407d8a5f01fa299c3c483371b362f544d688a1072622dc38d80790a36127c4a740fd8f061b542c040fb8966))) (q (ReplayFast.packedGroup 6 0x287c08b899d05d60f0c5bc8e3506321c7c38e85b113d22b74047822b138e0e2c41241438d92069c2de899d04622b7208bc02501c22ae435e8ef3018e016c08f84d511fe12ec55180f1022e24d40ef8ced0f120e741724117867206e408b411f804a031c0708ab90d7a016c7798ced0f1203ec4f9832d0d362b9c35e83d307a20f3c20b806d083216cc47f805900ee383c258899d115222ac44c8e231cde25a408f8aa311a2030423186b50c1a2b346ce81ff0682271a08fc3d1079e14dc24140fb884e11b428a40e1972a00940638b3500b613341288429002e0f44014850b01f60384231811d8d6a18e207dc025018e1ae40f4833b05d631ca064c71f0f4d031e012842705d6031c0f58510818f031c01284270192144207bc319078503263b983c8818f00941e780c901ee1e1402d80c70ac6105a063c0f7004a03243c2805b04a21e1c0f58429002e00a431c85890bce0bac0f4899f01ce03ec20a811f023a031a08fc02505d6162c214842707a20a2c0b68e030f4d031e014801701ce10a420f8651126224b4464891b1272242c49484ab018e18f4697411d804a109c54b40fb81ee0bac0f580a881ef00940f140ed8636275a06ac0d50a42037e2cb85d10b762b6206acaa9156a17444c4407997b633ac4b08ce080e3181c79a406f85ee213a036c3cf00ea135420c406780ce016c00b801f00f205fc036806f03b201ec7a480d480df01e4038817e80db016c03683cf00dd01e60338427136901be65286d51939019e02d806700de019c03c850f0c6e016c3538f3b0a1a33b4036857303561d143a48f710f96374a042cae7148e0b2c4ce406780b60f3c036808500f2037c38386d5193a1b5c00b801f0052019c16b80a505163d24047827f055601ec08f8b7880cf016c1e7806d07a60f4404286cb0d22037c38386d5193a1b5c214802b002e007c20f83491e92179403d823b01da0a2c033828306b6395a076c05b01be3b1c38382eb09ba016c06f8ec7079e01b41e983d1010a1b2c03c870705d63d2436a8c9d01320a1400b801f00f63afc65389f51d6e360407b83cf1b023414664817912960de44a140df810a016c1e983d10d961a44053c58b069102161e7806d00b6109c00b801f1aee329438380a701be021403d40df8722016a053c3cf00da016c38383d307a235dc366869100f210a4213863905de1da433680a50df6029c06f8f2902d9037e00f841f029e0d7c1ae8cf90129029e1e7806d00b61c1c6bb842701da02166f28d4880f301e4012c42907a6009420f8a0880f3016c037807180da0f3c43183d31a3901be06481db02fd016e02d863300dd016e037863700e201bc02d878b0f1207ac04280791eb60b9203cc05b00e21e2c3c482eb01f602140f5806f0852005c00f841f079e184406f807b1422195c78a8079023a050c31080a6828710a421383d106c23d6208ec4270052055c0a9827f011e047207dc319063a31ca06fc42907a6107c1e78c6312de195c787408580b601c43c582eb0f1207ac037806d002e007c2c080fb01be141c03d8c6312de050c0f486b50109050e11b858115e62b8c56c8999138618f41638d7481bf0d0c1728219067d021604282370f160bac3c481eb0852109c0158017003e00a403d8c6312de0c7c1cd839701be3adc0ac828301fa35cc6b18d8f1aaa351c6d18d8c81fb109c6a440fb879e329206fc3d1079e1234253849d090e29ca038c05b00de18dc064406f80de01c4358805b07a60f4434880df15a22b24284870315521d0467640df87ae01b2038c05b0192037c3c5867700e103de57b8aa30a4625a2038c06d00b603241e780710ac635da076c06d002e007c1e7807b193a329433e80a881bf01c402d80c908521e1c31c407181be016c064806f002e007c20f87890f1a0bdc054807101da01ec1a183c3039a0e6404a81d681db318406d831f03d2116c6d040df80b60324213856712021e3206ac3cf1a3201b2037c06d07ae01b41ea8a7a80b701bc214805b0c72037c28480df0eca33b406a806f00b601b47b887590b71037e06a83ad0dda01bc02d806d07a20f3c1c180df064e166c7b885b903560d642ea8e0f115622b443a87a506d60ddc10d820d13e2257c0da8d9f0aa60b2428d851f1b2613444d940df8dda037c037806d13c60f642cd89d881ab035407e40df87a60f442db40d58dda01bc02d806d0b363dc46e9839d0ece33b43ab81ab1be203540f5876700de016c03683cf1aee32743098269079103560f583c709c901be16c806e810b0f4c1e785b30bb6170c2ea80df132901be02d806d00de021406a8edf07a60f440768ae715de291c2ea832d1c1e0dac1bb88a1115a287c49a880b1bf21e9437a8ca71a8a13444f886b504ea271c4b48a8b05920e1425383bb036223fc07b846b1d622a8a07bc51b02f22bc431d829c81db03540768379148503b635082f907a60f4400f841f06f20df42648a3f12261bd465384d113e217540f086b5012a26ac51584a7014a028416182e700b20da41d340df835a2b5206ac77303d6359a042c05b1de633b43c9839d00e201e61758c61002e007c06a4071884e1452037c05b00da01c4086873500f20e743b9806f13d612444ef89ef095a175436088ab10ea043439a8017003e0bac63088d5010a242c06ac1df01f502160dc855480df01bc03cc071021a) (q (ReplayFast.packedGroup 6 0xc2208dc0490235086e63281ed1222360a10bc4f50285065621d819482e710ec0b940d381ea034a105c677041505ce275814303ae03240b942138c2a2f320ffc66b0e16158c0ff420d82c60712105c0b3049239220ffc0b313a6160c124871d1c6a39220f4c3b30391078e1d983b71ae10186275843b028500de01b806083b70a4475c88091489075e3868eb482e705cc65e40c98aae1c2c74c86770daa1e2422a80c9016507366ed8db302de0a340ac802712a906f619d830880e300dc03841bb801611d20dcc43f028501c60b180708037004c00d41b78b3a254208fc049023d005e00b821c8363005c31541ad802e1c5a0d5c0171565041e00b8106834f005c59c41a3802e084a0cfc01712f5066600b8d108163005c0584181802e17720bfc01707c905ee00b8ace82ef005c6544165802e3a5a0abc0171c35054e00b8e4e829f005c655414d802e2a220a5c017113d050e00b8430826f005c105402d802e00b2014c01701021854025843d12f60acc77c815112aa15d432a865b0cda0ea429a80288263012c781411f853229b2069c0170cd618544bd80d316961a1c2ce857716220a2a08ec0911241046e6288c7882330a3c08bc35502fa33343da87d9100209f40a6410d8df20d9a07ece6906aa3cba07dc677179903d633c84730b3a034a078c19900a103862758aba81bf138430184e281b70ed416a40d58296288473440d3802e185421e807d16ce31fa067c61b0505031e0638ba1174e0b1c5d540c7818e2e7c1648ba2818f0b141658ba8810b1ad44f2407185fa28c423a400381a6000c067406d802e38242ee893680cf02940bb80a880b717cc42b402b802e08d411c802c8053005c5008e8d0e5d00965a98792803f04dc1f440178852007c0128639004a00ac00b802909a6019a014c02901b5005e012802b002e05fc3c081e28057009400b817f07a60f441e7805b00e200a420b841b00b201d4015878d00da021406388e511ba0de446a86b9194e0dbc46c40c78052005c00f80c709be33a2063c05b00e20f3c01484170836016403a802b002e00940bf878d1e8a01b40428735018e06f46cb8ab5155a1a541d98252818f005c198806d079e016c20d8059082e007c01280c708a612ec4a98a7b150e29dc2da80ef0d2e03d2063c0170662016c1e784170836016403a806d010a00940bf878d091a037c06380d511562a44711811a81bf007c4cc80df19d1035606388ab06de0dec711811b1cde281c48f813112ad021602d801f002e00945238a8b1572267457788ff159a12ec0de85d1065e1a5c55180f101e901b602d83cf082e005c012817f089a03f2015c05b079e00a420b8025002e158c0bf4029804a005c33b817e803f035400f85f70bf2016a00fc0d5004a0f4400f86b5010a118c036802b018200a40128ae7002e05fc39a83cf00b61e4c571825108e2106434a88f7153601644684085804a005c0bf86d5122e016a036c3d3003e1ad41e8802b194e118c06080d50b66009400b817f0e6a0f3c033806d083218042fe85e700b21e4c2858471010a038407d8999130a045c46740e1804a005c0bf873501c2290a07dc2cb07c1021600b8025148e26745778aa315ba021447f8935045606dc5ec402b81aa009400b817f0f1600a62fe8066803f009400b817f01aa0f4c1e880670c0217f42f387930f160944238801f0d6e0bec65386e5005200ac7bc8a428057035401280670c02005c015897906de25d2015c695004a03542d9801702fe1cd40bd819e8053009400b817f0e6a291c54588ff133a2bbc5518add143e0ccc34c84ab093603c41158b18803f009400b817f01aa019c30085e70bfa1e4c3c5825108e20d3c07d84d1074610a4015801f083e00a432a823b1bfa2bc207dc017004a1372070c695145e234446e40d5804a005c0bf80db01aa03f206dc025079e036a06ac025079e035406dc41700cd0356012801702fe019c26684d30c661e4a063c025002e05fc39a869509361b1419988dc802f036c31980db002e04343c1805b0ee203840638427083e0f3c07d8417097614e467380db002e04343c1805b00e203ec3b880e1023203546744119802e043406d83cf07a619b42d441178d2a234207dc017021a19dc06dc025085218e406380e1028603ec0ef80db004a005c08681170f120e741e983cf0d6a0bac08e82e50786163c18c8aed1926046208ec415015103ee21380e1004a145206dc429004a031c08e8025018e038407d8017021a045c3c4839d084e0f4c1e883cf194e118c540851503be036c32c871f090611e46658cef198205d417589ed0881045e07080c7004a109c355834703d214540ef8b80802f038406380250852109c0158017083e2ae408b8aef0d560d1c08f8ae70286060426989e10c121db437080fb15ba26742598af70a7219442fe89f3044a157c31e8acd03fe35720a1c02500cd047e01280c7068e1e0c0c08066822f00940708ab9018e1af402d811700da23fc2588071133a109c28a846d13e6047c76e89c5157a16cc2e28f4515b9047e35e802501c2045c7b08025115621d406380e115721af402d811700da23fc2588ced0ee22bdc2af854e822f1af402d80e1018e009421383d307a200a41e78ae71de633b43c4839d023e123425d84d5154623fc19c80f1028622b428a845d08b6077c2368ca713e6) (ReplayFast.packedGroup 6 0x289410183dd196a0be422681271ddd0616145802f029501560c5805482a700a46704149851e09f2043c167010d040e6578cd1197e33a46738cb50afa05840578a25164a215207ac743172d036e278819e810f13c40c2402980520a2406d807f005218542788153033e33446738caf0092040c1428ce919a603d466480870f6a1edc3f687ad1a0e31ec0e68973196a15f429240f599ce33440b38cd303e233a402484f107be00ec68c857d01ea33942b28e430a2a113473f83dd01561e72081c0db09e2067c65780490c2a01fc0a98ce719a200a433781031992021c0bc87b70f72211c3f4814919da152c1db811b038e056c0b1810b196a0e844908b4d1cf62b1c3cc8ce4829307fc118411b8a96088a081c4f1033e32bc30a807f02a6339c014822f050a339466981f101eb012401d8e7b108a21343ca87bd01563a146ed40db997e036c30a80f502a601f42758439029600a46698caf06aa040c0328cc902e22cf46ee410387be02746328191083229e41b089fc81b7185407a815300fa13ac21c814b01b503d6014810301ea0a146738cd319923af43ee825b0f7202646ee8cae81eb040c014828501ea339c6578cd31992090c75e41038052040c142809b197e036c10d8caf19ce33a41668ce481b7036c6574103805203d4081821b195e32fc6738ce507f60b02081ccbf005203d4657828501b701246688cb5006e334a014c0290332036a014ccbf01b610e466b80290c2a054c0b2807d19a632bc574828f0f6a2004115827881b7339c08d80db0052040c65f8cc902ea335c032822b02921f746d787b90fc637740e28caf058e33b208dc0db1992339c66b802907be32d408d8cbf09e2067c6578049010e05e43da87b70f7220e442387e904a615e42c580391cf634641ee8ce5089a39241064253842608361068cec823732d406d8cc919ce335c0148175015e194c0ae811b1b5e32bc3f182c705cd08ae1aa827c81b708ac63d803501b6028a115cce719ae00a4143809719a632bc147822b022e32fa115c029012e32bc66b822b050e334c57487b7108e25cc118ce7b19c908ae66b8029196a08ac63d8031147233942b280db195e094c65f84f102ce390460385150d6211546768705050e0ffc34883b519a616141358ce881b7335c01482c9058e33a4676824d13b61ebc40980da845732d40148097195e094c65f84f102ce301c16c8ced19ae0ed46748029012e32bc66b83df1a320a1c1358cd2817b0fec0af4029817a00a4278819f195d089e18886b90e1a145a014ccd7017a00a46578cd118f600cc0698ce9080a276c3d4884307ce164412d80b5887a01f430a82b30cb61954336806d02ae0ea44574029817a0f7c30a8caf19a232fc03e80d302a6339c0148cd319d2091c02586150076025c66485330fd61fbc6d78de11022194c54c8c3b196a0a34676803d0cda02d205eccd7044e09fc0cc8ce7017a07366728ad7199102f66688ce50462059c2788c0719da012405e8ce90802091c06d8cad1086203205ec16709e2301c03f86150cd639ec42687bd1bb636cc11581cd02de0a340368a69077a02f42ce86910f4e1c3431c427f844e33446728cbf07f60b04673843902ca08c66e88cd2844f089c0cc827f046225cc0248cd119ce33a465a83fd0afa0a7466480870f6a1fb4512429d8afa00ec2b28e43089a0f746ea8a2484ff0ac433582270c2a334463d827f1b8a0ffc664829d0f510ac6113819919ce089c4b98049196a09fc6648179010e1ee43f4816305d109fe278856502ce390c63e851508aa116c382869105160a040db42278562089c21c816519a63344674803b04fd089e673804905620b941138ddb0f6a1fb43ec8cd1197e01946648ce91b7a002c6a642e5810633446738cbf19d231e42be87b50fda086c5128cb485630bbc1728ce719a231ec65f8033048a0ffc15842ef8cd6185421c815302ca334466981ff15d233b43da809f01f21fb411e86390af22df2172c08305ca0292174ccc903fe0b9e0e28cec844f05e411342e5846e339c65f8cb504a705f4057825285b313c430a866b050e16142c586390e1a1c147898e7e859b1004160c04905810b2e67d8d011066342468586bf1a190b2664780d2858f067c27782130b0e16345b542c58aca3a3c3cd812908ba1c2c77f42c19e1231e215cccbf02fa339a14ec0491b6232dc043843919cd090e3ee87b91bb908b61168cf6816b1c8c21e807d0caa177c04a80b504850a6e03f80b700590a0e3b28e5084ff091c0248cf7051e1ed43db87ed108e38b464685cb1e4509f61438cd284d7012467b828f059a1eec3db8813108e0b4c2e08e8284d319543cf82b881b7199406d425b98f633a46698cd10496341c3d587ed16ed05360f18d531a9504c609880a4805700ac2d841038c2a0534081425588c2371a0d2c2890149040e03f84f102d2248405b819f09f20694081801718a9094e0b08aa4842719b4109425180262c8a10bc619042d093e30b8e24848700ac5c5410182ce0402120c45d18ee086a11dc56314a108be2b2816709e2390c63e851508aa116c142822e847313bc0a1423792e6025c10d423590822c72118c083014508ae27d822a845f1c1473f8691004e06da116c7bb051e2d82080cb010ab6061c73981011a8a14f2115c35f039908a62c98276823f164c08f421d862e)))) (q (q (ReplayFast.packedGroup 6 0x38c22580d3042a01dc5308cdd1b121a041da89cf06e227e2069c04d007e10d4112807b14ba0fb418c82688023004404082731b12269c0db40678aca380471a8eae80af015c33680290426087c30a8435198e005c040822f0486272a02bc01700ae03846b88cc700cd02862888ae11d9d019e040807d19aa32c46618cf101a6045a02bc0170052331c01280e100fa028430a80670c72015c50e8919046e00a450e81af0ce6020403e81e10596052404087cd0946243202bc42d009a00fc21a84110aca096c7538057117214542888261042a1924325814703962cbc48c83ab1ae20d444d180d3810201f466a828f1961028607080a480cf00a42c680170102009466384350c2a019c36d821f0c6608bc46589a71395019e01f821904b5005e21a80250052331c44e86151412293427784ed14523a8c1098287021a005c033856b01420134069813700ee083a069c0d308c22f2c6f386ba81a705b4032812e80cf18540148435113a331c01280e1009a282452684ef09da3a8c1098017050e043451484111c6a22e403382150d76130c0d08ced1992152c67340678c2a18e421a802508223a9c3258029009a00fc66384cb1a62019c35d40178052009421a804d012e185444e8a09149a13bc2768ea3042628a40708cc7002e04dc03b88b912763a3c434401789de01342768ea3050e043401f825b01a607341838017027a03fc6768cd7076a040c6578cbf19ce05f45d641cd8d76141427e8461025e06840c2c185033f330c0b08cba830b33942a38ce681a70a1c0868ced09da1b8c18d84851bce187c47180d3076a073467240d389da1b8c18d84851bce187c4718cd9039a034c0d08501025e0d4c1b6837b17e5034e2a38d6a804b00940c0807d0309009601280d30151028618386b91de9009606980250141034e069821b00520a2418f819e843700a4135828901a60c5c18f8cc70c2a22742b2826d0d121c3431c8e8f1a1e02fc10d40d380520a2413c80d304e2067e0cf84ed090a107462580a281a709e4014826b0c2a0a2421a825d0e1a18e420e827b1a5a034c0518dd707e509ee344831b060a121400783f084bb097401442798aca09ac0148cc70c2a0a2444e843504da1c3422d86391d1e343c13c8d2d01462bd410d864b10d22e3a13cc6d3060a1aea136c0290512097644e825c84d700a444e858d05120976514819f833e028a12dc04d08223202129cbb517661cdc5d841478822092a092c1470e52150a00cc43508fa13cc29d8a4d0a720064092421b83b2086a125cd2d1c3a0c8a121c22b197d08de1438d44846303b4793420f927622e20d5cc0f17f60dcc61840d380ae034a06cc8690059019e014820f014a019c03e81ab01b1088e1118c1117da0dd45fe422f9a8a3b441b040d980fa005c06c819e84472dec5b1837316b5086e0e584350146014c57a864b056a1ffc56d841c841b2e145a08b871731080e27a8e90824b10d4324812483ff2d3c6628c5f0e7a30920e6c1cd03fe0dcc60e8b0d092a30820ffcb0317ea12545fb41cd98122c1c24a8c0a838f0d5460741b7942a172450c41a1834214bc60941a183420de41b98c0c83432fbc1b78bf8833b1564601836b182906663c9871d17b9061607080a282af231c49784a11239051e1d483a50cad04be22b8b5916be0dbc5ab410592ce37cc62d874318450386144802881b7345c48a8c6f05da1d2c61b40d3957e34b445c40b58df20d8a017c0530ffe13041fb402999a200a467080db0c2a10d4017866b0b422dfc3cf8c7b016a32bc6638105197e020400c802303ba334c45883f707f226bc2128cd701c2339c1aa812e816b034c017c0db198e31ec6748cbf030a09bc6748c7b198e32fc0c280a3086a31ec6638cbf030a092c30a807d00a6067c0a38cd3016a3be405485a5031a074c0ea81cb005e2824514851919da055c35586ea828f092c0a3418584960a146698147807607c4299835504f504be0be8944820b18540a181570492084a070c4350cde25042d082a716fe0bcc1fb872704ba0a8c23e87a70c1a06dc3684025886a18543378cc700fa11cc1548a7501c2067c04d85a5116a38842768177141231fc18a83a90d5206841758105004a312c2b1841c824b14dc1fb40e1886a19bc15488b51c4214d40cf40db82a6038403e818101b606640d48e67013210f46688cd7197e049465a812f00ca339c672814719d104be67a84ed1cce10441958923025a015c0bb826d067a04bc2808798828f05d42be803b080e15240ce8147001636f43f587f10fe620843f4883f030906762a487db1b5e1f6441d87e310ce06160c283dc824b036c65f807d0302339c0ba8cf50132335c27681a9009610f40ae8aa10fb636bc3e187e305ba3394208832b1172015c0bb847b024a0b9a0ccccc9012e0382092c45b0c2a19b439185630342012c04c857b056e0ad409286d309d1040e6748ce50d7e33b2070c19902a6331c73384350206071c0b28cd1030233a46578cbf19a615f40b88011158606041b38355128a18dc4698e191396067407088cc838f334408180a502a606646638285197e339c0e2c7df19a506660818cc8831700f414d4185891e149a081c1531cce06144438cc7046e02740818cd6830b054c7338435013a06146688ce919ae3394676803b0afa101c12386bf0cca178444287ed1072) (q (ReplayFast.packedGroup 6 0x2c9a03bc289050a32fc0e28cd080d701a40078ceb05120a146578cd11316334a034c019199100965ff872b0de6050a00dc60f0c26167c36781770d221c1462b401999ce1cd400780670e22009433183b50036334c143806900d6019c012866305861c4400c8735001e059c4168cfd1c122e5c1da8c33026a0e5c1e28c05068a2ca40618cb480d71cd40338711004a198c1da800f0036334c1438c3300d62e5c65f8161196a07ac0e98c5d03da151c672406b82d6334465a82fd037a3012034c73115e226e439587a1062e01a200bc7a1062e333c00b401b85860a4400d8ed7186637bc161827505223d5c5f540698d0a0c2c00b40258032026c66b40198032339a00dcbeb13722fa200cccaf00ce006c00c86630e221cd414a83b51d7607f4007816f02fa32fc0b384f112423a7c1138cb51c12009200cc7350032334200dc01b19ad019e0078cea80af174c014c8231019006e04e801a8047334465a82fd19ce003c67587110e6a33a4011857d0cbe31ac65c8c048037339c0078ceb195e1cd400c8cd118f6011402b802919ca151c5ef81f105322a7400d816f00b7248465f40578e6a00646578c7b008a33441428cb50076003c6758cd303e200dc53e8cbf1006021c055879680531594120402585fa3012011cbff0e561e845b9401b82fa39f4437808c80330a1c6768057007e00a40b58127017200641328077058a006c0f5896d063e12145c68ce48037009402b8029024e00641328077001e0a2401187a1042a019a00cc029004605ac02b803f024e02e4012870d0e0a0a2400787a1003607ac6f7825f197a3a8c34880191c4a384c18f806911fa2f4c035805a80d3097c093803f0b5e096c026805b9dfa035c3848ce4803700a4011816b00ae00fc09380b9004a1c34382800f0f4203e42b2850909fe038c010801b00b62d0c65e81b880b7105c317814307d601bc348402382d6015c01f8127017200943868705197a3a8c3488e2500b6008c47188fd19c500a601280570512003c3d080e100520994130807700e601a452e806709b207ac0ef81d312da055412f831f026e04f405f84450a25019e00780d303fa06a407c80a10aca142428681d5079a019c66c83b517562fec5698c1a80cf12a458d402981c2009402b803f0512003c3d080290b162f4c3068413087e18bc66b809f076a02046f78c8300ce16c2040c0f9147a06b2014c0e1004a015c01f8289001e00a46f78c8314ca18dc07f402981c2003c01287a101f2079c00780250f42038407c850d05121424069802903aa0af402b805901ea040c06383b5185e2efc5858c2b1836174407780c50101040e1448cd681ff22fc67440f992ce041407c875b0e9231c207cc10512ce30cc3a08c2e81a7034c67440f58c6e0092070c02500ae2c54011826511b5008e02b803f004a003c07a858b044a18bc01181f701c231fa07ac70d007e003c0e886db063203e412d8a65087e01bc3178a0881c310fc12d88df1685036e207824a8143305c6268743189d00a65c980f516e10096676800f0052162c31c8bff08560a1c14480a304ca335c04f89b5076a036c31c8c3118661cec611856503c2079c6718025003209440438ec4813f198c6754029805226d402ac42b09de13b47518638805333b4144800f0052036c465872b0d1a1a143458177087e003c06d8bff0c7208441108731062e3864395868d15e20ea474f831f1196028c026802d017e05ac01280d315d900960ce802480530a2400780a1087e027c31c86170c32028c02a80291c6a337a04fc5870b1a08643168de31452027c0a140a1801e0a2405080a281a7197c3328d6e816b02d41b0807f028502860508c5701a637ac42b84110d0e365475340d391c600fc026822504b604fc36d86e307ee1a2418d8484814300fc10c825b1bc502163308d1a810312ac62240138d1a1892008c013002100be21b802e80db0774036406f8b0e093a033c1f70449015e14480a280ab238c20b8deb1bce21aa014c8e303ce159420b8deb10d500966188b7106ea303a00cc2511d0d005e1da81aa80231124008400f801e054a008c1070915003e0148011002e10d42d08b7f0dda19ac30a879f0b16227400c866705e61c8412c860d19c61a9c0078b3f0d21006633584350c2a16843cf8b7f0b16250444e8e5105062cdc3b3864f0332098c12c847f171d005e008866b0c2a2704014401180220604014807d034a185421a8011004a005c382870d00522274348847d09d606040108d910a120064092853b08b2143c64c88870e162874663812103a609cc672819f02ad005e008818100fa00a414480a5005200440c080230042009421a8165198e227430a819106c2080c275855b0a2224140c88887007e07640e580551482095c0508085044900460708435004a00a444e86150022005c386870b0e0a282451486910792008c026803f03be07940f585130172110c64183f100ee328200bc01101c200a400b83c9058e029200bc0110052227400b82130b1a28a44da4017802226d430a802909de00942768ea30c7200446638b33113a28a404b806f03d6074c28c8d0f0c3e1184676820d030a094c15c8cae8023038400b807d014a015c31a802500ae1c34014889d0e0a1a4400b8081198e2f04385842d0046008403e80e1007e18540338a1d0c6e0044286850903ce) (ReplayFast.packedGroup 6 0x3384024800f19d60a1404e403380323394019805519ce05e407ccbdf001e34e46754055840a045c27b4033803233940078ceb197e00cc02a8887013e03e465a4033801e33ac673828519a600cc08f40fd87922d6207cc0f90f6a018c4008a7d024d03e607e829914fa373c4028c9118921f7407c412799360b8469e40a599a2020c14480a3814a00bc0514125871a14e427a86f10285036e18d831f01b5048663d888719c1047e144828519a229f4669411d8c2e0bfc6ca8f1f00f504661f783f0822f075c65e40cf94aa033a009c6850d160d7c5728685002503ae03e843b09d603ac493410d9a9e361c4b08d78820f2bec1188b6c820b36146a1815f1af5040e51c8ce68013018c4008324800b093400480050b2900261488661049a0b442ca8811001223d2080c7ad0f86383207fc11d01e903f664d88c51a7903e6057815d0289021e0b3808712ba33cc72040f79d8a04340a1407f80fe13c40a14019801e006207ac4f100fe052c0a182551c89006600c8cea8173120c78e80b881e303a42288ee681df0c5c09d40eb84aa050a00cc083003100ce40287dd1d790006019800081b3152c06c40218a36005a008c02100210386017813081b3198c1dc40d7887603c2069c791160a1e4a00cc48d0031016e1cc80f6803300643498289003232bc66880d300b60a1469c8cd280b705bc0b8805a81a733446728cb5089e04440b182fd01a6000a06ac163107e20f440387c51c222aba00cccc900323394062840918f502767028cd28113198c169405d8cc6291200cc09d018a32bc02e80a3003210bc65f855b02d619e45a8890519da0a146698bc105ae0bac14c835517c22f943ae8be2803305ac33c8b510031017665780c518f601146728cb5022600c406a808900b9006600c8cec81ab32bc0228cd70f660172069c7c7100e29f45ef409d999232bc6728ce9013a335c0178c7b081a093401a8b3a813b0a246578ce919ca334404e8c7b008a10346ec80898f5236c4044829917bd033621984eb0285032603e8172818b027401740238222008a061c5a70fc9009e53e882f0a4900061228e4d004e000205ac3f70bda0fc204fc4eb013e0b6c794845d057e240a04fc5571cc5022e0c38e9e80ef0d8c37b80b4809b1a2c542404382c203f2017ccd7012e022c657809f19a60a3c026802f0cba01dc670800f19d619dc676804319ca0fec0618ce7020232fc7348803100e200442387bb111a39e4749864708ca05bc387855b0a79030e73d89831489022e04f8cd3005e19740638567195e030c007870b19d6257465f8e69100e20043dd888d0c8e1c3c147808b023205bc673843312c9030e6748caf19c2346408f8066813f0a1c0264077807e01dc0f381d90c6a241428c80c50a29013604f804d005e025c32e8cd319a232bc0f8800f19d629f444a88030b221fbc6de8ce9082619dc75384330185031621088911a29027e04b809e8187334c6688ce719d6076c676409f809a334c6578cd119c20124007809f19d5013604b804c80af0c44763830906761a145aa404d801e00bc061867719da32bc67582950cba013402a805719cd0136657804d19d5030e007802f0cba031c6578ceb052a334467482470e16159c4ae8cbf018601540628ce6818733a40618ce0808700bc39a80c70cba04cc4598043076a08b2063c00f0cfd00be66b80c7005e00642198097001e1cd403386630ab613ac0b282bd09320ed44df8be9042e050c30b838d08fa077c0a740c799ae025c657802f00ce198c026c2950ba620346d88dcd19c100761f8801d01b100be66b802f19da01340ad84eb180d01360178ced0ac21c2c4ae8cbf09d6301c0b58cb5015e3a64226800f19d6025c65782950072031c672804d19c210cc0b28aa7057a334c1b0835517ca205c330828b0f7e33a401f80cd021601da026c0af001e33ac1fd804d19a208ac14380d519a5031e74c844d001e33ac44380b30192338468c857919d22b7c75640c39a321fea02ac43302c900be66b802f001e33b46738ceb16a2056c0b58167196a32fc4798097195d013601c81fd05fa31b406885790f8a20f41ee402f99ae030c676809719ca33a4203800f19d619846738caf052a159c385895d197e05f40178cb5089e0134668828719a60af41aa8ba9120e2f92026c0390afa0f7441b8db11c2d00be3858567001e33ac3308ce519ce00f40b58c071c622c4c210842d00aa28a42bc8cd10ade091c0178ce1009a0fdc49d8570818b05f471440c399da003c06186d50ad21c2c06240c38186335c0078ce719d615a4208870b058a257404b8cb5197e32bc057816111dd030e676800f0ad21c2c06186d5018b2f0c03587890e661bcc4da40c399ae1c2c747800f1a3233ac6708ce9196a02cc2c986610af209dc669828719a2289412387f4814301ac2bf409f89323722046c54903d102062a489bc80ef09945a1406b8f260e743c44069809a11142218335005900be7258cda804f042c0754011804e0042011c1bb0195006e3178c7e802f339c00d806900321cd400780670e220f240f18cd70e6a198c619873115e22ffc00b401b80d200641db854b0e6a003c675871100d601f404c807709e20a24142807918f610dc012814302f6186430b862f0c5a32d4011810f010215ac01782051c6a103c65e801b1d4a17a2040cc290c16))) (q (q (ReplayFast.packedGroup 6 0x8cc017402d8cc219142dd82ce8053001c00a844d196a00e40078ceb008a00fc00c807d0096008c6738da3197e01fc21b8ce1005237040f7802d088a00bc6748661045100be01f858b04ca089414986b91166118a014c00f19d60a444018801107622341ee808519d215e407d805d19d9001e00a80c1001e011401f801900960954143802319a633ac6738da3197e01d414d80b7124204ac0f94003800e31ec00c804b013207f40d48003007a01141d9802902b60194278829b05020a2a014c0190352005404c8ce508b2118403e8cbd0046339c2a48029086e050c03f850509fa32fc5b7817501da2e2459840298032005422c8461197a008c6738ce519c202f407f8cbe804701f4030401f80fa10dc75380cd02ee167c1ed40038032026466b801f003202c46728015089a32d40b182fd0222000c3e187e7011a339a00fc1fd003202641454007800e117400a8c7a800f31ec00381631969001e00a845b08aa32f40148023035205b400c809903fa01fc0488093051600640d4802302da01fc21b80150a1e142c282803b089a033c1a8835f005e0dfc414882b10861f0c3f78cb519c2000c06880711c6a042c00385790afa18e43118ce90b2217b42f5801e805f006404c83b319ad008e00c81a903fa0054719804b01320a2c05880290046108428184f109fa2d740178b59025e06d40a88b2c805f06a40768b89012a2cb463181b315f100a617e8cb480472fc40a680fc8017043c17e803b19c20d3400787ab19d6018c3f6800d0196335c005824504010056007801502b6006404c802f00460154060816d09e20204058814b19ce10dc670828719a20bf40148ce50222152422783fb08ce12d40014029803200540118099005e0154060816d016213c47248ced002e031c0148ed7126e385406740298032008c0588ce719d6011404083b3013200bc00a8055018205b427884151c9233b41e48711002e18cc0144081803202640178cc880ab006404c802f1992005402a8075996a05a465f405599d60114011801500ea0ecc0ad8055101a1f8c673828702ea0204668811b19ca33b41058ce9048e198416a40559042210c6d78019009601f404c802f002a05040b6803d008a01d4011815b19ce0a1c0ba8d4d1e5a3344055800b005a020c672812d01ce3b1c02a87f10fd226f408d854519da3bc4271820b07f210442328ce907c6338202ac12d0032012c6de80551cca33a2041c0190a9202046dc8d330fca338423287ed086e34546de8ce880eb008c039c0b10031008e0118cd280ab07bc6f48c58802b01cc00c8099005e332402283b30046334c00a80b1047601541438cd080e7006404c802f199201141d98015196a058c6728111089e041a02accb505fa07f46738cc902c633ac67683c90a961c4400b8b5916de2dd42958226802b006404c802f1992006404c802f0046005402a80ab19a602c46738cbf00e636bc3f1806502ea0114040811b19ca08ec676407380ca353202ac02319a6006401e80e3025a02c430d804b00fa00b40fc81f503f6026467280e908a20054738802f0556068c0788ec7047e146428b80950ad60ca4039807501f604645e88d77020a354200ac019009600f40c580b708a213c400a8e451a2607d418540458032026466b4029985a30641ec8c1e8047006404c8cd7003202640178cc919d601140118e491d3213c40418ce6804701140118cd1003202640178cc903c633b40148cbf00aa031c00b82af040e05b202ac019013200bc664804b00fa03844598173196a042c1568ce6805333ac6768663003202640178cc903c60114148807d00aa031c0b98ce70052321202ac019013200bc1e4807d002e2fa421d85571206065c0d3896a808b00646758099005e332413a8ce5008a33a4330805503c6031c0448e45196a0f242278c1a8113006404c802f199233ac672804519d2015467680c7002e10ec0f1866104ea01f465f83c901ee071a02ac66105223a6467380831d32339c2a4870b080e09d42788e450a2e32d40ad80390222113c06a83b300120f74407885f1bfe0b3a022c019013233940118cd119d60a440178cc904ea162c022870b1d3203ec78d8ce702b615246d18cbf1c8a32d401c8111089e00243f281e8808b006404c8ce519d60a440178cc904ea078c0228e45196a0f24088844f16122f9c78f8e8b01de0aea022ccbf19da198c00c8099005e34ac6644023803233ac1488099005e332475c8de1101a0154672802319ce3a64022402383e23ae440187ef1b7a33a43e18019013200bc6648275009233b438586770046020e6d18cbe804707f400c8099005e33247228cb518da15e4011405583e233ac75c88030fde36f4674801900fa05cc1058ce719da012633181da808b078c0448cec8033006465740378f920f72019c1250285009e21586170c32189c72e4019814a006404180a280330064672800f19d607f40198cc90aca009c67680f902de07b465a803719ce05f43888021197e19e4278816712ba33a411387a10c6215f4600403781f205bc013801919ca00cc6648565001e00dc0b3895d1c86022c1428e0909b214f425f87a2806f006467280f902de00cc66481fd03da32d40228cbf006e2f7a022c01919ca01140248120804f00cc664801919ca003c67582850e1603cc6698e8f0af2009c65a40338066) (ReplayFast.packedGroup 6 0x1074674800f0afa2f1467586330cc22f22004c0510012332400580031b8a1ea441087af10ca1eac400800f006a33ac6e18eb919d2334c0398ce7140a339422e820b19da006c06c8993197d002e66880091992000c02c8d60801305ac00f800900161c92004c01f02d6002402080c518f600741ef8035010a339422e856502523a3c7768e3f149202240088b1700dd007e0b580090082031463d801d07be123420180b90832007c0078071011d021600780c518f600740338017010a362c6e18d8880e3159c22c8461091a05ac0388c070e1613bc143836704460c0c43b8095095d007e0b58725012100260628c7b07be05ac00f8ce5012e30f4422884d10721ec40498099089a0024072409987be003c0628c7b006a00dc668808f0afa2d44674409387be007c67280c5083200740b5809307820374048856716a23b242574097803a339a04acec916a21b7a049c3df003e05ac3928ce50123003c047c0c518f600746738ceb015a33b200fc16b003a11742b281290f3607b4289805b1d8e3caa005c45d19c9001e00580068033007c00c402380460062046c195003100b61ed8018804b00b4012408b81920062044c02d1411021e3e98018810b002c6b840838ffe006203fc02d030101f667e801880f736ac00c407980163a2a03bc8b5003101d6750801880e320b400c4069801602a2033c00b018d0196016814280c7002c145404b80960062030c00b04dd01760c1801880b7062400c4057831a006202ac08f0031014e048801880a3002c66b4045886e006201fc093003100ce0298018805f07fc017874d0e821d6c61c402f805e1d243aa8c74805f30d439d8c3680371c442a585288017006404d800a801b00b439986f10471002e00c800b001a33b400d80230e163a643af825502d9006e664800b197e339c1428cd30fbe0a24668400d801e33240058cbf19d60034673854b0e2214a443382850fb23af4669400d803200b439a800f003610dc006847709d6155c019400d803200340b78cc9001632fc04c8c7b19ca02c408a854d19a601941aa83b70186070a006c019001e0d5c00d400b80aa003c00d802f00320154007801b086e33ac0058ced19920edc04c8c7b001a33a4205819719ce152c00b8e1505ee1c446148c190ad6136c07a8b0f021e32d2017c3570031006e03c8018801b006404d86790032003c00d800d005e0084086400d8032002c0068d8a803700640168437003608146d5840f0b4600fc06d867902fe1b6200dc019001600bc00d87d3009d006e33c8019005e24ec21b801b053e0a940228057011e13c41cf8158808b13c457e80770089006e00c802f086e01442428afd005a006421b84f1003606c402bc00b005e15ac634401b801600bc2b58cdf005a1a3c00d404f99ce0084676400d801a35f201fc019062e0a94516400b80aa332400c80990016013c21b80f519ca31ec08a8409007e151465a844f02c604043f381c102de0d5a027c0190016003c672809918f6015401a802f021a2814670403f801e13c44b1800b09e200bc027803f15fa38ba01fc019001600bc02a8169009e015c62583f91992002c0178ce5007e1524673403f8032002c672809918f6045401f809102de056c0e087e710c200b40058ce509e200bc33d870b028631a430c844d096e028202bc019013204e46728c7b0912016a01fc019009e026402a800b02d204e467284f1005e31ec02b8159127600fc02dcbdb021a04542a48b2108ce338201fc01901320b8c45a8c4b054a0a8416f803f0839015e00c8af100ae0b8c45a894d054a0a5a02bc01919ca026463d848917b6043408a854915fe2c9c2918b20809f006404c8055001605a409c84f1005e0c6c18f8321009e064c05d8109008a015c241868d050a0d8a02bc01905c628b44a6829680ab026c00c400b8032158c2788141013231ec33d870b01662fc44ae82890c5a01fc03a8cc919a210dc005405180320c6c18f819300a1011600c81931bf500fe4ee80d28077044c593402f8032314c00c8053003233844758066805b01f400c402b83b2099c44884ed0a2500a610e8056803b0064439870f005600a404b894919d631ec6768465003a338404d83ff19ae2c7433180b11096334c4498646803b21cc015802900fa014c0cd801d0e5900ae21d816501360a2c0158e99005e00b42218117004500be74c802b005e00a421d809b03ae3b640b2831b063e0c8474580d6805f3a640158477005e01046fa89c90d6213ac2b0807d019a26d43148792805f15840c7843b005611dc014809b12d61c7c2758aa7116a120474c844300fa00bc348846102ca021c15d80bf071d00be01584771d321a1c016c0eb1be900ae0c785611c5500a603e8180803b10ec10b400588160012004c10b0699000e0018c7a800f016c7ab40038006334402283b3007e006400a844d00fa012c0d4800f000e00a41fc8cb519d6058c01c828719a60a4400e858b04ca01ec085829300120894128880f03ee0b4c32e8bd30c1e2724625802a803b0fe4007801900fa012c00a8d19086e01a400e87ff00fe38ec08e4029850e001c00a844d196a00e40b1800f19d601141d980190096026466982910052108c21586170c3238d46728111001203543f2880f111a0f740168ce903923a6c0df85450a9233b40b78ce7159624fc10482bb0886)) (q (ReplayFast.packedGroup 5 0x33b40048ce70e22004c01380150062014400880010036003466882451b8a1ea44218b1d0032119402a805700a6073c02e806501be13bc0268e34803300643038baf0a3e310a00dc007000a003c675867719da0024673871100a219741438cd3076a328c3234019808e017c11a8bcf0a3e2e92000c007000a002433b8ced002a003c6758051000226e4036872b0e6201f4342831d062e32fc18683b50086334c1438cd1007a2eda009c00b0026338200bcce102060052009c015002200742b28ce714723392005c007000a19dc6768015001e33ac0198045010e002c008801d0aca078403a81e7004a339c672801b0e22044c2278079163e13f40a5400b800a001c04380450cee33b400a800f19d6004400e802519ce1c440058ce50052151c01d400b800e003c33b8045003a0094013807b0bd6167c0448d0f03be00ba002cce90016001c007800100ce0054008801d0ace0014669828719a200d42be801905fa18cc5dc4005801e0014675400d80a233b46738ceb19a601246684007803e001c04b8cc8800f001c28d80171992159c6764007801a004c0038021001e01446768ceb002a332436a8b5112ba00e4672815b197e113c02180af19a60a1c4848cd10af217f42f282fd010603446fb8036802733a4006800100a2003c6758015199219844ae8cbf0086334c14389091972334412382fd177600d4016400d8e1633b400b862f0045001e003804b003a013a003c0070ace012a003c70b0f1221b40358001001e001c050800d09de029c029803f0a2a26d4031801302d9001e000800f003a01cc5cd8011000e05b4015808c809700440014041803a0042001c003199100f602c8c3e806b0164030402d818a31ea015c04b18f500a600e802a803322240144005800a014200ac0011969002e1268050801301fc04540018012338400080690032000422e801500d10006007816b008a002c000807b0aca3a3c22e859f1c7e0222000c16b0016031463d801d006601146728035016a014400d805b00ee0a3403c8409000200b200dcafd090a3a7422380648003006c022800b050e052c12483b51e1a0b4c514880f102211843f687ad0002334200dc0410036332200cc00f0016005401e841308c2116412a80188037006c020c65d006b007400b802d82d6002c5a88cec80170144005801f8352006e001801180b201a2005c01f001608f4008801b124635441268c7a8023020400f800b18f60934122841d0021007e0048ce08017002c664801b88ba003c04f816b0e4a019c027400b8016020420e800f00d20074016804119a100466a88d59003a0104007802c801707f404080610246) (ReplayFast.packedGroup 1 0x1005a000a000c00b0002339402080168003001c002800b19c20ffc0078ceb0cee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25423 : (runProg 6 (evenMask 217) (s25423,get4 s25423 0) p25423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6069 u6 6) u40 40) u70 70) u104 104)
  have u89 := (R (R (R (R Z6070 u6 6) u40 40) u70 70) u104 104)
  have u59 := (R (R (R (R Z6071 u6 6) u40 40) u70 70) u104 104)
  have u123 := (R (R (R (R Z6072 u6 6) u40 40) u70 70) u104 104)
  have u30 := (R (R (R (R (R Z6984 u6 6) u40 40) u70 70) u94 94) u104 104)
  have u110 := (R (R (R (R (R Z7010 u6 6) u40 40) u46 46) u70 70) u104 104)
  have u118 := (R (R (R (R (R Z7013 u6 6) u40 40) u54 54) u70 70) u104 104)
  have good : Claims4 f s25423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u22 22),Z4478,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1826,Z5642,Z1826,Z1826⟩,Z2689⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3789,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u86 Z1073 86),Z4606,(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨Z2214,(R (R Z6740 u40 40) u104 104),Z2214,Z2214⟩,(R u57 Z2917 57)⟩,⟨⟨(R u91 Z554 91),Z4118,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1331 u25 25),Z4939,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u110 Z2359 110),(R (R Z7099 u40 40) u104 104),(R u110 Z2359 110),(R u110 Z2359 110)⟩,(R u118 Z3186 118)⟩,⟨⟨Z748,Z4280,Z748,Z748⟩,⟨Z1553,Z5165,Z1553,Z1553⟩,⟨(R Z2563 u54 54),(R (R Z7798 u40 40) u104 104),(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z928 86),Z4510,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u101 Z1895 101),Z5730,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2742 101)⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z3858,(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨Z1180,Z4642,Z1180,Z1180⟩,⟨Z2233,Z6852,Z2233,Z2233⟩,(R u57 Z2953 57)⟩,⟨⟨Z596,Z4162,Z596,Z596⟩,⟨(R u91 Z1390 91),Z5029,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z7210,Z2392,Z2392⟩,Z3245⟩,⟨⟨Z773,Z4312,Z773,Z773⟩,⟨(R u91 Z1591 91),Z5197,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2626,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,Z4542,Z995,Z995⟩,⟨(R u57 Z2067 57),Z5771,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2815⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1199,Z4676,Z1199,Z1199⟩,⟨Z2254,(R (R Z6925 u6 6) u70 70),Z2254,Z2254⟩,(R Z3073 u59 59)⟩,⟨⟨Z618,Z4202,Z618,Z618⟩,⟨(R u91 Z1424 91),Z5085,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z7366,Z2433,Z2433⟩,Z3270⟩,⟨⟨(R Z799 u8 8),Z4410,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1652,Z5370,Z1652,Z1652⟩,Z2654,Z3413⟩⟩,⟨⟨⟨Z165,Z3727,Z165,Z165⟩,⟨Z1029,Z4574,Z1029,Z1029⟩,⟨(R u110 Z2162 110),Z5851,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z2866⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,⟨Z1236,Z4710,Z1236,Z1236⟩,⟨Z2271,(R (R (R (R Z7001 u6 6) u40 40) u70 70) u104 104),Z2271,Z2271⟩,(R Z3102 u123 123)⟩,⟨⟨(R u30 Z677 30),Z4234,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R Z1494 u89 89) u94 94),Z5127,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨Z2471,(R (R Z7611 u40 40) u104 104),Z2471,Z2471⟩,Z3291⟩,⟨⟨(R u72 Z818 72),Z4446,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,Z2673,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3525,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z909 u22 22),Z4486,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u34 Z1833 34),Z5654,(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z2693⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3800,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u118 (R u86 Z1134 86) 118),Z4614,(R u118 (R u86 Z1134 86) 118),(R u118 (R u86 Z1134 86) 118)⟩,⟨(R Z2221 u123 123),Z6755,(R Z2221 u123 123),(R Z2221 u123 123)⟩,(R u121 Z2933 121)⟩,⟨⟨Z560,Z4138,Z560,Z560⟩,⟨(R (R Z1354 u89 89) u94 94),Z5003,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u110 Z2367 110),(R (R Z7145 u40 40) u104 104),(R u110 Z2367 110),(R u110 Z2367 110)⟩,(R u110 Z3196 110)⟩,⟨⟨Z755,Z4288,Z755,Z755⟩,⟨(R u27 Z1560 27),Z5177,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u118 Z2578 118),(R (R Z7814 u40 40) u104 104),(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4518,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z5737,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u118 (R u86 Z2783 86) 118)⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u104 104),Z3862,(R (R u72 (R Z405 u70 70) 72) u104 104),(R (R u72 (R Z405 u70 70) 72) u104 104)⟩,⟨Z1184,Z4652,Z1184,Z1184⟩,⟨Z2238,Z6874,Z2238,Z2238⟩,(R u121 Z2974 121)⟩,⟨⟨Z604,Z4172,Z604,Z604⟩,⟨(R u27 Z1396 27),Z5053,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7261,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3257⟩,⟨⟨Z777,Z4378,Z777,Z777⟩,⟨(R u91 Z1598 91),Z5231,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2641 u123 123),Z3351⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1003,Z4550,Z1003,Z1003⟩,⟨(R u121 Z2106 121),Z5779,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2837⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,⟨Z1210,Z4684,Z1210,Z1210⟩,⟨Z2258,(R (R (R (R Z6938 u6 6) u40 40) u70 70) u104 104),Z2258,Z2258⟩,(R Z3077 u59 59)⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4210,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1428 91),Z5107,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2442,Z7418,Z2442,Z2442⟩,Z3274⟩,⟨⟨(R Z803 u8 8),Z4418,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1656 u94 94),Z5378,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2658,Z3420⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3753,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1034,Z4582,Z1034,Z1034⟩,⟨Z2181,Z5857,Z2181,Z2181⟩,(R Z2884 u40 40)⟩,⟨⟨Z510,Z4092,Z510,Z510⟩,⟨(R u86 Z1240 86),Z4718,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2275,(R (R (R (R Z7012 u6 6) u40 40) u70 70) u104 104),Z2275,Z2275⟩,(R u57 Z3112 57)⟩,⟨⟨(R u110 Z704 110),Z4248,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1499 u89 89),Z5136,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2480,(R (R Z7660 u40 40) u104 104),Z2480,Z2480⟩,Z3295⟩,⟨⟨Z822,Z4454,Z822,Z822⟩,⟨(R (R Z1791 u33 33) u39 39),Z5538,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2677,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z916 86),Z4494,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,Z2698⟩,⟨⟨(R u72 Z335 72),Z3823,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1152,Z4624,Z1152,Z1152⟩,⟨Z2225,(R (R Z6771 u40 40) u104 104),Z2225,Z2225⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z578,Z4146,Z578,Z578⟩,⟨(R (R Z1358 u89 89) u94 94),Z5013,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R (R Z7180 u40 40) u104 104),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,Z3219⟩,⟨⟨Z760,Z4296,Z760,Z760⟩,⟨(R u27 Z1570 27),Z5182,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2594,Z3315⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4526,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5748,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u118 Z2790 118)⟩,⟨⟨(R u1 Z415 1),Z3868,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1189,Z4660,Z1189,Z1189⟩,⟨Z2242,(R (R Z6900 u6 6) u70 70),Z2242,Z2242⟩,(R u121 Z2978 121)⟩,⟨⟨Z608,Z4180,Z608,Z608⟩,⟨(R u27 Z1400 27),Z5066,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z7283,Z2418,Z2418⟩,(R Z3262 u123 123)⟩,⟨⟨Z783,Z4388,Z783,Z783⟩,⟨(R u30 Z1617 30),Z5295,(R u30 Z1617 30),(R u30 Z1617 30)⟩,(R Z2646 u123 123),Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1013,Z4558,Z1013,Z1013⟩,⟨(R u34 Z2137 34),Z5789,(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z2853⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,⟨(R (R Z1224 u8 8) u22 22),Z4692,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2262,(R (R (R (R Z6951 u6 6) u40 40) u70 70) u104 104),Z2262,Z2262⟩,Z3093⟩,⟨⟨Z660,Z4218,Z660,Z660⟩,⟨Z1447,Z5112,Z1447,Z1447⟩,⟨(R Z2458 u46 46),(R (R Z7464 u40 40) u104 104),(R Z2458 u46 46),(R Z2458 u46 46)⟩,Z3278⟩,⟨⟨Z809,Z4428,Z809,Z809⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2662,Z3436⟩⟩,⟨⟨⟨Z181,Z3758,Z181,Z181⟩,⟨Z1040,Z4590,Z1040,Z1040⟩,⟨(R Z2195 u59 59),Z5870,(R Z2195 u59 59),(R Z2195 u59 59)⟩,Z2890⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1244 72),Z4726,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z7030 u6 6) u70 70),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u121 Z3142 121)⟩,⟨⟨Z726,Z4264,Z726,Z726⟩,⟨(R u30 Z1506 30),Z5144,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2523 121),(R (R Z7666 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3299⟩,⟨⟨(R u1 Z836 1),Z4462,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1813,Z5594,Z1813,Z1813⟩,Z2681,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z922 86),Z4502,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5716,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u118 (R u101 Z2734 101) 118)⟩,⟨⟨(R u72 Z385 72),Z3830,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1164,Z4634,Z1164,Z1164⟩,⟨Z2229,Z6802,Z2229,Z2229⟩,(R u57 Z2949 57)⟩,⟨⟨Z589,Z4154,Z589,Z589⟩,⟨(R u91 Z1380 91),Z5022,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z7197,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,(R Z3233 u59 59)⟩,⟨⟨Z768,Z4304,Z768,Z768⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2618 u59 59),Z3323⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3633,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z982 91),Z4534,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1998 101),Z5752,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u118 (R Z2800 u102 102) 118)⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1195,Z4668,Z1195,Z1195⟩,⟨Z2250,(R (R Z6915 u6 6) u70 70),Z2250,Z2250⟩,(R u121 Z2982 121)⟩,⟨⟨Z613,Z4188,Z613,Z613⟩,⟨(R u27 Z1404 27),Z5074,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,Z7302,Z2429,Z2429⟩,Z3266⟩,⟨⟨Z790,Z4398,Z790,Z790⟩,⟨Z1626,Z5346,Z1626,Z1626⟩,Z2650,Z3386⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z1019,Z4566,Z1019,Z1019⟩,⟨(R u110 Z2150 110),Z5820,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z2857⟩,⟨⟨Z497,Z4076,Z497,Z497⟩,⟨Z1232,Z4700,Z1232,Z1232⟩,⟨Z2266,(R (R Z6975 u6 6) u70 70),Z2266,Z2266⟩,Z3098⟩,⟨⟨Z670,Z4226,Z670,Z670⟩,⟨(R Z1473 u25 25),Z5116,(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨(R u110 Z2464 110),(R (R Z7542 u40 40) u104 104),(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3282⟩,⟨⟨(R u72 Z814 72),Z4436,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u34 Z1726 34),Z5409,(R u34 Z1726 34),(R u34 Z1726 34)⟩,Z2666,Z3443⟩⟩,⟨⟨⟨Z187,Z3775,Z187,Z187⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4598,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨Z2203,(R (R Z6715 u6 6) u70 70),Z2203,Z2203⟩,(R u118 Z2898 118)⟩,⟨⟨(R u91 Z541 91),Z4110,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z4908,Z1307,Z1307⟩,⟨(R u101 Z2320 101),Z7051,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z733,Z4272,Z733,Z733⟩,⟨(R u30 Z1513 30),Z5154,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2541,(R (R Z7771 u40 40) u104 104),Z2541,Z2541⟩,Z3303⟩,⟨⟨(R u65 Z868 65),Z4470,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,Z2685,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z905 u22 22),Z4480,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1827,Z5648,Z1827,Z1827⟩,Z2690⟩,⟨⟨Z300,Z3792,Z300,Z300⟩,⟨Z1094,Z4608,Z1094,Z1094⟩,⟨(R Z2217 u123 123),Z6744,(R Z2217 u123 123),(R Z2217 u123 123)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z555 91),Z4122,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1347,Z4980,Z1347,Z1347⟩,⟨(R u110 Z2361 110),(R (R Z7110 u40 40) u104 104),(R u110 Z2361 110),(R u110 Z2361 110)⟩,(R u110 Z3187 110)⟩,⟨⟨Z752,Z4282,Z752,Z752⟩,⟨(R u27 Z1554 27),Z5171,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u118 Z2568 118),(R (R Z7799 u40 40) u104 104),(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,Z4512,Z929,Z929⟩,⟨(R u101 Z1896 101),Z5734,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2745 101)⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u104 104),Z3859,(R (R u72 (R Z402 u70 70) 72) u104 104),(R (R u72 (R Z402 u70 70) 72) u104 104)⟩,⟨Z1181,Z4644,Z1181,Z1181⟩,⟨Z2235,(R (R Z6856 u40 40) u104 104),Z2235,Z2235⟩,(R u57 Z2954 57)⟩,⟨⟨Z598,Z4166,Z598,Z598⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5033,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2401,Z7211,Z2401,Z2401⟩,Z3246⟩,⟨⟨Z774,Z4370,Z774,Z774⟩,⟨(R u91 Z1592 91),Z5204,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2630,Z3337⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z999,Z4544,Z999,Z999⟩,⟨(R u121 Z2093 121),Z5773,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2824⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨Z1201,Z4678,Z1201,Z1201⟩,⟨Z2255,(R (R Z6931 u6 6) u70 70),Z2255,Z2255⟩,(R Z3074 u59 59)⟩,⟨⟨Z621,Z4204,Z621,Z621⟩,⟨(R u91 Z1425 91),Z5086,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,(R (R Z7373 u40 40) u104 104),Z2434,Z2434⟩,Z3271⟩,⟨⟨Z800,Z4412,Z800,Z800⟩,⟨(R Z1653 u94 94),Z5372,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2655,Z3415⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3732,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1030,Z4576,Z1030,Z1030⟩,⟨(R Z2167 u98 98),Z5852,(R Z2167 u98 98),(R Z2167 u98 98)⟩,Z2868⟩,⟨⟨Z507,Z4086,Z507,Z507⟩,⟨(R u72 Z1237 72),Z4712,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2272,(R (R Z7007 u6 6) u70 70),Z2272,Z2272⟩,(R Z3103 u123 123)⟩,⟨⟨(R u30 Z683 30),Z4238,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5128,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u110 Z2473 110),Z7614,(R u110 Z2473 110),(R u110 Z2473 110)⟩,Z3292⟩,⟨⟨Z819,Z4448,Z819,Z819⟩,⟨(R (R Z1786 u33 33) u39 39),Z5525,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2674,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z910 86),Z4488,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u34 Z1834 34),Z5655,(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2694⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3818,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R u86 (R Z1142 u70 70) 86) u94 94),Z4616,(R (R u86 (R Z1142 u70 70) 86) u94 94),(R (R u86 (R Z1142 u70 70) 86) u94 94)⟩,⟨(R Z2222 u123 123),Z6757,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,⟨(R (R Z1355 u89 89) u94 94),Z5008,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u110 Z2368 110),(R (R Z7148 u40 40) u104 104),(R u110 Z2368 110),(R u110 Z2368 110)⟩,(R u118 (R u110 Z3198 110) 118)⟩,⟨⟨Z757,Z4290,Z757,Z757⟩,⟨(R u27 Z1564 27),Z5179,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u118 Z2580 118),(R (R Z7817 u40 40) u104 104),(R u118 Z2580 118),(R u118 Z2580 118)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3601,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z5739,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u118 Z2784 118)⟩,⟨⟨Z406,Z3863,Z406,Z406⟩,⟨Z1186,Z4654,Z1186,Z1186⟩,⟨Z2239,(R (R Z6884 u6 6) u70 70),Z2239,Z2239⟩,(R u121 Z2975 121)⟩,⟨⟨Z605,Z4174,Z605,Z605⟩,⟨(R u27 Z1397 27),Z5059,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,Z7263,Z2411,Z2411⟩,(R Z3258 u123 123)⟩,⟨⟨Z778,Z4380,Z778,Z778⟩,⟨Z1603,Z5264,Z1603,Z1603⟩,(R Z2642 u123 123),Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4552,Z1005,Z1005⟩,⟨Z2112,Z5780,Z2112,Z2112⟩,Z2839⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,⟨Z1219,Z4686,Z1219,Z1219⟩,⟨Z2259,(R (R Z6939 u6 6) u70 70),Z2259,Z2259⟩,Z3089⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4212,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1429 91),Z5109,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R (R Z7426 u40 40) u104 104),Z2445,Z2445⟩,Z3275⟩,⟨⟨(R u72 Z805 72),Z4422,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1657,Z5379,Z1657,Z1657⟩,Z2659,Z3432⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3754,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1036,Z4584,Z1036,Z1036⟩,⟨(R Z2191 u59 59),Z5859,(R Z2191 u59 59),(R Z2191 u59 59)⟩,(R u118 Z2886 118)⟩,⟨⟨Z511,Z4094,Z511,Z511⟩,⟨(R u86 (R u72 Z1241 72) 86),Z4720,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R (R (R (R Z7014 u6 6) u40 40) u70 70) u104 104),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u110 Z710 110),Z4250,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u30 Z1501 30),Z5137,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2486 u104 104),(R (R Z7662 u40 40) u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3296⟩,⟨⟨(R u72 Z823 72),Z4456,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1797,Z5583,Z1797,Z1797⟩,Z2678,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z918,Z4496,Z918,Z918⟩,⟨Z1854,Z5691,Z1854,Z1854⟩,Z2699⟩,⟨⟨(R u72 Z336 72),Z3824,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1155,Z4626,Z1155,Z1155⟩,⟨Z2226,Z6775,Z2226,Z2226⟩,Z2946⟩,⟨⟨Z580,Z4148,Z580,Z580⟩,⟨(R u27 Z1365 27),Z5014,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z7184,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,Z3220⟩,⟨⟨Z761,Z4298,Z761,Z761⟩,⟨(R u27 Z1571 27),Z5187,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2600,Z3316⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4528,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1995 101),Z5749,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u118 (R u86 Z2792 86) 118)⟩,⟨⟨(R u1 Z424 1),Z3874,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1190,Z4662,Z1190,Z1190⟩,⟨Z2243,(R (R Z6902 u6 6) u70 70),Z2243,Z2243⟩,(R u121 Z2979 121)⟩,⟨⟨Z609,Z4182,Z609,Z609⟩,⟨(R u27 Z1401 27),Z5067,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,Z7285,Z2421,Z2421⟩,(R Z3263 u123 123)⟩,⟨⟨Z784,Z4392,Z784,Z784⟩,⟨(R u30 Z1620 30),Z5296,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2647,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1014,Z4560,Z1014,Z1014⟩,⟨(R Z2140 u46 46),Z5793,(R Z2140 u46 46),(R Z2140 u46 46)⟩,Z2854⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,⟨(R (R Z1225 u8 8) u22 22),Z4694,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2263,(R (R (R (R Z6963 u6 6) u40 40) u70 70) u104 104),Z2263,Z2263⟩,Z3094⟩,⟨⟨Z666,Z4220,Z666,Z666⟩,⟨(R u30 Z1449 30),Z5113,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2460 u40 40),(R (R Z7467 u40 40) u104 104),(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3279⟩,⟨⟨(R u72 Z811 72),Z4430,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5404,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2663,Z3437⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3760,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1041,Z4592,Z1041,Z1041⟩,⟨Z2197,Z5871,Z2197,Z2197⟩,Z2892⟩,⟨⟨(R u27 Z528 27),Z4102,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1245,Z4728,Z1245,Z1245⟩,⟨(R u101 Z2313 101),Z7037,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z727,Z4266,Z727,Z727⟩,⟨(R u30 Z1507 30),Z5146,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2525 121),Z7669,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3300⟩,⟨⟨(R u65 Z859 65),Z4464,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1814,Z5596,Z1814,Z1814⟩,Z2682,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4504,Z924,Z924⟩,⟨(R (R Z1867 u98 98) u104 104),Z5721,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u118 (R u101 Z2736 101) 118)⟩,⟨⟨(R u72 Z387 72),Z3833,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1170,Z4636,Z1170,Z1170⟩,⟨Z2230,(R (R Z6810 u40 40) u104 104),Z2230,Z2230⟩,(R u57 Z2950 57)⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,⟨(R u91 Z1381 91),Z5025,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z7198,Z2382,Z2382⟩,(R Z3234 u59 59)⟩,⟨⟨Z770,Z4306,Z770,Z770⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2619 u59 59),Z3326⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3635,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨(R u101 Z1999 101),Z5757,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2806⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1196,Z4670,Z1196,Z1196⟩,⟨Z2251,(R (R Z6916 u6 6) u70 70),Z2251,Z2251⟩,Z2998⟩,⟨⟨Z614,Z4190,Z614,Z614⟩,⟨(R u91 Z1421 91),Z5078,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,Z7303,Z2430,Z2430⟩,Z3267⟩,⟨⟨Z793,Z4400,Z793,Z793⟩,⟨Z1631,Z5348,Z1631,Z1631⟩,Z2651,Z3388⟩⟩,⟨⟨⟨Z161,Z3721,Z161,Z161⟩,⟨Z1021,Z4568,Z1021,Z1021⟩,⟨(R u110 Z2155 110),Z5847,(R u110 Z2155 110),(R u110 Z2155 110)⟩,Z2858⟩,⟨⟨Z498,Z4078,Z498,Z498⟩,⟨(R u72 Z1233 72),Z4702,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2267,(R (R Z6977 u6 6) u70 70),Z2267,Z2267⟩,(R Z3099 u123 123)⟩,⟨⟨Z671,Z4228,Z671,Z671⟩,⟨Z1488,Z5117,Z1488,Z1488⟩,⟨(R u110 Z2465 110),Z7550,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3283⟩,⟨⟨Z815,Z4438,Z815,Z815⟩,⟨(R u38 (R u34 Z1729 34) 38),Z5412,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,Z2667,Z3445⟩⟩,⟨⟨⟨Z191,Z3776,Z191,Z191⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4600,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨Z2205,(R (R (R (R Z6723 u6 6) u40 40) u70 70) u104 104),Z2205,Z2205⟩,(R u118 Z2900 118)⟩,⟨⟨(R u91 Z544 91),Z4112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1318 30),Z4912,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u101 Z2322 101),(R (R Z7060 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155⟩,⟨⟨Z737,Z4274,Z737,Z737⟩,⟨(R u30 Z1516 30),Z5155,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u34 Z2551 34),(R (R Z7772 u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3304⟩,⟨⟨(R u65 Z875 65),Z4472,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u34 Z1820 34),Z5604,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2686,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z906 u22 22),Z4482,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1828,Z5649,Z1828,Z1828⟩,Z2691⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨(R u118 (R u86 Z1125 86) 118),Z4610,(R u118 (R u86 Z1125 86) 118),(R u118 (R u86 Z1125 86) 118)⟩,⟨(R Z2219 u123 123),Z6748,(R Z2219 u123 123),(R Z2219 u123 123)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z557 91),Z4126,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1348,Z4987,Z1348,Z1348⟩,⟨(R u110 Z2362 110),(R (R Z7137 u40 40) u104 104),(R u110 Z2362 110),(R u110 Z2362 110)⟩,(R u118 (R u110 Z3192 110) 118)⟩,⟨⟨Z753,Z4284,Z753,Z753⟩,⟨(R u27 Z1558 27),Z5175,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,(R (R Z7808 u40 40) u104 104),Z2571,Z2571⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,Z4514,Z933,Z933⟩,⟨(R u101 Z1897 101),Z5735,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u101 Z2746 101)⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u104 104),Z3860,(R (R u72 (R Z403 u70 70) 72) u104 104),(R (R u72 (R Z403 u70 70) 72) u104 104)⟩,⟨Z1182,Z4646,Z1182,Z1182⟩,⟨Z2236,(R (R Z6859 u40 40) u104 104),Z2236,Z2236⟩,(R u57 Z2956 57)⟩,⟨⟨Z600,Z4168,Z600,Z600⟩,⟨Z1394,Z5039,Z1394,Z1394⟩,⟨(R (R Z2403 u39 39) u45 45),Z7213,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3247⟩,⟨⟨Z775,Z4372,Z775,Z775⟩,⟨(R u91 Z1596 91),Z5207,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2632,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,Z4546,Z1001,Z1001⟩,⟨(R u121 Z2100 121),Z5774,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2829 u39 39) u53 53)⟩,⟨⟨Z472,Z3891,Z472,Z472⟩,⟨Z1206,Z4680,Z1206,Z1206⟩,⟨Z2256,(R (R Z6934 u6 6) u70 70),Z2256,Z2256⟩,(R Z3075 u59 59)⟩,⟨⟨(R Z639 u5 5),Z4206,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1426 91),Z5087,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R (R Z7376 u40 40) u104 104),Z2435,Z2435⟩,Z3272⟩,⟨⟨(R Z801 u8 8),Z4414,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1654 u94 94),Z5376,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2656,Z3417⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3750,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1031,Z4578,Z1031,Z1031⟩,⟨Z2170,Z5853,Z2170,Z2170⟩,Z2877⟩,⟨⟨Z508,Z4088,Z508,Z508⟩,⟨(R u86 Z1238 86),Z4714,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2273,(R (R (R (R Z7009 u6 6) u40 40) u70 70) u104 104),Z2273,Z2273⟩,Z3105⟩,⟨⟨Z698,Z4242,Z698,Z698⟩,⟨(R (R Z1496 u89 89) u94 94),Z5132,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u110 Z2474 110),(R (R Z7652 u40 40) u104 104),(R u110 Z2474 110),(R u110 Z2474 110)⟩,Z3293⟩,⟨⟨(R u72 Z820 72),Z4450,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5528,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2675,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3545,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z911,Z4490,Z911,Z911⟩,⟨Z1838,Z5656,Z1838,Z1838⟩,Z2695⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3820,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1148,Z4618,Z1148,Z1148⟩,⟨Z2223,Z6759,Z2223,Z2223⟩,(R u121 Z2940 121)⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,⟨(R (R Z1356 u89 89) u94 94),Z5010,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u110 Z2371 110),(R (R Z7151 u40 40) u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,(R u118 (R u110 Z3201 110) 118)⟩,⟨⟨Z758,Z4292,Z758,Z758⟩,⟨(R u27 Z1565 27),Z5180,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u118 Z2585 118),Z7823,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4522,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),Z5742,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u118 (R u86 Z2786 86) 118)⟩,⟨⟨(R u1 Z408 1),Z3864,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨Z2240,(R (R Z6889 u6 6) u70 70),Z2240,Z2240⟩,(R u121 Z2976 121)⟩,⟨⟨Z606,Z4176,Z606,Z606⟩,⟨(R u27 Z1398 27),Z5060,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R (R Z7267 u40 40) u104 104),Z2414,Z2414⟩,(R Z3259 u123 123)⟩,⟨⟨Z780,Z4384,Z780,Z780⟩,⟨Z1606,Z5265,Z1606,Z1606⟩,(R Z2644 u123 123),Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,Z4554,Z1008,Z1008⟩,⟨Z2117,Z5783,Z2117,Z2117⟩,Z2841⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,⟨(R (R Z1222 u8 8) u22 22),Z4688,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2260,(R (R Z6942 u6 6) u70 70),Z2260,Z2260⟩,Z3090⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4214,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1430 91),Z5110,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2454,Z7457,Z2454,Z2454⟩,Z3276⟩,⟨⟨Z806,Z4424,Z806,Z806⟩,⟨(R Z1658 u94 94),Z5401,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2660,Z3433⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,⟨Z1037,Z4586,Z1037,Z1037⟩,⟨(R Z2193 u59 59),Z5863,(R Z2193 u59 59),(R Z2193 u59 59)⟩,(R u118 Z2887 118)⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R u86 Z1242 86),Z4722,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R (R (R Z7015 u6 6) u40 40) u70 70) u104 104),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4258,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u30 Z1503 30),Z5139,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u57 Z2490 57),(R (R Z7663 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3297⟩,⟨⟨Z826,Z4458,Z826,Z826⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,Z2679,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z920 86),Z4498,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1864,Z5703,Z1864,Z1864⟩,(R u118 (R u101 Z2729 101) 118)⟩,⟨⟨Z352,Z3825,Z352,Z352⟩,⟨Z1158,Z4628,Z1158,Z1158⟩,⟨Z2227,Z6797,Z2227,Z2227⟩,(R u57 Z2947 57)⟩,⟨⟨Z583,Z4150,Z583,Z583⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5018,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z7186,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,Z3221⟩,⟨⟨Z764,Z4300,Z764,Z764⟩,⟨(R u27 Z1572 27),Z5188,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2606,Z3319⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3620,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z977 91),Z4530,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1996 101),Z5750,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u118 (R u86 Z2794 86) 118)⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z4664,Z1193,Z1193⟩,⟨Z2245,(R (R (R (R Z6909 u6 6) u40 40) u70 70) u104 104),Z2245,Z2245⟩,(R u121 Z2980 121)⟩,⟨⟨Z611,Z4184,Z611,Z611⟩,⟨(R u27 Z1402 27),Z5069,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,Z7295,Z2424,Z2424⟩,Z3264⟩,⟨⟨Z787,Z4394,Z787,Z787⟩,⟨(R u30 Z1621 30),Z5297,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2648,Z3384⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1015,Z4562,Z1015,Z1015⟩,⟨(R u110 Z2144 110),Z5799,(R u110 Z2144 110),(R u110 Z2144 110)⟩,Z2855⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,⟨(R (R Z1227 u8 8) u22 22),Z4696,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2264,(R (R Z6970 u6 6) u70 70),Z2264,Z2264⟩,Z3095⟩,⟨⟨Z668,Z4222,Z668,Z668⟩,⟨(R u30 Z1455 30),Z5114,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2461 u40 40) u46 46),Z7470,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,Z3280⟩,⟨⟨(R u72 Z812 72),Z4432,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5405,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,Z2664,Z3439⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3762,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1042,Z4594,Z1042,Z1042⟩,⟨Z2198,Z5872,Z2198,Z2198⟩,Z2894⟩,⟨⟨(R u27 Z529 27),Z4106,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u72 Z1246 72),Z4730,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u101 Z2316 101),Z7038,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z728,Z4268,Z728,Z728⟩,⟨(R u30 Z1510 30),Z5147,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 Z2529 121),Z7683,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3301⟩,⟨⟨(R u65 Z862 65),Z4466,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1815,Z5599,Z1815,Z1815⟩,Z2683,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z926 86),Z4506,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5723,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u72 Z396 72),Z3835,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1172,Z4638,Z1172,Z1172⟩,⟨Z2231,(R (R Z6848 u40 40) u104 104),Z2231,Z2231⟩,(R u57 Z2951 57)⟩,⟨⟨Z591,Z4158,Z591,Z591⟩,⟨(R u91 Z1387 91),Z5026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,Z7203,Z2388,Z2388⟩,Z3239⟩,⟨⟨Z771,Z4308,Z771,Z771⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2621,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z4538,Z989,Z989⟩,⟨(R u101 Z2000 101),Z5761,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2811⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1197,Z4672,Z1197,Z1197⟩,⟨Z2252,(R (R Z6920 u6 6) u70 70),Z2252,Z2252⟩,Z3052⟩,⟨⟨Z616,Z4192,Z616,Z616⟩,⟨(R u91 Z1422 91),Z5082,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,(R (R Z7324 u40 40) u104 104),Z2431,Z2431⟩,Z3268⟩,⟨⟨Z796,Z4402,Z796,Z796⟩,⟨Z1642,Z5366,Z1642,Z1642⟩,Z2652,Z3390⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3722,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1022,Z4570,Z1022,Z1022⟩,⟨(R u110 Z2156 110),Z5849,(R u110 Z2156 110),(R u110 Z2156 110)⟩,Z2859⟩,⟨⟨Z501,Z4080,Z501,Z501⟩,⟨Z1234,Z4704,Z1234,Z1234⟩,⟨Z2268,(R (R Z6978 u6 6) u70 70),Z2268,Z2268⟩,(R Z3100 u123 123)⟩,⟨⟨Z672,Z4230,Z672,Z672⟩,⟨Z1489,Z5120,Z1489,Z1489⟩,⟨Z2467,Z7559,Z2467,Z2467⟩,Z3284⟩,⟨⟨Z816,Z4442,Z816,Z816⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5415,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,Z2670,Z3446⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3784,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4602,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2207,(R (R Z6727 u6 6) u70 70),Z2207,Z2207⟩,Z2903⟩,⟨⟨(R u91 Z548 91),Z4114,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1324 30),Z4917,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u110 Z2356 110),Z7067,(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3158⟩,⟨⟨Z739,Z4276,Z739,Z739⟩,⟨(R u30 Z1519 30),Z5159,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u34 Z2557 34),(R (R Z7775 u40 40) u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3305⟩,⟨⟨Z883,Z4474,Z883,Z883⟩,⟨(R u34 Z1821 34),Z5615,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2687,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z908 u22 22),Z4484,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u34 Z1832 34),Z5653,(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z2692⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3799,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u118 (R u86 Z1128 86) 118),Z4612,(R u118 (R u86 Z1128 86) 118),(R u118 (R u86 Z1128 86) 118)⟩,⟨(R Z2220 u123 123),Z6750,(R Z2220 u123 123),(R Z2220 u123 123)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z558 91),Z4134,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1353,Z4991,Z1353,Z1353⟩,⟨(R u110 Z2365 110),Z7141,(R u110 Z2365 110),(R u110 Z2365 110)⟩,(R u118 Z3195 118)⟩,⟨⟨Z754,Z4286,Z754,Z754⟩,⟨(R u27 Z1559 27),Z5176,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u118 Z2574 118),(R (R Z7810 u40 40) u104 104),(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨(R u101 Z1898 101),Z5736,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u118 Z2781 118)⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3861,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1183,Z4650,Z1183,Z1183⟩,⟨Z2237,(R (R Z6861 u40 40) u104 104),Z2237,Z2237⟩,(R u121 Z2973 121)⟩,⟨⟨Z602,Z4170,Z602,Z602⟩,⟨(R u27 Z1395 27),Z5041,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7236,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3251⟩,⟨⟨Z776,Z4374,Z776,Z776⟩,⟨(R u91 Z1597 91),Z5224,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2639,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1002,Z4548,Z1002,Z1002⟩,⟨(R u121 Z2102 121),Z5776,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2830 u39 39) u53 53)⟩,⟨⟨Z475,Z4050,Z475,Z475⟩,⟨Z1208,Z4682,Z1208,Z1208⟩,⟨Z2257,(R (R Z6937 u6 6) u70 70),Z2257,Z2257⟩,(R Z3076 u59 59)⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4208,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1427 91),Z5106,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2441,Z7379,Z2441,Z2441⟩,Z3273⟩,⟨⟨(R Z802 u8 8),Z4416,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1655 u94 94),Z5377,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2657,Z3418⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3752,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1033,Z4580,Z1033,Z1033⟩,⟨Z2175,Z5854,Z2175,Z2175⟩,(R Z2881 u54 54)⟩,⟨⟨Z509,Z4090,Z509,Z509⟩,⟨(R u86 (R u72 Z1239 72) 86),Z4716,(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨Z2274,(R (R (R (R Z7011 u6 6) u40 40) u70 70) u104 104),Z2274,Z2274⟩,(R u57 Z3106 57)⟩,⟨⟨(R u110 Z701 110),Z4246,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R (R Z1498 u89 89) u94 94),Z5134,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u110 Z2477 110),Z7656,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3294⟩,⟨⟨(R u72 Z821 72),Z4452,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5533,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2676,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z914 86),Z4492,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1852,Z5659,Z1852,Z1852⟩,Z2696⟩,⟨⟨(R u72 Z334 72),Z3821,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1151,Z4620,Z1151,Z1151⟩,⟨Z2224,Z6760,Z2224,Z2224⟩,(R u121 Z2942 121)⟩,⟨⟨Z576,Z4144,Z576,Z576⟩,⟨(R Z1357 u89 89),Z5011,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u110 Z2374 110),Z7173,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3211⟩,⟨⟨Z759,Z4294,Z759,Z759⟩,⟨(R u27 Z1566 27),Z5181,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2591 u98 98),Z7828,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3314⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R u91 Z967 91),Z4524,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z5747,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u118 (R u86 Z2788 86) 118)⟩,⟨⟨(R u1 Z411 1),Z3866,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1188,Z4658,Z1188,Z1188⟩,⟨Z2241,(R (R (R (R Z6893 u6 6) u40 40) u70 70) u104 104),Z2241,Z2241⟩,(R u121 Z2977 121)⟩,⟨⟨Z607,Z4178,Z607,Z607⟩,⟨(R u27 Z1399 27),Z5065,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z7276,Z2415,Z2415⟩,(R Z3260 u123 123)⟩,⟨⟨Z781,Z4386,Z781,Z781⟩,⟨(R u30 Z1608 30),Z5276,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R Z2645 u123 123),Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1011,Z4556,Z1011,Z1011⟩,⟨(R u34 Z2132 34),Z5785,(R u34 Z2132 34),(R u34 Z2132 34)⟩,Z2850⟩,⟨⟨Z482,Z4060,Z482,Z482⟩,⟨(R Z1223 u22 22),Z4690,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2261,(R (R Z6944 u6 6) u70 70),Z2261,Z2261⟩,Z3092⟩,⟨⟨Z647,Z4216,Z647,Z647⟩,⟨Z1446,Z5111,Z1446,Z1446⟩,⟨(R (R Z2456 u40 40) u46 46),(R (R Z7463 u40 40) u104 104),(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,Z3277⟩,⟨⟨(R u72 Z808 72),Z4426,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5402,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2661,Z3434⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3757,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1038,Z4588,Z1038,Z1038⟩,⟨(R Z2194 u59 59),Z5869,(R Z2194 u59 59),(R Z2194 u59 59)⟩,(R u118 Z2889 118)⟩,⟨⟨(R u27 Z518 27),Z4098,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u86 (R u72 Z1243 72) 86),Z4724,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z7017 u6 6) u70 70),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u121 Z3138 121)⟩,⟨⟨Z724,Z4262,Z724,Z724⟩,⟨(R u30 Z1504 30),Z5141,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u121 Z2516 121),(R (R Z7665 u40 40) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3298⟩,⟨⟨Z830,Z4460,Z830,Z830⟩,⟨Z1812,Z5591,Z1812,Z1812⟩,Z2680,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z921 86),Z4500,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5713,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,(R u118 (R u101 Z2732 101) 118)⟩,⟨⟨(R u72 Z384 72),Z3829,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1161,Z4630,Z1161,Z1161⟩,⟨Z2228,Z6799,Z2228,Z2228⟩,(R u57 Z2948 57)⟩,⟨⟨Z588,Z4152,Z588,Z588⟩,⟨(R u91 Z1379 91),Z5021,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7190,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,(R Z3232 u59 59)⟩,⟨⟨Z765,Z4302,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5189,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2616 u59 59),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1997 101),Z5751,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u118 (R u86 Z2797 86) 118)⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1194,Z4666,Z1194,Z1194⟩,⟨Z2249,(R (R Z6912 u6 6) u70 70),Z2249,Z2249⟩,(R u121 Z2981 121)⟩,⟨⟨Z612,Z4186,Z612,Z612⟩,⟨(R u27 Z1403 27),Z5072,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R (R Z7299 u40 40) u104 104),Z2427,Z2427⟩,Z3265⟩,⟨⟨Z789,Z4396,Z789,Z789⟩,⟨(R u30 Z1622 30),Z5341,(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2649,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4564,Z1018,Z1018⟩,⟨Z2147,Z5811,Z2147,Z2147⟩,Z2856⟩,⟨⟨Z495,Z4074,Z495,Z495⟩,⟨(R u86 (R u72 Z1230 72) 86),Z4698,(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨Z2265,(R (R (R (R Z6974 u6 6) u40 40) u70 70) u104 104),Z2265,Z2265⟩,Z3096⟩,⟨⟨Z669,Z4224,Z669,Z669⟩,⟨(R u30 Z1456 30),Z5115,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u110 Z2462 110),Z7537,(R u110 Z2462 110),(R u110 Z2462 110)⟩,Z3281⟩,⟨⟨Z813,Z4434,Z813,Z813⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5408,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,Z2665,Z3441⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3763,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4596,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z2201,(R (R Z6714 u6 6) u70 70),Z2201,Z2201⟩,(R u118 Z2896 118)⟩,⟨⟨(R u27 Z531 27),Z4108,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1247 72),Z4732,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z2317 101),Z7049,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z731,Z4270,Z731,Z731⟩,⟨(R u30 Z1512 30),Z5151,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2537,(R (R Z7769 u40 40) u104 104),Z2537,Z2537⟩,Z3302⟩,⟨⟨(R u65 Z866 65),Z4468,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,Z5600,Z1817,Z1817⟩,Z2684,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z927 86),Z4508,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 Z1894 101),Z5724,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z3854,(R u72 (R Z400 u70 70) 72),(R u72 (R Z400 u70 70) 72)⟩,⟨Z1177,Z4640,Z1177,Z1177⟩,⟨Z2232,Z6851,Z2232,Z2232⟩,(R u57 Z2952 57)⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,⟨(R u91 Z1388 91),Z5028,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z7208,Z2389,Z2389⟩,Z3240⟩,⟨⟨Z772,Z4310,Z772,Z772⟩,⟨(R u91 Z1590 91),Z5194,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2623,Z3331⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z4540,Z992,Z992⟩,⟨(R Z2009 u104 104),Z5765,(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2813⟩,⟨⟨(R Z455 u89 89),Z3884,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1198,Z4674,Z1198,Z1198⟩,⟨Z2253,(R (R (R (R Z6924 u6 6) u40 40) u70 70) u104 104),Z2253,Z2253⟩,Z3069⟩,⟨⟨Z617,Z4198,Z617,Z617⟩,⟨(R u91 Z1423 91),Z5084,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,(R (R Z7335 u40 40) u104 104),Z2432,Z2432⟩,Z3269⟩,⟨⟨(R Z798 u8 8),Z4406,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1651,Z5369,Z1651,Z1651⟩,Z2653,Z3412⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3726,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1028,Z4572,Z1028,Z1028⟩,⟨Z2159,Z5850,Z2159,Z2159⟩,Z2864⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,⟨(R u72 Z1235 72),Z4706,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2269,(R (R Z6981 u6 6) u70 70),Z2269,Z2269⟩,(R Z3101 u123 123)⟩,⟨⟨(R u30 Z674 30),Z4232,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1493,Z5125,Z1493,Z1493⟩,⟨Z2468,(R (R Z7570 u40 40) u104 104),Z2468,Z2468⟩,Z3288⟩,⟨⟨(R u72 Z817 72),Z4444,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,Z2671,Z3447⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3786,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u86 Z1070 86),Z4604,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2211,Z6731,Z2211,Z2211⟩,(R Z2910 u104 104)⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1325 30),Z4930,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u110 Z2358 110),(R (R Z7074 u40 40) u104 104),(R u110 Z2358 110),(R u110 Z2358 110)⟩,(R (R Z3179 u46 46) u54 54)⟩,⟨⟨Z745,Z4278,Z745,Z745⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5163,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u34 Z2561 34),Z7780,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3306⟩,⟨⟨Z898,Z4476,Z898,Z898⟩,⟨(R u34 Z1822 34),Z5636,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2688,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25423 ok25423)
