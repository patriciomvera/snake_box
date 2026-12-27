import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s35683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881518900173848766) (lf 6936669407425293664276) (lf 57349)) (node (lf 11342766215) (lf 878304193998700596) (lf 11342766215) (lf 11342766215)) (node (lf 17114325167) (lf 9150620980841263448104) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 1044912086343319560) (lf 15504007331) (lf 15504007331))) (node (node (lf 10470137988) (lf 3277083) (lf 8560280132286187012132) (lf 10470137988)) (node (lf 97318390243469) (lf 136352529055856) (lf 97318390243469) (lf 97318390243469)) (node (lf 876621) (lf 1008911877164236864) (lf 876621) (lf 876621)) (node (lf 66527500509225) (lf 1062952873400696840) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14429708439) (lf 3244381) (lf 9445795923012080205892) (lf 14429708439)) (node (lf 33538661720085) (lf 7379481341585722294300) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416773) (lf 135801497583624) (lf 16443416773) (lf 16443416773)) (node (lf 1144045712696787118) (lf 6936714439023520940044) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 52228882915351) (lf 3277185) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325083) (lf 8264916051025648255006) (lf 12819325083) (lf 12819325083)) (node (lf 53332555767837) (lf 1062947927880466446) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 6493947546356924235790) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 70926889525345) (lf 8560081965106489327636) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 1116999922454822970) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1153027620231151792) (lf 864785693971841068) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132933) (lf 1152999578522468360) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 122889) (lf 3473717) (lf 8191237171017337569328) (lf 122889)) (node (lf 16040468655) (lf 9371702677753190219800) (lf 16040468655) (lf 16040468655)) (node (lf 5167947789) (lf 8486529204579442917448) (lf 5167947789) (lf 5167947789)) (node (lf 1117020816129196200) (lf 1062970465587003400) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 102815008776339) (lf 3424615) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857884217955877012) (lf 8486340029205837201436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 130853897093128) (lf 118211661586583) (lf 118211661586583)) (node (lf 958563) (lf 7231970430594467725324) (lf 958563) (lf 958563))) (node (node (lf 4362330137) (lf 878304192388087836) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311925) (lf 9298167906335885885470) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 806241101328810020) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 8560027918612425900046) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 141303956119745) (lf 8781650059574266019860) (lf 4630683653)) (node (lf 11745468579) (lf 109964249923656) (lf 11745468579) (lf 11745468579)) (node (lf 954873085387358340) (lf 1008900882047959084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616135) (lf 882790193923571720) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3440961) (lf 8781650074967428808752) (lf 1220629)) (node (lf 35737416622121) (lf 8486213928416270598172) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 1035951067114553440) (lf 16040714439) (lf 16040714439)) (node (lf 68726792478765) (lf 6493893502061884063756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51129237069837) (lf 3285391) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023591) (lf 9150539909450900865052) (lf 2023591) (lf 2023591)) (node (lf 14295834777) (lf 1112496869495832588) (lf 14295834777) (lf 14295834777)) (node (lf 1728691) (lf 8560181039900245147660) (lf 1728691) (lf 1728691))) (node (node (lf 1368227) (lf 1026927928028200990) (lf 1368227) (lf 1368227)) (node (lf 103916399599773) (lf 9297933724652820332584) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862875) (lf 882808893070671932) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658419772) (lf 8560136005003482988558) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355835527) (lf 3260685) (lf 6936768495413189017636) (lf 13355835527)) (node (lf 59926672416781) (lf 1135024766928781398) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 7084387492795500675124) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 1071946878649925640) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 3195211) (lf 8560181070686570725444) (lf 117110136348821)) (node (lf 97318524526761) (lf 9297915703657241051164) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 1144050653250650224) (lf 14698569875) (lf 14698569875)) (node (lf 1135037413930598572) (lf 8559955859918876213260) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 121506572230797) (lf 3187075) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 9371972895929856196636) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 1112470481350590478) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8781713105571002810380) (lf 16712114357) (lf 16712114357))) (node (node (lf 125905424130181) (lf 878307491996762156) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298023808193998979228) (lf 8486403086197690269736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338141) (lf 1153042462899437660) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345000124) (lf 9445624756539425865742) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155655) (lf 70927023841393) (lf 6493992585651732906004) (lf 155655)) (node (lf 11745419399) (lf 1026927929504596020) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 9150368781461153497132) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930430971973) (lf 666610811518697480) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1171471) (lf 3227941) (lf 8781650068370359042084) (lf 1171471)) (node (lf 130304007577741) (lf 139651063988336) (lf 130304007577741) (lf 130304007577741)) (node (lf 876611) (lf 1026926275673751616) (lf 876611) (lf 876611)) (node (lf 128108608659657) (lf 990899676335603720) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893333) (lf 3162463) (lf 8707908158857985982556) (lf 10268893333)) (node (lf 103916265447589) (lf 8486285986010308657180) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 120952453488648) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084202605) (lf 8560027917512914272268) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 105014032031887) (lf 878297595049787416) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 783713204097630238) (lf 35738222026805) (lf 35738222026805)) (node (lf 105180088500219139439820828) (lf 806241100255068180) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 13872496543863466164280) (lf 8117261024846317568014) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 70926621089857) (lf 7231970434992514236436) (lf 1597587)) (node (lf 128104447402149) (lf 954870336271843392) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 9371846803936382615596) (lf 581699) (lf 581699)) (node (lf 134706081079493) (lf 846758097832804360) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 3288440841) (lf 3408183) (lf 9445615768031868780592) (lf 3288440841)) (node (lf 131404458762415) (lf 1026904285441196056) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 1035937872975020104) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1062971565098647560) (lf 16040960235) (lf 16040960235))) (node (node (lf 981886983952629915) (lf 3309929) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 9371783744745506291740) (lf 1515699) (lf 1515699)) (node (lf 16711868629) (lf 806222408020246540) (lf 16711868629) (lf 16711868629)) (node (lf 2007267) (lf 8560136003903971360780) (lf 2007267) (lf 2007267))) (node (node (lf 6510092319) (lf 1008913529384468508) (lf 6510092319) (lf 6510092319)) (node (lf 68723570810925) (lf 1035914783230836766) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135028616763703452) (lf 1071955128611618852) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816747) (lf 7231916388498450808846) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 1157564758855778496) (lf 6936768489915630878746) (lf 13221601413)) (node (lf 15772115107) (lf 1144024264971190283) (lf 15772115107) (lf 15772115107)) (node (lf 1630279) (lf 9298185928430976794668) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1044919782924828680) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801187861) (lf 3195205) (lf 9445777897618454413360) (lf 46732801187861)) (node (lf 62126769446959) (lf 9371657643955939688476) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714383) (lf 1144037459111051360) (lf 16040714383) (lf 16040714383)) (node (lf 68726792429613) (lf 8117206980551277395980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (node (lf 4362543157) (lf 9150548916650155622428) (lf 4362543157) (lf 4362543157)) (node (lf 16711950489) (lf 1112510063635562508) (lf 16711950489) (lf 16711950489)) (node (lf 8121131109) (lf 8191345237617185357836) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528357437477) (lf 878296496611885096) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 8412526037910170271784) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862863) (lf 999906881429028932) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180253) (lf 7305793436785970806798) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2751668233) (lf 3211535) (lf 8560081973902582349860) (lf 2751668233)) (node (lf 59927477723149) (lf 1117015865977405536) (lf 59927477723149) (lf 59927477723149)) (node (lf 1477237857281671176) (lf 9371846808334429126708) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66527500755017) (lf 891809487940616200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230218758660702340) (lf 3342667) (lf 8191345268403510935620) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 6862963500321660567580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308438262509879364) (lf 98415686025224) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826572574823) (lf 6051225687487578062860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 121508719730837) (lf 3416479) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711688377) (lf 1116978477548830748) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 1112485874513608718) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 6051198666989325418510) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641602578041397330052) (lf 1116999921515298860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 8265096200508301541416) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 1112519965414375528) (lf 15101321437) (lf 15101321437)) (node (lf 2089087) (lf 8781641049076476379150) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 70927023808609) (lf 8560027921910960783380) (lf 286739)) (node (lf 1384489) (lf 1135014320561684532) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 7084387488397454164012) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598382910851810972958756) (lf 846754799297871880) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 95668115988614) (lf 3408169) (lf 8117414165925346115632) (lf 95668115988614)) (node (lf 130304812884109) (lf 6198808653873847435288) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 1144019866925006912) (lf 1794255) (lf 1794255)) (node (lf 128108608430249) (lf 1071964470836232200) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 32437673631771) (lf 3318163) (lf 9445777922907221852254) (lf 32437673631771)) (node (lf 103915996881045) (lf 6862999529118679597084) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 122052099334152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926084202545) (lf 7231916387398939181068) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122608365592719) (lf 1035935126880305176) (lf 122608365592719) (lf 122608365592719)) (node (lf 33539064504365) (lf 9298023791147809767454) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121531399715324264476) (lf 1112510064172433428) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17249018089) (lf 8781343811501069385742) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 872488965) (lf 141304359002361) (lf 8191237155624174780436) (lf 872488965)) (node (lf 128105521160357) (lf 1035935129564659776) (lf 128105521160357) (lf 128105521160357)) (node (lf 1859779) (lf 9150539918246993887276) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229124) (lf 999880487445102600) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812111379) (lf 3359035) (lf 9445624775231123537968) (lf 1812111379)) (node (lf 16040583343) (lf 1143997876692451352) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1144024264971518024) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 1071984262045827080) (lf 16040943843) (lf 16040943843))) (node (node (lf 1946378261) (lf 3244397) (lf 1946378261) (lf 1946378261)) (node (lf 2023609) (lf 8412616103305648078876) (lf 2023609) (lf 2023609)) (node (lf 15101255833) (lf 806229005090111500) (lf 15101255833) (lf 15101255833)) (node (lf 2023651) (lf 8117450174931155845132) (lf 2023651) (lf 2023651))) (node (node (lf 794653) (lf 107212853608476) (lf 794653) (lf 794653)) (node (lf 95509714830349899516968988) (lf 9372080983420424912926) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701911) (lf 891811144321777712) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 8560081961807954444302) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7231970438291049119770) (lf 1105927)) (node (lf 128655344107682) (lf 1035944475614822484) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217785703672605851654) (lf 1116987273641852972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 792723697592205320) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371454885892) (lf 3342661) (lf 8117450201319434911804) (lf 83418980840616371454885892)) (node (lf 62125695672361) (lf 7084306414808068325404) (lf 62125695672361) (lf 62125695672361)) (node (lf 1687752) (lf 9150621013826612281444) (lf 1687752) (lf 1687752)) (node (lf 110016824881924623630434348) (lf 8781289767206029213708) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 33537050976269) (lf 3539315) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543145) (lf 1008892085954936860) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 1112516660705427468) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389566549) (lf 9445723834631716569100) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274414894044026257412) (lf 1008913530189774888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 9297996775047603634216) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 1112519962998456388) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 8707745986390446866446) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 79791760605869319544422404) (lf 3227925) (lf 8560136017098110894116) (lf 79791760605869319544422404)) (node (lf 15906250925) (lf 125357412712548) (lf 15906250925) (lf 15906250925)) (node (lf 15638012103) (lf 1144013269855240244) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 1062946276330831880) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5838675991) (lf 3539285) (lf 9445723865418042146884) (lf 5838675991)) (node (lf 105564995944616) (lf 8264916049926136627228) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832804051) (lf 135799215603720) (lf 14832804051) (lf 14832804051)) (node (lf 110621361578709332567834702) (lf 7305604284502109274124) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 990895282651873428) (lf 3359103) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1531963) (lf 9372062967922403770396) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 990869989521514510) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 7305577264003856629774) (lf 991351) (lf 991351))) (node (node (lf 8412526040113556504708) (lf 878307492130979886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575611) (lf 9150593959243499175976) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 693631310173929480) (lf 1843421) (lf 1843421)) (node (lf 141304358985951) (lf 8781650056275731136526) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1106053) (lf 70927023611969) (lf 6936768486617095995412) (lf 1106053)) (node (lf 57727112224777) (lf 1008913531397734458) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 9150422824656682041388) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497681093) (lf 999877188910170120) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 927837191354310790) (lf 3440943) (lf 8781496952580097933360) (lf 927837191354310790)) (node (lf 91277957943850287122137102) (lf 9297861658262689251352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925339) (lf 9298113886230101524552) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 1062958370958917640) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87421711769747) (lf 3391845) (lf 87421711769747) (lf 87421711769747)) (node (lf 6936804533563976614036) (lf 7084387479601361141788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 127555362160648) (lf 14430134423) (lf 14430134423)) (node (lf 70926084153393) (lf 8560081960708442816524) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 999903581552459918) (lf 1144021517937393688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570860077) (lf 8412724190796216795166) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766869) (lf 882803943590625306) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 7231862345302922264590) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 141304358772929) (lf 8560280123490093989908) (lf 1409392645)) (node (lf 1044931881915957412) (lf 1144021520621748288) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 97926090784102505085681668) (lf 9150548925446248644652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1153002877057400840) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161191059) (lf 3522875) (lf 8781641067768174051376) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 7379409283991684235292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827023) (lf 1008922872280514644) (lf 1827023) (lf 1827023)) (node (lf 2056427) (lf 1153052355081388040) (lf 2056427) (lf 2056427))) (node (node (lf 15944730714125) (lf 3162479) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 9298059818845317169180) (lf 1564839) (lf 1564839)) (node (lf 15101239497) (lf 1112485874379390988) (lf 15101239497) (lf 15101239497)) (node (lf 2056403) (lf 8781532961585907662860) (lf 2056403) (lf 2056403))) (node (node (lf 1335331) (lf 878300893987373086) (lf 1335331) (lf 1335331)) (node (lf 139101174472891) (lf 8412490009113151242280) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 1112511165563125808) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889492573) (lf 7231970431693979353102) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 8560172040397571784730) (lf 4764917767)) (node (lf 26941055082509) (lf 1144030862041055243) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 9372062976718496792620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 990882084149297160) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3293511) (lf 8560181066288524214332) (lf 117110136283283)) (node (lf 4362477609) (lf 8412471988117571960860) (lf 4362477609) (lf 4362477609)) (node (lf 14430150867) (lf 1117019159479058534) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 6936642381429482881036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86322065875085) (lf 3424633) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639529) (lf 8486529180390187106332) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 1112519959240359948) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 9445732841830971326476) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229436579) (lf 1116999921246863400) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905906333) (lf 864783494948585512) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 1112516664597741638) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664395965) (lf 8191246159524894654478) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1155085) (lf 3408153) (lf 8560172045895129923620) (lf 1155085)) (node (lf 12684992653) (lf 126456924340326) (lf 12684992653) (lf 12684992653)) (node (lf 1908937) (lf 9150620990736868098106) (lf 1908937) (lf 1908937)) (node (lf 57731139051561) (lf 891816085010481160) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893319) (lf 3473751) (lf 8707908145663846449220) (lf 10268893319)) (node (lf 1532083) (lf 9150359765465805717532) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 135800021008392) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773452463) (lf 8707556834106585333772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (node (lf 12819341499) (lf 7084324430306089467934) (lf 12819341499) (lf 12819341499)) (node (lf 68725987057755) (lf 999897533097164814) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040055) (lf 8707529813608332689422) (lf 2040055) (lf 2040055))) (node (node (lf 6912548903) (lf 107214061568046) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 1026913081534218280) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 882782497342062600) (lf 1859683) (lf 1859683)) (node (lf 140204578824415) (lf 9445777878926756741134) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 7231817312605183361044) (lf 90117)) (node (lf 15503532199) (lf 878307492533633076) (lf 15503532199) (lf 15503532199)) (node (lf 17114325151) (lf 1116985074618597416) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 1062926485121237000) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11543879812) (lf 3326235) (lf 8707854084876131860516) (lf 11543879812)) (node (lf 130304007577765) (lf 138546787516427) (lf 130304007577765) (lf 130304007577765)) (node (lf 647235) (lf 9150593972437638709312) (lf 647235) (lf 647235)) (node (lf 108807456308923179341512744) (lf 1071960072789655560) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14429642887) (lf 3277149) (lf 9445804930211334963268) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 7822203199355556839452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 107764152565768) (lf 14295802005) (lf 14295802005)) (node (lf 1144045712428351662) (lf 7231862344203410636812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 52228882915343) (lf 3309953) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845856923) (lf 8412490003615593103390) (lf 16845856923) (lf 16845856923)) (node (lf 68725987057693) (lf 1112518859862933518) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515496) (lf 6936669404126758780942) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1335431) (lf 70926889525313) (lf 8707655917696434176020) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 1135014320964337722) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620231119024) (lf 7896107278036934131756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132901) (lf 693635708220506120) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288457225) (lf 3506485) (lf 8560172052492199690288) (lf 3288457225)) (node (lf 97318524477583) (lf 9297969744653746339864) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315628109) (lf 1026930673720262728) (lf 7315628109) (lf 7315628109)) (node (lf 1117020815994978472) (lf 1071977664975962120) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (node (lf 466983) (lf 837755300114546716) (lf 466983) (lf 466983)) (node (lf 9076798001593970114710) (lf 135805658841096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 7305757406889440149516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509813785) (lf 878307490923020316) (lf 6509813785) (lf 6509813785)) (node (lf 35738221912093) (lf 9371954882630858309662) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520916) (lf 882803944261713956) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599019) (lf 8707601871202370748430) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 1157564759124410592) (lf 9445732846229017837588) (lf 4630814725)) (node (lf 12550791341) (lf 1117002671837872200) (lf 12550791341) (lf 12550791341)) (node (lf 1026930679425286276) (lf 9298167914032467279916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808365639) (lf 891797393312530440) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 29139004497941) (lf 3522881) (lf 9445732861622180626480) (lf 29139004497941)) (node (lf 3288719401) (lf 711654510547943452) (lf 3288719401) (lf 3288719401)) (node (lf 13893165199) (lf 9371981940512506298464) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930661) (lf 6936615359831718608908) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51131384569883) (lf 3309935) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023575) (lf 9298113862040845713436) (lf 2023575) (lf 2023575)) (node (lf 16711852185) (lf 891811141905858572) (lf 16711852185) (lf 16711852185)) (node (lf 9224480056518695862450) (lf 8707754992490189996044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1859747) (lf 107212987826206) (lf 1859747) (lf 1859747)) (node (lf 139100906021037) (lf 9371720700947792756776) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195679) (lf 1112510066856788028) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658288700) (lf 8707709957593427836942) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355901063) (lf 3293453) (lf 7231916400593078714404) (lf 13355901063)) (node (lf 33538124849165) (lf 1026943873429831776) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 7379562419573154644020) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 1153011673150554120) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 8707755023276515573828) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 9371702679952213475356) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1144052852273938544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554371768492) (lf 8707529812508821061644) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 121508719730843) (lf 3219847) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 1035913683719208988) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 806229005224329230) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 9445795892225754628108) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 900812291967615016) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 1153057309057876060) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 8191345238716696985614) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 286727) (lf 70927023841377) (lf 7231862348601457147924) (lf 286727)) (node (lf 15503581351) (lf 1035935128759353396) (lf 15503581351) (lf 15503581351)) (node (lf 8657575997) (lf 9297942734051098345516) (lf 8657575997) (lf 8657575997)) (node (lf 59930430971941) (lf 693632409685573640) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3154370575) (lf 3309861) (lf 9445795905419894161444) (lf 3154370575)) (node (lf 103915460010125) (lf 1135043458626453624) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 9298185939426093072448) (lf 876635) (lf 876635)) (node (lf 128108608659625) (lf 999906875724562440) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12416393365) (lf 3211615) (lf 8781695135152958406748) (lf 12416393365)) (node (lf 103916265447573) (lf 9150368772665060474908) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 120958292295688) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 8707601870102859120652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 122606218076303) (lf 878307490654584856) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026797) (lf 9297942726354516951070) (lf 35738222026797) (lf 35738222026797)) (node (lf 105181121531399715726983196) (lf 882803943187972116) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 13872528070710259417144) (lf 8191048001141289992206) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1597603) (lf 70926620958785) (lf 8117414150532183326740) (lf 1597603)) (node (lf 128104984289447) (lf 963877535526600768) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 7896161321232462676012) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 882786895388639240) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 401421) (lf 3424567) (lf 8117459201921619902512) (lf 401421)) (node (lf 131403519221903) (lf 9298185917435860516888) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 15906726115) (lf 1071978764487606280) (lf 15906726115) (lf 15906726115))) (node (node (lf 981886983818403986) (lf 3342697) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 864776897878818844) (lf 1564857) (lf 1564857)) (node (lf 14430150809) (lf 1112467182681440268) (lf 14430150809) (lf 14430150809)) (node (lf 2007251) (lf 8707709956493916209164) (lf 2007251) (lf 2007251))) (node (node (lf 237593) (lf 1026927927893983260) (lf 237593) (lf 237593)) (node (lf 68723570810909) (lf 9298194927933650157598) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266232471708) (lf 846775148047990832) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816731) (lf 7305703364793423233038) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074183301) (lf 1157563659344150720) (lf 7231916395095520575514) (lf 11074183301)) (node (lf 102266259734690) (lf 1144024269602144328) (lf 102266259734690) (lf 102266259734690)) (node (lf 56630687899719) (lf 1035922479812231212) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 1062934181702746120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 9445795912016963928112) (lf 83417800140907063963435012)) (node (lf 7583703087) (lf 6346436651858344083484) (lf 7583703087) (lf 7583703087)) (node (lf 15101190345) (lf 9298276029010826690656) (lf 15101190345) (lf 15101190345)) (node (lf 110016824881924623630630988) (lf 8190993956846249820172) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 4093878285) (lf 3359091) (lf 4093878285) (lf 4093878285)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 16711753881) (lf 999897532962947084) (lf 16711753881) (lf 16711753881)) (node (lf 8121131093) (lf 8560280119092047478796) (lf 8121131093) (lf 8121131093))) (node (node (lf 55528894308389) (lf 878300894658461736) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 8412553059507934543912) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 1044942877702815812) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 8117450176030667472910) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4899151881) (lf 3244303) (lf 8707655926492527198244) (lf 4899151881)) (node (lf 11879686309) (lf 1135030264486920288) (lf 11879686309) (lf 11879686309)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 66527500754985) (lf 990888681219162120) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 8560280149878373056580) (lf 7822230220957683957892)) (node (lf 97318457409704) (lf 7084324429206577840156) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308438262509879316) (lf 76973799997448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856897071) (lf 6493947545257412608012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 121508719730829) (lf 3441021) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 1134992876326748188) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 846775145766289422) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 6493920524759159963662) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113757855906) (lf 1135014320024813612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 8412670153098246389800) (lf 4228341791) (lf 4228341791)) (node (lf 1843423) (lf 1153049059969204328) (lf 1843423) (lf 1843423)) (node (lf 70927023726687) (lf 9445723835731228196878) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 548883) (lf 70927023808577) (lf 8707601874500905631764) (lf 548883)) (node (lf 26940786647049) (lf 1144021519816441908) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 7822257251347178405932) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304034852) (lf 882783596853706760) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 113260302033030) (lf 3457321) (lf 8191201142220318539824) (lf 113260302033030)) (node (lf 8707709976289488437388) (lf 6641530511643681980440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925327) (lf 9298276011418640646208) (lf 1925327) (lf 1925327)) (node (lf 136904835899593) (lf 1153029265336860680) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 85232590831888008332066826) (lf 3342687) (lf 8781713156148537688168) (lf 85232590831888008332066826)) (node (lf 134702859460773) (lf 7084360458003596869660) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419007622332438) (lf 122057803939848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926084186217) (lf 7305703363693911605260) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 855771350710796430) (lf 107212585173016) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504349) (lf 9371810767442782191646) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 1044933529773604884) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018041) (lf 9445426598155821203470) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1409359877) (lf 141304359002337) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 128105521225897) (lf 107215269527616) (lf 128105521225897) (lf 128105521225897)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1044916484389896200) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5570207763) (lf 3391803) (lf 8191345257408394657840) (lf 5570207763)) (node (lf 16040452239) (lf 6198817663272125448220) (lf 16040452239) (lf 16040452239)) (node (lf 6375989263) (lf 9372062992111659581512) (lf 6375989263) (lf 6375989263)) (node (lf 16846282987) (lf 1153049056546455560) (lf 16846282987) (lf 16846282987))) (node (node (lf 1946378253) (lf 3260781) (lf 1946378253) (lf 1946378253)) (node (lf 1564851) (lf 8486403079600620503068) (lf 1564851) (lf 1564851)) (node (lf 16711868617) (lf 1112473779751305228) (lf 16711868617) (lf 16711868617)) (node (lf 2023635) (lf 8191237151226128269324) (lf 2023635) (lf 2023635))) (node (node (lf 532505) (lf 1116999920441557020) (lf 532505) (lf 532505)) (node (lf 106115557187765) (lf 6641602578033813061672) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690001951) (lf 999895880608145456) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 8707655914397899292686) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 8117414153830718210074) (lf 1006706695)) (node (lf 128655344124066) (lf 116561319690324) (lf 128655344124066) (lf 128655344124066)) (node (lf 127007486189767) (lf 1135001672419770412) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 846766893925957640) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371656237060) (lf 3162439) (lf 8560172059089269456956) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 7379454319987958022172) (lf 4362477613) (lf 4362477613)) (node (lf 1835214) (lf 1117018059967430756) (lf 1835214) (lf 1835214)) (node (lf 110016824868412175078228012) (lf 9445372553860781031436) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 51129237020685) (lf 3252619) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543129) (lf 9150593952646429409308) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 1062947927746248716) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389566517) (lf 8560289126291302236172) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414894044227608580) (lf 1026927928699289640) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103915996946589) (lf 8265006128515753967656) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 1153029268759904324) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224522429) (lf 8781532962685419290638) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 106507) (lf 3277077) (lf 8707709969688055742500) (lf 106507)) (node (lf 12684992677) (lf 1117018065000661092) (lf 12684992677) (lf 12684992677)) (node (lf 1646789) (lf 9371846811632964010042) (lf 1646789) (lf 1646789)) (node (lf 62129454227497) (lf 1071953475719790600) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5838725143) (lf 3359063) (lf 8560289157077627813956) (lf 5838725143)) (node (lf 434227) (lf 8412490002516081475612) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 98416222961672) (lf 14295916741) (lf 14295916741)) (node (lf 110620845065368920025317422) (lf 8117261023746805940236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 990895282651873420) (lf 3383707) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11585104751533025091634) (lf 9372080982320913285148) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 990890333842407438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040503) (lf 8117234003248553295886) (lf 1040503) (lf 1040503))) (node (node (lf 8412526040113757855876) (lf 954870335063883822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575599) (lf 9298167911833444024360) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 738667307118723080) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985919) (lf 9445732842930482954254) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1204357) (lf 70926889590897) (lf 7231916391796985692180) (lf 1204357)) (node (lf 57727649128457) (lf 1026927929907249210) (lf 57727649128457) (lf 57727649128457)) (node (lf 869299194305118384) (lf 9297996777246626889772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681061) (lf 1044913185854963720) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1006739465) (lf 3457327) (lf 9445579739234849751088) (lf 1006739465)) (node (lf 11879702695) (lf 8412426949922274918424) (lf 11879702695) (lf 11879702695)) (node (lf 128657491869890) (lf 9371900862525073948744) (lf 128657491869890) (lf 128657491869890)) (node (lf 1117020816129425608) (lf 1153030364848504840) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 102815008792731) (lf 3506533) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 7379535384781250838556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 135805256138760) (lf 14967038151) (lf 14967038151)) (node (lf 111225898279995991999184944) (lf 8707655913298387664908) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 999903581552427150) (lf 878294296783290396) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860061) (lf 8486511167091189219358) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 1112496870435356698) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 7305649321597894688782) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483134469) (lf 141304224751841) (lf 8707854076080038838292) (lf 2483134469)) (node (lf 1044936279962468516) (lf 954873085252239432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 97926681079912863791333380) (lf 9298122878036193493036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 738675003700232200) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403111059) (lf 3309885) (lf 9445723854422925869104) (lf 10403111059)) (node (lf 1450033) (lf 7895918118056491204636) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 9298185950421209350228) (lf 1958095) (lf 1958095)) (node (lf 1941613) (lf 5460875833932270125068) (lf 1941613) (lf 1941613))) (node (node (lf 33537051025429) (lf 3211631) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564823) (lf 9371846795140289593372) (lf 1564823) (lf 1564823)) (node (lf 16711950549) (lf 846775145632071692) (lf 16711950549) (lf 16711950549)) (node (lf 2056371) (lf 9445615748240659480588) (lf 2056371) (lf 2056371))) (node (node (lf 11208532131) (lf 878307491057238046) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 8486276985408123666472) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 1044933531652653104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492541) (lf 7305757407988951777294) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 8191345245313766752282) (lf 4765048839)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 9372080991117006307372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 999889283538255880) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339658901) (lf 3342663) (lf 8560280145480326545468) (lf 99516339658901)) (node (lf 62126769446953) (lf 8486258964412544385052) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698586323) (lf 1135033558256975974) (lf 14698586323) (lf 14698586323)) (node (lf 138554371817700) (lf 7231790286609372577804) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 103914386186389) (lf 3449251) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639513) (lf 1026906484464451612) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 1153019920293822476) (lf 8255152219) (lf 8255152219)) (node (lf 16980582645) (lf 8707908114877520871436) (lf 16980582645) (lf 16980582645))) (node (node (lf 99517413531813) (lf 1135014319756378152) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 9150449844055423057960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918370892693662) (lf 999920075568562268) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104127525053) (lf 8560181040999756775438) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 3020136461) (lf 3162395) (lf 8707745998485074772004) (lf 3020136461)) (node (lf 15906349229) (lf 1117019164512288870) (lf 15906349229) (lf 15906349229)) (node (lf 647245) (lf 1116994970223247418) (lf 647245) (lf 647245)) (node (lf 66528037642313) (lf 990895278289027080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671546515) (lf 3490135) (lf 8781695121958818873412) (lf 10671546515)) (node (lf 1466531) (lf 9297933718055750565916) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 98417296834568) (lf 14832804037) (lf 14832804037)) (node (lf 1144045712696983758) (lf 8781343810401557757964) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080595983) (lf 3506559) (lf 2080595983) (lf 2080595983)) (node (lf 12685107355) (lf 7379472335485979164702) (lf 12685107355) (lf 12685107355)) (node (lf 68725718605909) (lf 1112511163281424398) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089207) (lf 8781316789903305113614) (lf 2089207) (lf 2089207))) (node (node (lf 6912598055) (lf 1116999921649516590) (lf 6912598055) (lf 6912598055)) (node (lf 12819325087) (lf 9150611973642008690728) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 891789696731021320) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106334) (lf 8781713106670514438158) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 8117261028144852451348) (lf 155653)) (node (lf 11745419427) (lf 963877534721294388) (lf 11745419427) (lf 11745419427)) (node (lf 1581121) (lf 1134999473396514856) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1071933684510195720) (lf 1876069) (lf 1876069))) (node (node (lf 11544002701) (lf 3178789) (lf 8560289139485441769508) (lf 11544002701)) (node (lf 103915728511117) (lf 138551552344176) (lf 103915728511117) (lf 103915728511117)) (node (lf 745551) (lf 9298167925027583557696) (lf 745551) (lf 745551)) (node (lf 108807751488355205353373736) (lf 1153024867290284040) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1677893641) (lf 3293533) (lf 8781650087062056714310) (lf 1677893641)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 135802839924744) (lf 16443416725) (lf 16443416725)) (node (lf 9372022478413690945710) (lf 8117306059743079727116) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421577519247) (lf 878287699444989976) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 9150359766565317345310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1071955127135223822) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 7231817309306648477710) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1597575) (lf 70926889394241) (lf 8781442893991406600212) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 1144021520219095098) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1153027620096901296) (lf 900814490990870572) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 134705812644005) (lf 738671705165299720) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 401423) (lf 3522869) (lf 8707746005082144538672) (lf 401423)) (node (lf 131403519221927) (lf 9371846792941266337816) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755149) (lf 9150611991234194735176) (lf 6241755149) (lf 6241755149)) (node (lf 1925227) (lf 1153042459476590600) (lf 1925227) (lf 1925227))) (node (node (lf 837756402579759250) (lf 3178857) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 319511) (lf 9150422815860589019164) (lf 319511) (lf 319511)) (node (lf 15101255893) (lf 140749501890568) (lf 15101255893) (lf 15101255893)) (node (lf 2023669) (lf 8117414146134136815628) (lf 2023669) (lf 2023669))) (node (node (lf 532511) (lf 900827138327379996) (lf 532511) (lf 532511)) (node (lf 68723839311901) (lf 1026907583976079390) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008927827197329564) (lf 1112496871106445348) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980599003) (lf 8781388847497343172622) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 1157564759124410560) (lf 9445777882225291624468) (lf 10000375941)) (node (lf 15772115117) (lf 1135017065582231563) (lf 15772115117) (lf 15772115117)) (node (lf 8412670170696942895236) (lf 9371954890327439704108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 990876586591076360) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46731190542357) (lf 3547567) (lf 8707908134668730171440) (lf 46731190542357)) (node (lf 62125695688745) (lf 9150296715071022415900) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040845519) (lf 1117015860944175200) (lf 16040845519) (lf 16040845519)) (node (lf 62129722662957) (lf 7231763265011608305676) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1946329101) (lf 3441009) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361316282518) (lf 9371900838335818137628) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950537) (lf 1112497969007476748) (lf 16711950537) (lf 16711950537)) (node (lf 2007157) (lf 8781541968785162420236) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 1116999920575774750) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 7084333443002902364200) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862871) (lf 891820490371940420) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852565098911132447113276) (lf 8781496933888400261134) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13356032135) (lf 3326221) (lf 8117360116132747804708) (lf 13356032135)) (node (lf 59927477723173) (lf 123152819290179) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259986953) (lf 8486367063997741006900) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 846773490995822600) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 8781541999571487998020) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 6420241642551826022428) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 103914386137229) (lf 3375485) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 9150620974244193681436) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 1112479277443743758) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 9445804899425009385484) (lf 16980549845) (lf 16980549845))) (node (node (lf 125906229502117) (lf 1026927928967725100) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 9150485872852442087464) (lf 4362592315) (lf 4362592315)) (node (lf 8657838173) (lf 1044957171353976926) (lf 8657838173) (lf 8657838173)) (node (lf 9335178535360133824700) (lf 8560280120191559106574) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 70927023841345) (lf 7305649324896429572116) (lf 155659)) (node (lf 15503515783) (lf 107214464221236) (lf 15503515783) (lf 15503515783)) (node (lf 8657575985) (lf 6862999537914772619308) (lf 8657575985) (lf 8657575985)) (node (lf 57731139018789) (lf 738668406630367240) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723245044522893318) (lf 3326245) (lf 7231970450385677025328) (lf 81605370723245044522893318)) (node (lf 130304812884133) (lf 1144050657881211000) (lf 130304812884133) (lf 130304812884133)) (node (lf 99740291233317385855844362) (lf 1116998268758130752) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136904835915977) (lf 1044942872669356040) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101165338640532) (lf 3277151) (lf 9445777921807710224476) (lf 101165338640532)) (node (lf 101716973625493) (lf 9297942725255005323292) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 120954265763848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084202601) (lf 9445471633052583362572) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122608365592731) (lf 1008913529116033048) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026781) (lf 8265006123018195828766) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726917660) (lf 1112496870032703508) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16712114409) (lf 8559982882616152113166) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 873787397950718084) (lf 70926084087873) (lf 7305793440084505690132) (lf 873787397950718084)) (node (lf 101716705222821) (lf 1008913531800387648) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 891794094777597960) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 401417) (lf 3473719) (lf 8191246178216592326704) (lf 401417)) (node (lf 11745419407) (lf 1116976278525575192) (lf 11745419407) (lf 11745419407)) (node (lf 7449731143) (lf 9371981927318366765128) (lf 7449731143) (lf 7449731143)) (node (lf 16846266603) (lf 1153043558988234760) (lf 16846266603) (lf 16846266603))) (node (node (lf 981886983952621714) (lf 3178861) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 9371810766343270563868) (lf 1515687) (lf 1515687)) (node (lf 15101255881) (lf 806225706555179020) (lf 15101255881) (lf 15101255881)) (node (lf 2007219) (lf 9445579719443640451084) (lf 2007219) (lf 2007219))) (node (node (lf 4362313753) (lf 1035935127148740636) (lf 4362313753) (lf 4362313753)) (node (lf 68723570745373) (lf 1134993975838375966) (lf 68723570745373) (lf 68723570745373)) (node (lf 1826911) (lf 882803945067020336) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 8117360104038119899150) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3227907) (lf 8560081968405024210970) (lf 13221666949)) (node (lf 128654538801314) (lf 963886881576763476) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768226848834) (lf 9150620983040286703660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108608413863) (lf 1071941381091704840) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980732527781374738436) (lf 3260741) (lf 9445804919216218685488) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 6420223628153316507676) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034073288) (lf 9372063005305799114848) (lf 15034073288) (lf 15034073288)) (node (lf 110016824881924623630630956) (lf 8559928838321111941132) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6241361933) (lf 3391859) (lf 6241361933) (lf 6241361933)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227720) (lf 1112511163147206668) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8121131061) (lf 8707854071681992327180) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894341157) (lf 878307491728326696) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557073053) (lf 8486340035802906968104) (lf 106115557073053) (lf 106115557073053)) (node (lf 122610245099679) (lf 1112516664463523908) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 8191237152325639897102) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4899282953) (lf 3326223) (lf 9445525689442251440164) (lf 4899282953)) (node (lf 12685025453) (lf 1144037463741677664) (lf 12685025453) (lf 12685025453)) (node (lf 13490512069) (lf 1026919678603984948) (lf 13490512069) (lf 13490512069)) (node (lf 57731273269289) (lf 999895880608120840) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 8707854102468317904964) (lf 7822230220957885309060)) (node (lf 105564995961004) (lf 7379472334386467536924) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308434414017740820) (lf 135799081369608) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826572574767) (lf 6936669403027247153164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 846763051944411276) (lf 3473789) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622825) (lf 1144000075715706908) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 1112492471583473678) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 6936642382528994508814) (lf 16443416757) (lf 16443416757))) (node (node (lf 8412490009117514285188) (lf 1144021519279570988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 9298113868637915480104) (lf 8523341883) (lf 8523341883)) (node (lf 17248821471) (lf 639588113840177160) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634747966) (lf 8560289127390813863950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548899) (lf 70927023743073) (lf 8781388850795878055956) (lf 548899)) (node (lf 57727649128485) (lf 878307492936286266) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557171377) (lf 7896044227642150830124) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132963) (lf 891790796242665480) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 113261375774854) (lf 3522857) (lf 8560136023695180660784) (lf 113261375774854)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 990900775847247880) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 85232590957989897477251082) (lf 3514795) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702859460757) (lf 7379508363183486566428) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038163) (lf 122053777408008) (lf 14967038163) (lf 14967038163)) (node (lf 62129722695729) (lf 8117360102938608271372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999886538786652302) (lf 1116999920173121560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570860085) (lf 8412616104405159706654) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 1071955127537877012) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712016057) (lf 6493992582353198022670) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2483101701) (lf 141304359002305) (lf 8707745989688981749780) (lf 2483101701)) (node (lf 828759099802173604) (lf 1116999922857476160) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 55531042054213) (lf 9371900847131911159852) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 1062930883167813640) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10134659219) (lf 3440955) (lf 8560280138883256778800) (lf 10134659219)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 9372081006510169096264) (lf 7449731087) (lf 7449731087)) (node (lf 1958123) (lf 1071986461069115400) (lf 1958123) (lf 1958123))) (node (node (lf 4093878299) (lf 3309933) (lf 4093878299) (lf 4093878299)) (node (lf 1466535) (lf 900805694897848348) (lf 1466535) (lf 1466535)) (node (lf 14430052505) (lf 1112479277309526028) (lf 14430052505) (lf 14430052505)) (node (lf 2023603) (lf 8560172032700990390284) (lf 2023603) (lf 2023603))) (node (node (lf 794649) (lf 1135014318951071772) (lf 794649) (lf 794649)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 999897535378866224) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 8781442890692871716878) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 8560136011600552755226) (lf 4764803079)) (node (lf 1417261) (lf 1117009268907638868) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 1144008871808729132) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 882795691481792520) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 3211591) (lf 8781532987974186729532) (lf 99516071190675)) (node (lf 62126769446957) (lf 7822176177757792567324) (lf 62126769446957) (lf 62126769446957)) (node (lf 1835208) (lf 1135032458745348196) (lf 1835208) (lf 1835208)) (node (lf 110016824881924623227781164) (lf 5682263784414951669772) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 51131384569877) (lf 3375481) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120705081) (lf 9298167905236374257692) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 1112518859728715788) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 7852564565) (lf 8707863078881247084556) (lf 7852564565) (lf 7852564565))) (node (node (lf 99517145063587) (lf 1035935127954047016) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 8412580081105698816040) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 1153057307447263300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 9445615749340171108366) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 122891) (lf 3326229) (lf 8117450188125295378468) (lf 122891)) (node (lf 11611185293) (lf 1135032463510175844) (lf 11611185293) (lf 11611185293)) (node (lf 15638012101) (lf 9298185936127558189114) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 1153018270220419080) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268893331) (lf 3408215) (lf 8781650085962545086532) (lf 10268893331)) (node (lf 483379) (lf 8486276978811053899804) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 135799618306056) (lf 14295916693) (lf 14295916693)) (node (lf 110621361578709332567638062) (lf 8191048000041778364428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8117414155484147122316) (lf 3408255) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558541550665754) (lf 6346436652957855711262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 990869991333789710) (lf 1810525) (lf 1810525)) (node (lf 974951) (lf 8191020979543525720078) (lf 974951) (lf 974951))) (node (node (lf 1368103) (lf 963877534318641198) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 9371954888128416448552) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 792710503452475400) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 8707908115977032499214) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1335429) (lf 70926889590881) (lf 7305703368091958116372) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 1035935129162006586) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933595545776) (lf 9371783753541599313964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 1062927584632881160) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 122893) (lf 3375413) (lf 7305793455477668479024) (lf 122893)) (node (lf 12819243183) (lf 8264898033328603856920) (lf 12819243183) (lf 12819243183)) (node (lf 6241755205) (lf 9298167929425630068808) (lf 6241755205) (lf 6241755205)) (node (lf 1117020816129425576) (lf 999920069864292360) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 120407194837147) (lf 3539301) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 7822257242551085383708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 129754385448968) (lf 14967038103) (lf 14967038103)) (node (lf 13577380161132323209264) (lf 8781442889593360089100) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 2080612377) (lf 878297595318222876) (lf 2080612377) (lf 2080612377)) (node (lf 35738221977645) (lf 1008893185466564638) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928797) (lf 999897533902471194) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615675) (lf 8117306060842591354894) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 141304224751809) (lf 9445723839029763080212) (lf 4630618117)) (node (lf 1044936280432255142) (lf 1008916274136809483) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 97926681115943859833552900) (lf 9371909854331165917228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 792718200033984520) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3326269) (lf 8560289146082511536176) (lf 14161240211)) (node (lf 26941189365801) (lf 8264852999531353325596) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695887) (lf 1026943867859796064) (lf 1695887) (lf 1695887)) (node (lf 68727060930667) (lf 5682236762817187397644) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 51129237069845) (lf 3244399) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023615) (lf 8412670146501176623132) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 1112492471449255948) (lf 15101239449) (lf 15101239449)) (node (lf 1859795) (lf 8117459182130410602508) (lf 1859795) (lf 1859795))) (node (node (lf 1351843) (lf 954870333990141982) (lf 1351843) (lf 1351843)) (node (lf 103916399665309) (lf 774711502401011752) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424664121374) (lf 1062947930162167856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889361469) (lf 8117414147233648443406) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 8560280126788628873242) (lf 10134610055)) (node (lf 33538393350157) (lf 1026938375871692886) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489704943750) (lf 9371846805035894243374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 1044925280483049480) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516071190661) (lf 3490121) (lf 8781695117560772362300) (lf 99516071190661)) (node (lf 7583703081) (lf 756690506821730332) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 1144040757645934694) (lf 14698602707) (lf 14698602707)) (node (lf 130307833233580) (lf 7305577262904345001996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 121506572230805) (lf 3473785) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 1153057303689166860) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 8781695091172493295628) (lf 16712114405) (lf 16712114405))) (node (node (lf 125905692598437) (lf 1144021519011135528) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 9371810772940340330536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 1044956071842349148) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8707754993589701623822) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 81000834017453136196747268) (lf 3195163) (lf 8781532974780047196196) (lf 81000834017453136196747268)) (node (lf 15906218125) (lf 1135033563021803622) (lf 15906218125) (lf 15906218125)) (node (lf 630851) (lf 9371846814931498893376) (lf 630851) (lf 630851)) (node (lf 66528037642281) (lf 999902477677985800) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429642899) (lf 3178845) (lf 9445777908613570691140) (lf 14429642899)) (node (lf 1466515) (lf 9371720694350722990108) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 135800692178952) (lf 16443482325) (lf 16443482325)) (node (lf 1144045712696983726) (lf 9445426597056309575692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6375596059) (lf 3178881) (lf 6375596059) (lf 6375596059)) (node (lf 16845873339) (lf 7822194193255813709854) (lf 16845873339) (lf 16845873339)) (node (lf 68725718605853) (lf 1044933529370951694) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023655) (lf 9445399576558056931342) (lf 2023655) (lf 2023655))) (node (node (lf 11342766243) (lf 1135014320159031342) (lf 11342766243) (lf 11342766243)) (node (lf 17114325179) (lf 9298185926231953539112) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 990868890009567240) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 9445795893325266255886) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 548869) (lf 70927023841401) (lf 9445426601454356086804) (lf 548869)) (node (lf 15503515811) (lf 1008913530995081268) (lf 15503515811) (lf 15503515811)) (node (lf 4362575921) (lf 1144006672785473576) (lf 4362575921) (lf 4362575921)) (node (lf 57731139264581) (lf 1152998479010824200) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 94568470126724) (lf 3195173) (lf 8707863092075386617892) (lf 94568470126724)) (node (lf 130304812916909) (lf 139646433361931) (lf 130304812916909) (lf 130304812916909)) (node (lf 745539) (lf 9371954901322555981888) (lf 745539) (lf 745539)) (node (lf 136904835916005) (lf 891820483057057800) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10330428896601853558792) (lf 3342685) (lf 9445777909713082318918) (lf 10330428896601853558792)) (node (lf 93091568007182266614972436) (lf 8412499009715336232988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206597) (lf 108863664209928) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946281) (lf 8191093036038052151308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122606218076311) (lf 878294296514854936) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548349) (lf 9371720695450234617886) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983244) (lf 1153019920428040206) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 13872528070710259515448) (lf 7305604285601620901902) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335443) (lf 70926621089889) (lf 9445525680646158417940) (lf 1335443)) (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 9298059827641410191404) (lf 565315) (lf 565315)) (node (lf 128108474179749) (lf 792714901499052040) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 106505) (lf 3359031) (lf 8781532981377116962864) (lf 106505)) (node (lf 105015240155279) (lf 9371954879332323426328) (lf 105015240155279) (lf 105015240155279)) (node (lf 7315496973) (lf 9371972920119112007752) (lf 7315496973) (lf 7315496973)) (node (lf 7449976939) (lf 1044957166320730120) (lf 7449976939) (lf 7449976939))) (node (node (lf 981871590655615122) (lf 3211625) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 9297996768450533867548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150857) (lf 140754065293320) (lf 14430150857) (lf 14430150857)) (node (lf 2056437) (lf 8191201122429109239820) (lf 2056437) (lf 2056437))) (node (node (lf 794655) (lf 954870333855924252) (lf 794655) (lf 794655)) (node (lf 33538661785629) (lf 9298185920734395400222) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520860) (lf 891811143516471332) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598971) (lf 6936768483318561112078) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 1157564759124213952) (lf 8560027925209495666714) (lf 11074117765)) (node (lf 15772115119) (lf 1135017070347386952) (lf 15772115119) (lf 15772115119)) (node (lf 1026937276495052932) (lf 1026915280557473836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118569510) (lf 999883785980035080) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801155093) (lf 3178821) (lf 8781695110963702595632) (lf 46732801155093)) (node (lf 4362477615) (lf 9297870667660967264284) (lf 4362477615) (lf 4362477615)) (node (lf 14966972559) (lf 1135030259722092640) (lf 14966972559) (lf 14966972559)) (node (lf 68727060930605) (lf 7305550241306580729868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 4093878293) (lf 3457393) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 15101141145) (lf 990890333708189708) (lf 15101141145) (lf 15101141145)) (node (lf 8389599349) (lf 9445624755439914237964) (lf 8389599349) (lf 8389599349))) (node (node (lf 29140078370853) (lf 1135014319085289502) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 783718701655769128) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025162911) (lf 1112497972765573188) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768237) (lf 9445579720543152078862) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 891803995751956615) (lf 3162383) (lf 8191147092427720228900) (lf 891803995751956615)) (node (lf 59926403915789) (lf 123158389456992) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 9371810779537410097204) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243881) (lf 882802288551657480) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230220957885309074) (lf 3293515) (lf 9445624786226239815748) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 6641602571436743295004) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132995510293) (lf 76969236594696) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856929895) (lf 9445399575458545303564) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 121506572181645) (lf 3391869) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 9298194926834138529820) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 806241099852414990) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 5682263785514463297550) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229436549) (lf 107213927350316) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 9371846801737359360040) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 1071984266676387944) (lf 15101321437) (lf 15101321437)) (node (lf 9445872510601273245884) (lf 8707854072781503954958) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 286731) (lf 70927023808625) (lf 8191093040436098662420) (lf 286731)) (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 7084360466799689891884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162274341) (lf 792711602964119560) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 96217938911367) (lf 3375401) (lf 7305757426680649449520) (lf 96217938911367)) (node (lf 130303739076749) (lf 1144052856904466556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695939) (lf 1135012667536048192) (lf 1695939) (lf 1695939)) (node (lf 136904835915945) (lf 1062957271447273480) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1269787) (lf 3293535) (lf 8781695136252470034526) (lf 1269787)) (node (lf 134702591025301) (lf 9371729701549977747484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 135804450734088) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 6936768482219049484300) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122606218043535) (lf 1026927927625547800) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311931) (lf 8412580075608140677150) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121517887267174711324) (lf 990890334245060628) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16712114361) (lf 8707556835206096961550) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1089541) (lf 116061638510497148122693696) (lf 8117450179329202356244) (lf 1089541)) (node (lf 128104984289445) (lf 1026927930309902400) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728707) (lf 954857686519414828) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 990873288056143880) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1543675923) (lf 3506487) (lf 8560181059691454447664) (lf 1543675923)) (node (lf 12819226767) (lf 1134990677303492632) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 1117002666804641864) (lf 5302181903) (lf 5302181903)) (node (lf 1941739) (lf 1062977062656868360) (lf 1941739) (lf 1941739))) (node (node (lf 1286173) (lf 3195245) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 7896107269240841109532) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 1112470481216372748) (lf 16711950551) (lf 16711950551)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 532509) (lf 85769423388683) (lf 532509) (lf 532509)) (node (lf 95509714830349899919622172) (lf 1144001175227334686) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690034775) (lf 1112496871911751728) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846250171) (lf 8191147080333092323342) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 9445525683944693301274) (lf 13221798021)) (node (lf 128655344124076) (lf 1008922877850550356) (lf 128655344124076) (lf 128655344124076)) (node (lf 98530627489893313900199942) (lf 9298194935630231552044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1153006175592333320) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371656237074) (lf 3293509) (lf 7305793462074738245692) (lf 83418980840616371656237074)) (node (lf 3288703017) (lf 6862945485923151052828) (lf 3288703017) (lf 3288703017)) (node (lf 15034073288) (lf 1035953266137808996) (lf 15034073288) (lf 15034073288)) (node (lf 110016382146554406048989228) (lf 8707502790911056789516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6241624093) (lf 3424627) (lf 6241624093) (lf 6241624093)) (node (lf 8120639541) (lf 8412724189696705167388) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 1044933529236733964) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566565) (lf 8781641047976964751372) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274378863047984037892) (lf 954870334661230632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 837761897184313384) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 1071964475467087940) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 8560172033800502018062) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 7231970443788607258660) (lf 40134926082057)) (node (lf 11879686285) (lf 1035953271707844708) (lf 11879686285) (lf 11879686285)) (node (lf 1646791) (lf 9298185932829023305780) (lf 1646791) (lf 1646791)) (node (lf 66528037642341) (lf 1044931877552914440) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1237015) (lf 3490133) (lf 8781641078763290329156) (lf 1237015)) (node (lf 105564995961000) (lf 7822194192156302082076) (lf 105564995961000) (lf 105564995961000)) (node (lf 102762974726246480931749908) (lf 98415820259336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438291503) (lf 7231817308207136849932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990878240020267148) (lf 3539325) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9150449853405299277976) (lf 9298275991627431346204) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 882803942785318926) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 7231790287708884205582) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412526037914533249156) (lf 878300895061114926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 1008898683024703528) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 666609712007053320) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634616894) (lf 8707863079980758712334) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023743041) (lf 9445471637450629873684) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 954870335869190202) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 837764096207568940) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108474425509) (lf 990869989521211400) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 113261375897743) (lf 3359023) (lf 8707709976285125509168) (lf 113261375897743)) (node (lf 11142112670088899641358) (lf 8412417942723020161048) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 128108474212521) (lf 999907975236206600) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 85232590957988797898440714) (lf 3375461) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702322458773) (lf 8264952078723155656732) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 135804584968200) (lf 14430134471) (lf 14430134471)) (node (lf 70926084186161) (lf 8191147079233580695564) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 999903581552459926) (lf 1135014318682636312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064438813) (lf 9371846796239801221150) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 1153019920830693396) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854497302812360888) (lf 6936714440123032567822) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630585349) (lf 141304358969537) (lf 8781532965983954173972) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 1135014321366990912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943860034904130) (lf 8265105209906579554348) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003056068993060733092) (lf 1071938082556772360) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403094675) (lf 3473723) (lf 8707854091473201627184) (lf 10403094675)) (node (lf 131404458745999) (lf 6641539521041959993372) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695943) (lf 8412724220483030745172) (lf 1695943) (lf 1695943)) (node (lf 1925347) (lf 1153051255569743880) (lf 1925347) (lf 1925347))) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (node (lf 1466519) (lf 9150485866255372320796) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 806241099718197260) (lf 16711868569) (lf 16711868569)) (node (lf 2056419) (lf 8707745985290935238668) (lf 2056419) (lf 2056419))) (node (node (lf 794689) (lf 1144021518205829148) (lf 794689) (lf 794689)) (node (lf 106115557187741) (lf 7822194198753371848744) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364418591) (lf 999895882286219312) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607261) (lf 9445525677347623534606) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 8191237158922709663770) (lf 4764852231)) (node (lf 33538393350181) (lf 1135023667417153620) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489772093634) (lf 9298276000423524368428) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870067985174806694) (lf 891802890870751240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339626131) (lf 3227975) (lf 9445615774628938547260) (lf 99516339626131)) (node (lf 7583703085) (lf 8264898035527627112476) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1144039658134306916) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639781) (lf 6493920523659648335884) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51131384569869) (lf 3408249) (lf 51131384569869) (lf 51131384569869)) (node (lf 3825541145) (lf 9371954881531346681884) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1071955127001006092) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 8781650055176219508748) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413499043) (lf 107213658914856) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971869) (lf 8486367057400671240232) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 1044943977214443590) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527037) (lf 8117459183229922230286) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 221195) (lf 3375385) (lf 8191237164420267802660) (lf 221195)) (node (lf 15906218149) (lf 1144039662764933220) (lf 15906218149) (lf 15906218149)) (node (lf 15638012101) (lf 1035930176393625658) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 882808885621522440) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671562903) (lf 3424599) (lf 9445732872617296904260) (lf 10671562903)) (node (lf 1482931) (lf 774704905331245084) (lf 1482931) (lf 1482931)) (node (lf 121510330785989) (lf 98416625664008) (lf 121510330785989) (lf 121510330785989)) (node (lf 131407411994799) (lf 8559982881516640485388) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 990895282651824268) (lf 3441023) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11585104751532957909018) (lf 8412471989217083588638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555817045) (lf 1112510063769780238) (lf 53332555817045) (lf 53332555817045)) (node (lf 974935) (lf 8559955861018387841038) (lf 974935) (lf 974935))) (node (node (lf 3154452519) (lf 1026927929101942830) (lf 3154452519) (lf 3154452519)) (node (lf 17114341567) (lf 8486529186987256873000) (lf 17114341567) (lf 17114341567)) (node (lf 2105569) (lf 846753699786227720) (lf 2105569) (lf 2105569)) (node (lf 141304358887615) (lf 8781695092272004923406) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 70926889590849) (lf 8117360107336654782484) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 107214866874426) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 134706081112293) (lf 1071934784021839880) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 3288457229) (lf 3391797) (lf 8117450194722365145136) (lf 3288457229)) (node (lf 11879702671) (lf 8412471985918548705304) (lf 11879702671) (lf 11879702671)) (node (lf 7315497029) (lf 9371954905720602493000) (lf 7315497029) (lf 7315497029)) (node (lf 1049465172316979368) (lf 1044956066809085960) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 120409073885339) (lf 3359079) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002839869819446395028) (lf 8412553052910864777244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 135805524606984) (lf 14430036119) (lf 14430036119)) (node (lf 13577380161132188991536) (lf 9445525676248111906828) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 253981) (lf 878300893853155356) (lf 253981) (lf 253981)) (node (lf 35738221977629) (lf 9150593953745941037086) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218653) (lf 1044933530176258074) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 8191093037137563779086) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483200005) (lf 141304224555201) (lf 8560289130689348747284) (lf 2483200005)) (node (lf 1044936280432255140) (lf 1035937872303685643) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1026937276696404162) (lf 8412724198492798189612) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273482311) (lf 846761396367736840) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 8707863098672456384560) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 8412426952121298173980) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 9298185957018279116896) (lf 14966972615) (lf 14966972615)) (node (lf 59930565189677) (lf 6051171644292049518604) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 33537051025421) (lf 3260783) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 954848890426392604) (lf 1368215) (lf 1368215)) (node (lf 16711852233) (lf 882803942651101196) (lf 16711852233) (lf 16711852233)) (node (lf 1859763) (lf 8191246158425383026700) (lf 1859763) (lf 1859763))) (node (node (lf 15235063971) (lf 1008893184392585246) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 9150359772062875484200) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 1071955129416925232) (lf 123710025195735) (lf 123710025195735)) (node (lf 68726792364093) (lf 8191201123528620867598) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 9445732849527552720922) (lf 11208351879)) (node (lf 59927477755949) (lf 117660831318102) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646665) (lf 1008901981559586862) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1062939679260966920) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136316053) (lf 3162443) (lf 8117459212916736180292) (lf 117110136316053)) (node (lf 7583834161) (lf 9150341751067296202780) (lf 7583834161) (lf 7583834161)) (node (lf 14430134419) (lf 1135043453861691504) (lf 14430134419) (lf 14430134419)) (node (lf 138554371817644) (lf 8117234002149041668108) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 103914386186381) (lf 3539321) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 9298185919634883772444) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 806225706689396750) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 9445777877827245113356) (lf 16712114389) (lf 16712114389))) (node (node (lf 125906229469349) (lf 878300894926897196) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 8412616109902717845544) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 1071977669606621276) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 8781541969884674048014) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 94568470126724) (lf 3244315) (lf 9445615761434799013924) (lf 94568470126724)) (node (lf 103915728511141) (lf 1144040762276560998) (lf 103915728511141) (lf 103915728511141)) (node (lf 745549) (lf 8412724209487914467392) (lf 745549) (lf 745549)) (node (lf 62129453998121) (lf 1044938474622779400) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671546503) (lf 3195229) (lf 8781713136357328388164) (lf 10671546503)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 98418102239240) (lf 14832803989) (lf 14832803989)) (node (lf 1076488969238724782) (lf 6493992581253686394892) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6375596047) (lf 3211649) (lf 6375596047) (lf 6375596047)) (node (lf 138001394393243) (lf 7895981169550786134046) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 1112516660839645198) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 6051225688587089690638) (lf 2023639) (lf 2023639))) (node (node (lf 11745435815) (lf 1144021519413788718) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 1035920280788975656) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 999876089398525960) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 9445804900524521013262) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p35683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28b451c8811146911ee0208485090611ec273858f0872240e481894111994a962b085a4a54702a4710505ba0b63d240a18ef4a0b704fc0ab905aa5431eac3ff529f8f7e1b4294ec47909a94a6e1578344a4ff169c2d287a70eca49fa93ac36724ea04321c2c2f907f60e1294cc14b026a053c77952978566449294ac7370d66194c38252938bca1632948c05f01294a3e17c8384a51b0acc35a824ca5171794642487b89fe168a437c87b019a258443752898d721d0a943c1bd04a124864ad892089b313643a1494d929a1c8a942c6b50e014a0e01181eca50304b40108092a4ff13e493ed2710e85491e1599246a4f70acc8985279804a126a91cc18b247149de23a84cca4eb0cec20d487192a621c2939c87b12c2231a47bc95b11ed49c621886b7093549be35c86b70e8549b635986b10e8523ae0f7830d068921e643c88eaa4d700a424d52698ada04a2933c1c304a5499639487370fc9498e3fa8700a4c302b40528e14a4bf011c13a8086a4bb10c43a1525b8d6a126a92cc2752339495e0de81e8a4ab0d9c20d52538bbe1632928c30d01d1493e13a917aa483011c0de9240a49b17bc2694865917e2192925c4fb0b494926011809491ff258c47f52478d6a094c015849aa48b1e444245243a2b61632920c27503d148fe15986b5233948f60a7858c8fcf02dc3f3523b8d6a094a91cc0b70ada049a91bc77f0ef6174a91ac3350e7e1942919c6490dfd48c601b860d043224a6494843aa45f0aac04a488192822202916c1bd04a548ae3c98552a45306f40f652278da248962ed8904a4470bf417d802ca44344cc368521f868a460c3c9884aa43b01342848440a4371abc24d521983f2445249ac4a7007201f489986ce8bb7244449a45d78bb612442eb5217892612642ea51bd8ef60ff48de47ff8ef61ffa90ac79b0ee6202437687eca4270bdc06d8361063923a6474848ca3ab0fdc20e4971a3aa25c2497c963125d0dd617a811106e9484617a8374a41f0cbc1958192a41b25cc4b8520b8ef20db43cb48c992c62322904c113240f44dc42d520590ca22fc4685203818e0c12458c973116148060a090028407080c32951ff867604328fecedb0266400a8fdc6150e8547e60639032a3ef03cc26b8512a3eb066418251bb8ef246ea8f9c3d90db946ee1b691baa3e31de434a8796a3df1de48dd51ed89e21d0a8f5c3f50845473e3b8834f239d47a639c87e0a3cf100437f48f38ee21d2c896878923aa23ca452c1551de5214642888a4860b0bcc18251e58ef61e843fd51e392d223aa8f0c06d1291477e17b83cb06ba1d9c18e51d592e625524a4c3590ee24752449c949112547762e5819492b3256c4ac51db873a47428ecc7630fc10c8617b8320a3af1e843ef51d584461e248e9c893129225728e8c3590ee20bcc3a681c7239f1e241818199913e255a0cac195067606628e6c6310e6e1f72800d001028240aa8e5c7670fc1230e42888c2a39341740998f4aa38f17c42d249239292248a8e2c7790eba46fc196879692971de43b083630f2d21e64b4887890a7214c4a5872290ef468c43b51c3913e21e28e0c32d06561ff439b8650a37f17f4329489f92d2227a8dec7ad0ffd229e42988a7064d247e4b9891ea3771d6c3cb49479292251a8dcc73b068946de3d08742a36b1dac18f51b38ef610043ff88010e760a941a251b18eee1bac2258646a35f11e426851ad85f21dec3d6874286370bdc18d431f85ee0c7a8d5d0a50f72427a8d4c3e9234f1e741b9c2f506e546962258e86a34725cc47951a18f421ff28cfc6af233b06f4126519b819a46664668873928221ca3f3c567024d0c6617b83188fc71f9c39387e2a32f1d8c3f287370c6518ee3b287e48c6b1df410386010ca1109631a87290c751086212832b08412f6e5ee8bd310222f6a8cacc87199220a4666519386560ce411d5191991a337c4068ce0a31f02dc093518d809202028c5c7690c61462641c83f70ffd461e1b5823ca30b011404051838832104c1a251818a3611628bfd1650c1224a64678683109f213c494517d851e45ee0238082a2f324c4465c953119545de19c841ca2eb01140b38080a2e701242215171853245be193889912b622aa22dc42d08b545b60248082a2d718243898cd291370a04041423f9292226a11cc239065a08fa2e3c20b0bfa194208cc4b7085a018422c802d099e0204898809301f604641ff85c7032d45a638a9162a2cf0a8437f5165884e127c30480370875458e24f86090d9d45861ae841ea2bf16348aec86122b725044815159884e127c30780430875455e354849aa2ab010c213843b03a2454e467888b9222222a8a8c6a90db9453e25e84d0a29b15b424d514b803a45261378082a28f12ec37f5145803a450e13e8082a283010c10a860d039d44fe1b3842291a72584469513d8e161b3a89dc02b003a110a89cc4bb09a144ae20187a12255219e4b08866a26f258443d513590fa258c4345133926a2444431488992a62222898c4bd012944be24984cea25b135c288512b8ef6172c41987fea2531df41018344a24f0ff43d68384a24b132404c51238ef61be4890c20b0cad447e88f8cd90ce6300288fc65b0cc2300a88ec65b0cbe32ba88dc2030ca144661a482f3039a0e741814233846608ac1a2511786920e2420751158bf619123c1c7710f05) (ReplayFast.packedGroup 6 0x4c5a9c8c15d016e04aa9c7c3450f2a1a8a0ecc1d900594e360be938b8abe044a928c10b24a14e2602e805f068947de25691f6a57b062495e538789ae144427591e311e94e1628192aca707042c0848344a5b310b496c538180ca0d129bfc0b101994df635782710db9145628a84e2a46706f4919537b8faa142c2d453798d5245329bbc1c30c054dd6126825103fe4dce1fc82b8a30313048c053718bbe161a9b7c62122e54db6147936b808e021a96cc6a925b14da61448084a6cf0a6c126536581c61db4072444d895a19042265363a40a10ea9b0c6ad0d571aac3a1535f81c603943b6831aa6bb1b7c24d87b50aae163a9adc76b06414d660e18636a6af07a40f6862b06394d563e786dea6a74aec3a186ad09354d461598252a69f237c4855313895a4c4a9a6c51709c54d2e2b8838302554d2605c84e2a68f009c0f652cf8c5a4a9a076d2cf0639039e076801b01cd4d162b28567251d4d0e357827104994cf6315861b26794d062b78742a67f1b6c954c7d50f924aec9548742a67b4aec2d385a50f9247b299dc6a905061b72982c6af04e24c12997c49d265d4ce62618094a66f139c066533588c24cc2999c7cf0db54cc6306843aa65f139c21c532d851245b2995c7b50db54ca64258849264f1e84401532587fa1eb440151fb8c3e47ea991c5fd0ca14c8624986dc91032204246531f8c0a1b7298ec29f233d4c6e2af931991d2220c08953178ab21622989c60d08c24c4a98ac8d3118d4c4e21d8641118e234c22853118c461b72987c3f9251d4c3608f856f0ae209440e18742a61718a43708765088d4c263b287e0a60f0b94126485591a62152982c6210db94bee97d93028503011c140807ea5d701049755303816204f408953018f620e1297fc0fb01fe00b297ec0b102251b0625187b90e2e1b5235fc4e70082128c36086bf0b1e240c93152fba4e6498a97cc73d0c714bde13792c6a5eb182c341514d898a453289ad13501194bce28d8456a5e3093412781b906e2005c43f8116a5df118c21c52ed91fa1622975c6cf22f2498a974c26f00fd4b9e137916ca5cb0a8438052e38f22212a966c29f012d4ace2ac88e8a52b054c01c807ca4ff0134223462f8c3a18bc3a1526389ce10f2926c5fd0c6548ce13581eca463250c3795219a26e15740898013115948262ae80b1022d47de3208450a39f1144379894311b1470626092329307157c4c151b18992025a8c0c64908b545fe2618061012544b611782f0a23b0be493f4929884e24a288bc72f252944562339230926b01cc49a4983807248224c0c74d239d25ce33291b092d3119c8bf4967898a49324b1c5f709a52586262926292b71ddc8fb49538eea48624a8c77b2381253e25f9180929b1dd488a46478eea191a322c7750c8910e62138438887b109c21e4437884e10da21dc42708750dde17a83768a231ddc28847ef8eee44b23c3c7710f0d1e2e3b8878a8f0b1dc43c247898ee21e22289c7770a251dce3b987ee8fdb1dcc3f6411780ee045a08ac07702291136214844c88a310a422849158cba4472089c07702250c0e1798302860f0bcc183408d80ea0232227c429089d23b61f2911680fb01cc03e48c589924aca45cc8c511712256462889491c7256c47148a992b622a245fc95b11d922f645f88bc911b22fc4464883917e220a43ac8bf10e921b645f886c91bf258c46f488792c6221a47dc91511f523be48a88ee91bb245446e494192d2253249cc96912cd24664b48918916725a4459489792e6225a488c911130522ee48888ba921325044c0401792a6005a46bc95311ad22b64b088ac91cf258449c48e592c22422391c9510e45238e4a78722891b239424648e191c6123246fc8e1091922be473848c915b237c2464327915e0c9a455c8ad064d22a64558326909b22a41934017909a005a90ac42708ce182401b849f259947c61f7921484071df410151a18ef646828e2c36d23e11a1e34391c4a37f1df48df51898ef646222e3c77d0b8d4596233916488bb10b422e4457885a115a3fdc77b0ff5200e3bd88028ffb1dec3fe44e3885e138a3cbc7790f2d20063bd8800817f0bf405f431d85ee0c72329c77d0ca544863be91208caf1df432b464f8efa193a88cc7572231446e3be911a8ca31df432846558efa195222cc42d08b1180e2188602887f10ac21f44478856111a222c42b0889110e21584428a471dfc29152db88564b6a15ac4c9056948d639a9234a43b10ac90e519f84ee467a8b9c42b22e54b8603084c325bf0a7c04a46f58dea16f449f890d92822432904c073027202c4904807ca5bb09ac8ce52db809e141c3178446a5b3130424d52bb8aca4aea96bc4910b494b561518344928724444a152d38fd61bd2968c2ab0dfd48be264922ea59f012c0f652cd88764b2e8bc86cea59309bc0424859917e2162220c42b09f6013c22052c78d6a0a8412652c58bea134a961c7bf0b1907ce118834483d707cc00e81ea856b017c15a8094a5831d8c3f252bf89b615ca95ec18506894aee2b18742a573489436952b786ce0d7407452b58f22155243ec96310f94ace1599284a5630d9420d52678d6e499a957c6a30d4217f432b52ad88561102955d2ab1dda04dc79252ab82660534829485d92c62172954c42f09354a9e215804f0885435e86887b921ad449e17c91268907)) (q (ReplayFast.packedGroup 6 0x532aa6ec62b0c361d0a37ac093012a05e414a86f4a9b71efc3539220a9b30dec127526b8ae20dfc93554d784ee4a1aa6ac291010952662f59498a9a7157409b8112a9a3053c2f0855909464b0aa67c4a1007a10e2a66c47709f610faa65c1bd29930dec12854c7896e17c4a5854c580aa1142a61c5e9099d53060de824aa97f10e4a5ec9030b0d52ee46785db0d9552e62fb84d4a96f11ac95654b5817a138aa59c5ef099952c623784cea95f105411682f0a95b03cc3f75381869e1e1a031c06327014fce0b093f295cf0c0412b8ae6a957012422354a988e610faa53c21d294b474c3c454a3837a07c2a50c4d709d5527e33b8948952704141808a92a93b01842618458a9370d9c20f526ba4d604aa4a8c9510ba5526625c84cea3ff0d9c8ff841ea8bf012c074802703dd12be257945ea92f05a407354778e961e1a903c59b0eca1f727d0c5cb18c3100c4004c1198223e647d086091f453046608860d0c1e3fd2608cfd10c163f3a606c16b010d0e8e1d183a7072e3182575cc0d181e2b9c1c48aea981f30341c68393181d2f96a3b8be50cc62f8208bc0b10072045c903807c981b2ba4606839f182152068358f1a8dab03cc47946cd81be520207ac0f901ea00b2240c6cd09021b52a4ac7d30b55524e10a8bf8a92318c413b863683a7085418081d2a91f10eca46d15303a5522e30a92baa913014c02b8dfaa90f03f4016548585f6070c95d5115884e4452a41c77d0ef61c12a40c76d063d41ce134826720c141ae839909704c641aa839c25d04b241ca784cf090c1e3d6aa3fc3ff07f648eaa10c79b28421f0c49c8974a8fb13f495d472390a21c8aa27c057095e0232a23d44f288d3c06130825b04be3c029d9c74d276551ee3358b62a8f322c44b254778cfa199c65554758cca19ec33f8c00a8e71df43bd86faa8e3015c0298e68a8df0074128546d8c12182c6d1546b8d1246fa9e8c04b01ce039417b93d0a89f513ca35867f0ce22feaa35d44f180619e4669544f8cf61a0433a8bf8a88f511ca278ca30cee32baa27c6730cfa3292a23cbe317ca19bc5ef543d89761332842c061129d4206464932ea0f312640918252a0e30e041c187fca0d31e9ca0c5011a0d2404472e5047a2b61642808d46b08be513ca1e9011006604140508fa1097a4524a369081287a404483880190092511c0499079119a139c9db8873210a03340c580b1208d51aea3584d0a8db17c4269946b897a3e840508e5ca8d312f426754678fd616f2a32c16b28c70a14042546184de020c00c829f22614886253922100f9517e02b844ea8bb482406883950b1d516e3df858ea607157498154598d5e0942a2bc27d22d95156481858e920f22f4483543da89e01140418e5d015a50f2a29c883120d513ea278f08a8a3216c03e544f814e3972a26c43912061622838d0711cb951260979184a0e341c409780a7230a3c22838c12f20225124784814720e202141429069a0d202b472e544b84f20212a24c1452021511e022804920224cbc83c54458616038aa21c055089d510600c80210ace058424d812b048a021aa1fc5f1099d50f61379068a87702dca1cc37b0255470e18391c3020d50de3a48782a86b082c32854338f4217148c45431805a488c10283448f471e8c3d2849a88db18dc026846d270950be215849aa85b1ad496e542b8f4220cc3ee54298e9a1e22908c79f2421509e1f8928ea84b1d442c287c2a8470f2420f533980c24ce2a10c79b0fd9507e3a883530742480aa0ec7670f4e4a3c19583f9233e0c6aa0dc3d72425506608d8384a82f505c5f28be10cba2f7aa0bd4170cee19ac65054179956198465254158d521b7aa09c7a10ffd504600c845aa4a71564929540f8ac2131424d53dd88524f72a06c6050d05502e341884f11b150263d38250a80f09ac0de84990ace15948ce8251053a4a3aa02c40310054f6e2f993daa8071ed42d15401915a163c9ffc6a50f6a1b7a9fec4e326c14fee2d285ab0aae1ed4456892d0da1226e023889aa42f124c90b85d308061ff29fcc6a90db54fde44988a0a7534ea48c753f589321b729f9c5670b494fc624c85a4a7df01748c153ed808a059c04353eb89e213f49b053e9891a4f9e8ad8586a7cb1de434e46ab8dc61b743d186aaa7c718848a853e1809e189c22353df911a24da9eed1f70d4e23829edc7cf0b454f6626385d4a7af157446f531b81624c6a9b2d3650e854f562b6819aa7a71aa438053bb8ed64eea9a8c6b526a14f4605a8344a79f22240e753cd8f4e4a3a9e4c25b27914f2e281847725594f2635393c127494f1e98a843a831f063c04953c5804609329e1c56b0d72126a9e0c5db115d4efe021860f0879238646b88e0a77b01140ac8080a777079418d53b982c202029dbc49d09ce4cbc4819316a76b1ee42f28590a7670d3c3c253b191ca23f2966c18b25994ebe2d385a50eca1e8c3a153ad81624e329d5c7ad07fa1ff29d4c3fb02554cbe020932e91d3489498b48758512020a30cc5710ade1862314c87511d1186630c86290e854e9e8ad848ca74b183c89e53a38bce168a9d0c86500f944f6353913ca73f15749c685e1226e4bb29cec4b111594b5604992d501294e6e1b0831ca6c74d8c03e539990ea241a9cbc4f926c14e560de827703d94a6e156929aa727063c0c88344a5ab0ffc96a53178bc2) (q (ReplayFast.packedGroup 6 0x4aab0fc0f70689585e0de9616ac3b234c8fb561b805a02d494d5619812a123c24984c7005a094c048812181f60482b0bc27329c15856139923eac271a9c9655611804e07a2b07c2732945576626195d8ac1b062c04b5337826e00dc08280b1266d4a7e12f929ea503131c0c59280ac174c0412952fd82624bf2b03c55d2c0d22f645e8936ac1300440685607826e16223fac7f50bda17629e4c4272791581605b815b01c9580e47e94d0abff06f4aff52edaaba15642f0814909ce4bb20f9c22903e558062b385a8abff0dec139824a90df04149d68131016221baafec5db0da516ee0be855f0b7557ee03b855f11024eb2913d4d10f7e489aafcc27929fd2136459884cabeb0524afa55f78fd63242afac4e7262d572603b95c8ab5315b4ad455f38c1e096c36755f182c604a2af7d47f032d04861fd8121032d57b6a3e85a50fb24aeaa3ec5a728fa16aa9c8c567272157ae153809707ea0bb2af4c1450266053480241d983ce07629a3c01b268d579e116830d03d517362e6845cabcb05dcad48172abc7128401e81412bbe57868ae807c831f01740c755df8aba05042c655dd89321b7a96ac05f25a9576e1538096abb31df43bf806108b9481603e92050871575e2ae85591c8d575699792732605574e14387db0dc557461439514ab9f053498b55cd8db612642d155cb895a510aae4c55f1159571e02a958cab8b157c0be811487bf0bdc17c83deab870bf417c812aab83024c0c292d4ab7f223c44b8298ab7b131c0c58092ab7706f4ad755b991ca16e2adbc64129d556ce05b815b2b6556d605b95b380960c4407555b18ae24d02ad7c251261e0932a51c04b0622528aad6c4990dc1560e25b9582ab57007c01581e8ab5302dc09655a78ed60c6aad2c7270e6e18daad1c77f02020d12ad0c7d128254f963be93e4ab3f0bac1768365047556760119130ab371abc12894d726b156661dc8250a5a712c4969559788c210eaa99c64129b71c343f58cdca8eb1d8c31b530d84d2536a0e9c03f03a5470e1a691c2a5f7126498652eb80824bea90cc4a325d5303e03b921887470e8c60741178272045a989c04326254e7e09b939e8d7f122c35f4199869e0662a11c81b2a6541ce130907297cb51d45f253a586ba508a99ac0432669498e24f93a4a48f010493149818992491a4b9c2f3130107ee0fd8972aae309ecab8559587ea526a4a6c65b129954861f69520a96712e4a5954cb84e6532a9e5c04d27954efe24f93bea83b0efca0e5429869e50a2908c3ed242114562b48514a52b129494a5209827a48224a9c66112a54b2e24f92cb087554ae1e5952aa9af1abca6b559380924ab29bbc6b726ed1b361b086cca8371d9ca0d51c58eba4712ac8c4930dbd563e35786e081db03b40f5558d88c247daac5c4712aa156262f884d4ab0f1c2c37955858d5e1b7aac1c46f09a1519e2ef9466ab031ffc380544582165112abfc76b0c61253e216894eaafb0a84a6c51e7a3ce1bea88dc5fd0d16446aa70c04b29c155ee02480868fcf05743f355798bea1332abbc5f128d14e9612d93a4a74715849d155758ace058c2d453b782924edaab9c26d06f20a7412555718d5e0de4127556f8522020a88ec4b90bd24472ab6c5dd28d155ae31181ec9d0b1904494424184823a12ab4c9591169559e25f849aaacb035401645958b2a126a796c6af0db9090612080a71e59558e898809705d60bb402e83f5046549762ac858c9f8f10bc92e4241814202b47e34119810611bc99c8241023109160b08567097a0204042801b003e04ac122849aa75b04c49d655618d6a093a9bfc13126fd557e25b846b09a1189e23a8626a2cf1ad48b346278c4e4a9aaaec4290ab212ac456555b8dfe1bf420186b30b961ffaaacc6052aaf11cc8b9555588ca4f7284dc605087d3f1e7e394612135533631094ccaaa71abc1265551896e1342980c1232601553e02484fb255955360228086aa9712e4269539d8ab24e72aa4c46523ed551e35387070d9d551688b928eaa5b12f404b4703897e131432746fd8e06124c37e4199aa5a06649d95543816e049228ec51d0ba950b6150942c8f871e743e155418e9e1e7436187c0a5571d5c1825299a5324aaaa9fc5b3295954f63b680df273525360fd86eb129954ee3a4867728ef0d643c2435b86b651daa9cc4ff063954de2a180e2aa6b01bc11155338e8e19f43c2553183ee0872a97c753060954b63a68302aa570d74a94c7670635549e06d816ca7031d349c05525880220023b9c79b0ee5548e49c8956aa431e7c3b9551f86be1dac0ef831eaa3b0fd420f551b86c60c72a8cc3630ec20c6aa8bc7d10dbd54563ed86deaa27129c03e51d586d220dc8ea551184160ae2a87c3cd0841543620487bd105d542e0b594fcaa13146c2e955078ace50e2a82c7d90e85540e1a2929b06f2092aa1dc15b28755406184823103d153fe0af8084a9fb011ca7e428b808e0a2c04154fd8516021a842c42d210953ee261806122fe11640bc850f0b750c661b08318a5e712fc97954f98702092aa7bc05723ed53d624b802ca9e70aac99c54f184c601f2a77c76124254a0e00c9282a9db008c31a845aa9d712b4a6254e98c9e195439b926724e20ce42b6928ea9cf02747e854e58bfa193aa58c4b72961215642a8070a9c7002408954e1862207a2a6fc28d0d5e) (ReplayFast.packedGroup 6 0x5aeeb3392d32d76382ab76c561274649c48c540bb875e029c05d84bd053e09ac0de80972262092c02f805d07f65b84116822f2d695bae02891f6adc30a7cb7055078176029cb3e94c71c294d1e0f5934705fe5bac70581632a0d5baeb3380b11c320344896c4e5274502d613480a711760ebcb0b8211013a02ec1d780a719e233bca1680b51c3e59f470a40bb814e02ec89656e7829a051471756e5807a128421d88d1013a219470b814d00f9558e0a5814d1cf522ee04e8e10817722ec05d4e5d88f25622174c41f05dd02ee1d7822f007a128413580bb00fa217c465843b0c0a4a0c23c82e881770ebc11780a70176052c72e40bb825e0ebc1358575029604cc0a2809d017522ee05388bb225b027470d4e5d829a051471796171cf522ee1d781bd285a09a405391af092612e4b549325013a384470f8e19225a532c7108e0b032a1c243f5817d175d0ebe053803d09425b9425e83af0c1210ec46888651176099c965807d0296053414f91310046540475196c11cf522ee01e84a1075e182421d88d110ca231c46996e5097a029c45d807d029a540472c48bb84aa0a7c97091311cae008c02891f7258e39821d7d6e5014e00f42509563075e4564468886500fa052c099814d028a22ec73f8e491d3e59fc71948bb897a0a7c898802300ba54046878d0b2dd639ea1d7c0a72dca558c72e80a719f633f4b72803d09420a7c898802300ba5b9c03e88630bb622ecb758e532452398c20596330f760ebc73056eb84da55cc11982eaadcf052c09981451ca638ec71296e384da5b8aab1c4bd04aa099c72e8cfd19f60a7cab156e5adce029c01e84a12dd201f442f88cb22b25b92b74c0a7029604cc0a68145013a384470b8e092cfe382ab73c0a704ce5b9604e8e0c816b06f4ab99617044e02d2b4cc4170bde0bc41089698816b10b40de804b2c2e08b41a28063016959a625e9500ac4b511495e55018be2134a475c04b2c4a008c02e88eaa71f08cc9c75407897a46ba914c4792971447623c9498984b11e489c45218c0a48ca174c605045e09ac0f582f72466012c0de942d27ca1a7c3518c250ec20d8c36180ed184e55cc8ef83bf05d2094414d84930d6e1ae41a291210e86148422c4d6b8bba13526b0c2f72cd103fe150923a817706f407f8f6d1ac23d9c7b98d5f2ae602ea07fc22f037a012ca7092291ad63ef47c18d6d0c4a501c05b87e727224d2c7e3802d07f603fc88e819a817757fc1bd8567053604ac00d80bb2a020d12942c2a125095b8ea1d849929b15b8613582eaadbf151c2d556d7adae4b1ab6ec7bb08160ec2896c25504d244b420b8e10adb703dc08656d9ad923acc2308e9aad93119cb6456d7855648ec462826d0f5a0e12b6ac2f905f6094a965c6a70c121c1c9654a9595a601a454a56d388de116ab68c6a52d9558ce3dd9632ad9f07e4a53c359294d5b363079652ad970a7c96e56c988c6441a86cce7f08c64362b63ce9f01363f92b62c4b311594fa625893e8ad871ee4b1956c184da4b1ab5fc8cd10e6034ab5ed42d20211236246858fa2b6163ab5dc2952bfd4fa63dc86a7094201cc21385df0ab24e749f4892d2d7310d4b5956b7877e0942b5acd1b1a320d12b59c6a70e121b2ab58c6a70e0e1b2ab57c60f0c124042b56c49109a10ebe1d7923aad57156473e56a984d60942b53c7090d4e5a8ab52c60f2c564562b51c7bb2d430544910569f861a018ab19c7092c6548a60259228ac271c24b09569d8ef21dec424569b80c6253ab4cc6a70e0e1a1436587810f6a212ab4bd5b102594c360ab930cad2b146c25f85d4ad271a8c35085fd0c711b4e30786d2ad231e44350568f891e134a8f6c4fd23d95a362fa943cad170534949c7b925255a262b381630b4d5a1e3c886a2a56b17dc95a476f8f1a0c5c282876e90f717c443d528984a6499c9445685804649eab41c1392cce514292ec5e124b95a060b485aaacff0dec9c8549582d252528b1c6a70e0e458ab3ec6092cf9565e250803d0c12565ab3ec4a1007a1c1c2308e84a8b7139c2ac945aacf7008400c80e8acf3054c3dc9220acef181434d525180964942ae4c4ab2b9159d621881bf005959ce1058654ace3159c096566f8ec618e2b36d23f1ca159ae35c824cacd30d741a252eb8aba4baab33c4b12b915996282831701d11be637c869ca8a75984a299302acc7489424056618aba139c09e8588acbf0c34073565d8efe1dec2eb565b84be1efc2405659906a4682b2bd53d063a1d9c2d5565587e610728aac7790aa5004601b81050602051c0089154aca7127c21d9651a2f21b4a05ac0b50059593e353939c80230044065564d8d4e12b4456564b8d4e12b446f5649a65e466499b564787ee2002b1cc4f52c71591648383b0ac8701740cb56418fd632c2b1fc04502ca09e403f563da65e139c0a49047a08e2332b1dc17d0abe16f2b1cc0b90a2958de1ea80e6ac6b10343f5882e875f0dc41d756338d4e1b42b18c04704ea48a2b17c30d28bd0c260de8273061207c2382c4c90ef61df415986b50e09589e353870b2c4d48c625692308b7701dc2af934f0b7548c63209230ac5b0f4c0f752318c121c2c353849f08764b2c49488cf057a48c2b15c8cf0bb6120298dc077263558a68e98784ac4f010c307825b2595589617b82fb03dd588e93993aca663010c998562182b6)))) (q (q (ReplayFast.packedGroup 6 0x5ce620b87e4ace30be417e967083a300fc0e85737850a05c207fc2fb05f203fa9eac333066e0be417e812527aa570a9b7c47726dd5cd617d82f904e25162b99c2ab09921aa437f573182c25cc2940c56d25015cc62b395c2ae5f05ac3ed829107bd5aae072836101d54d4e30f9352ac435aac73d437f816e0dfcb105719829e5c62b96c4e52b65111e2ed8446ae5717fc328572982923cc2b93c51704591fce42487f30e855876965916300025874496548b8c3e522ab81d70311b1595e28784e2849300ac124849a9103157c44095c4ac6710644255315a62a5522a01d6bf087108b605e822c905f1eecb19882f121224ca9ecc3612cad4b6e2b6818b27b1187605e8514888f4b6c02784470c0a187436592bb280557362f987cf2b9a4fac36d554980aa5522b82c29f04da0dec125543792b250daa6cc17d275a157cb8248bd828e0c0413287bb117949261bd94d90496124c92457258c425c8c27996e4ae4711dc310843ea817118c30686410432502cae35555816e58829d0c055095a555249bd3a1126d5b0e25196c2ae434044b8fd165262a571ab8ec7b92d655b76320870708ca0864305940b29d553fe14294fe90ab119402a821910aa47da45ed6dd117a1202b8dc35904395c663df85908023456446688730c1e127c1328010a7bf1c243f58ab092571d9c190473380721cca367d3df0d9d2236341888d125553c601d94f0ae2f167cac848839106244ab8acc0f11f95c4e2499354ae23002c8fb570f93be072c4f240cb807e051c18080caae1b22f4b6e41d186020742b85c57b086d24f649d893d1192235c21d800123ed44263069108831f131c0c757098e6218da698cd331a620d12b83c29f268551d621884970dbe51d436e570590fa242c2de548d896257ea742c60d1d094d7e09a8f28a6634cc4306948ca0a704e482951e981ee4d7a802c72b23d14006800813f02ae4012b81c9430de14f6e27f93daae031f6cb4455058fa65a223e6c7cd2a095bfe0968127076e0f0417856fd84da09328dcc72f23715bee0a6814b1f795be60a681331c8932be5f28caf195219ac5f156f788de15b46bf894f031a018ab7ad3d502555bce1e980e8ade318f48b34685838e1a12116c4f109c5089e1168227068953e614e94f8a38f13fc8e3534b8bd6552a184c09d06124d2ab77c2f904a10c26ab98309013a128401e80a71c124df430286230c3e10ec46688d122b621943998e0d19de33c4250825500f6098c3578e110dbe57443da87d10f96385c7108fc709ce494c9ae84b91c3156d635795b4addb5024ad74309813a0c22b75c75b0fc10c26184934aadcb0a1c37187d70d550c26ab98309094200f472e8479223a52e40538e171c3238840a696bb00fa384401e84a110be232c21d860510c2456c14393210dc613343da85dd2bbe0534576858d02b615647c556bb894200f4af0c1572bc25a663de9252ad2b17a4aa55639893216a26bfc5eb2d291a5e0e0825286130274b1c804b0d2e55cc184838704aa35f46bf94d70d5e467c0de829b0dbe4df43b187a729ba3f1cad780b90ade00b424d84b700ce040c27a84e2ac731a5c184826320211a5e18482632ae6027434b80a71c191a5e025822f0c4648ca184c309013a1a5aadac37b0dbe1f5cacd46978d2e4d2e0538e1a8d2f56d4ab9809d04aa128401e934b014e1abc9be86972ba21b7c3028e0b1c2e1ed43e8843b0aba388446685e5248556d6ab9809d04aa128401e934b014e33c467786af26fa574436f86050c2a187c70b87b50f961f4421d87431c42233405c85e522b60bc4aef858d0772382c2ab9620aae70274ab955a38be24b5ca1f52a58bd24a92ab9c0b5014e38729b2c1c301ee4d9234bd43b26fa124434b84d0a9a705eca695563853a55c2a83c56d28754d2e12a812f0d5e5744099814d1f1235dc6b9943b016e4d2c9fa856f23f5528e3ed86e097eb58e43a14bef8d5e039ca0e8251004e528a5e9cbef17ea205c5e954a3803a0392154c2a905d60bc41f9918329354e4e135829d05d54d1e1a280bb05de22ee1fb870081770a9405d4733828a01f21d7c77d0ef21a82154c2f705f607a205dc2a9068902d6250803d014e02ec304843b11a2219405a83af00fa0274ab1814b2cd238421d7c0b5007a128405d86090876231c46983af014e09a4a168e830e664b8414f8e792dd644c2399c269016a0c2605388ba816b00f425080bb0c1210ec4688865075e029c05a807d061212f49a395012dcd0c2601e84a10176182421d88d110ca02d403e8133028a04bc04e83af014e5b947048e0b09fe56d205ac3af0176196435d843300f202d4a519507097a09fc14f81bd012e44c412695ff049655cc00c805f00ba1adc0b782f9032e0c24318872506261d8ca81841507c10c260de830903e20434ad1939306261ccc3bc850d0bd6153aa83d6690169528e05a83af01764d1e32c86bb086609fc14f81bd2c2e528c898824d049608b4113805d0d6e0be4a8187250c6102d61d7827f007a128405d86090876233c42785db014e02d49a3942d013a382470b8e1f276e5ac470c87b92d3238829a3c0b5075e09fc01e84a10176182421d88cd10e6233c4a185db118e196405386bb0866109c03d809d1c1250b470f86a72d621c1ca8387b504224d1cb768e192cce5aec7058e210bea5a22b76c4b92dd9) (ReplayFast.packedGroup 6 0x490e24f91592baa23342459242abab010cb66518987ee4624bc48802ab771c9c39b863897632eb45c586ed176155463338bfaa4f312f493c9130a18710b4861554d89465542866d0cd2a9a2fe432e8bfeaa9b19dc3358ccea19b19f4331866f17ed432625d84cb0d461a6c1158656a18712dc24d50bb8f3e1bb43f6871d2163251c4bc50a98cf2072c808504f8bde552a813c1652a993ede19c832b04693c7e0229142889f113c9a590c29ceb1c0437d820b0ca5113e73a844f204e3c7c85880a11f6e5eb408cc04502313c7e22790272b763c7c85d90a9089e409cadd8f1f219243340228083277a58fc827824100ee5eccaa8c5592c9a580a85dd175217542a6add8f1f089e409c8ba90bb093a4e1485450c9a192113c81395bb1e3e432eb1f9784a0db11cca4c444faf62113c85480c100924634aa78473293242ecac990c309ca41b48278171016255bc9cf84a3219541b622790a92a9e42ec23994992186564c272918d025e45b40af8241249e41b4aa881051ce9554601f830101a621c448094d12f65113e22790c99f6e028473a444f889e59a485d444f9cea4d2c861844f276e118caa890b0889f39d4bd8844f027a055482795f90481113ebd8855908be4cbc46388d309ce1274020944d08f211bc86490b12f560154255844f209e16ccaea57b589fa4e8abd8cf1f2b77029c73a51258d5e56ea15bc2b722495536148954caf5b029c78f57abaf5a5eac9de9027006e119cbd8808504f2095412083012662127cbd9c27d21955ec601b812f02c2057c85d8241093a139c180810528055ebe8de923aaf5b0864bd5d24f20d95ea63b4850d0e7a462a4a2c92112895e9e0fb82c300da088abd2c35f2a5154e61b19538ae4f0bdc1af8344a64f0fd40cd51f588024c9a61ec1db2a3130de41891e487070e0c9444b878e9a47d49d94b819026205c6014b7f96fe30dc5c085b718892dfe61e8b7f0b622e1a61ec5b30b6a30f28c8cc9323225c9c648506b865a0cfc9c2810c9e033a04780906b1e1d5d8e13e9762ad535aa4bd1c2132e3b086c80856a99cfe0854729502b829a05148155453893a514a649c7e919255996251971cac3b1184b0e5475885651d295ac47925691dbe312876eab9310a4ae45661893a5982ae7c4792d0d56a6025966490df00cc43754af84fe52baabec4a52b9d4bae24e92eaa84712ecad453a9816e4ea2588c759162117261f685c8845b158c11653dd837a5aa29d7c6b52af94bc61ac9422a48f127492346f589621bd284bc07725e13f0e25693dc9e5712649d74e819d023cac05690969e57029c79594611f855e863d4849aaa4b3e84a928096888311cc220579f8bee50f2bcec4612ae53f0e7e180a11d015e6e2f7946890ab00d442a55bdab7a05c2bccc5ef1cf9561e35384b12b0d5936214964ca10b11bc84255a98856496a0c6c18d070256a29a9c61526a55e5e21d89030b194fbe91782b527dd5e5613e86af0106126c00e930104a15e4eb7686e0af23128c793c6a7278244f273ecf27015a39f2bc7c25b039d5e3637d91e725415df62068240a127124c36d4fbf8bee1332793d0932efa3efc793578b88be52e2bc4c4bb09a53efea308e7d01423efabc3c4732b254e160269384af0b12f493d86b50566008c012849b012e4c0491d5783809a52dabc0c1bd2dd95dfe23a921caa9f11ccaa7577d814e39f2bbdc5f509a955f6136957cae171824353849f084e24bc46488df2e165ac2943c273250d578e3dc95e2a2bf054c8af9294aef35de487c91010e324292bbcd77921461c4c85457798e2e1c5487e54f182ae53c2bbbc7070c821a9c25686f2ac5b0edc1285073ac5a07b2835d07320d55dd612c826121055dce1fc8250aee35c9c8c88ce5ae4e3392649cc9323225c9cbb84c93901e205c4048c9299cb208c67257279052204cb935771901e201c6475727903e338a784d7271e115dbe3058f02ae4f18243068f0aa70b11cc9c255f5893a57d2a20c42d02c2159c2f89727093651049d785ff08b55cae032972aaedb13fc2f89768aed7117c05a57698ace05742d246f78dee082cb95437f8ae20dfaab3c56d085a559abb3c01900ca4c8c2215765898e062c9408243012d4a7e35384a30e164a7aa61c4b9298517660c585d8aec7020c00e95aeaec30a443e89414aebf00dc21d55df894a577abaec15f29f9180610386010ca5586e0de961a963319f49d9422186064fdc1104b11869a031c1834aeb95d6097412c906e95d74234131906287472db45b4881116a10e7657583a3073a2c441c58b12873b0e741c88b18999b5d74baf8c83102e3332bafc815105a3252baec829104e203c643575b80960c440f840f981ee03e40494eed9e4a3b6409e8eecaeb312f496252c9812a0ffc0494bd997b23d2c0a2903897b305240a68ee08b931e7c1b945c18b92170424d47f58f9e505226fc4c50fe903f626f80fd017d2f1e0b092c8978b12f426942c7858e0b7c1658bc4858f2f1c1638bd8aeaf0fc43d9575585f60be4135824aaea70184261845aaea33474b9a8cfe9acf36fcba58d66ae9f086410a8cfeae9b00dc0208cf2ae970bec17c9350ae93200c42157478c421b6aba2c27b28b30bec17c9458ae871b6431c574184ea5ceab9fc15f27a95cf613c916cae770cd419982fb05f2092c12886b50571488e21580492445)) (q (ReplayFast.packedGroup 6 0x2f461fa954325312dfe59b8adf0cda2d9248ac1d50a42174432c836105ee075c0f28a73288e447c3be8fa7040e399422a86530caa019c35884c9268d229603d83971a79148629081d585ce018c17285d103aa092a338c4c10e0212649a6926c841f24543388cab0cde32a2090c605041e0482290c5d10a42012c7d345218a4217420a1cb7f114a3b540a18ede914b04ec4524b7f82a240021d6c3ad159e2b841cc8aca875b175c82d8b7f075a0e5c5e846758cea505a33cc31d0e5602fa2e8c36106361c942e8918f1ac119d65fb865f0cf219d46004bf797ee19a43368bfa97ef2fdc3408cd0994332846528ccf0cf63342652c6690cca334a650cca51942198c65146718ce219d466c518f86c2196411d83f706c20c6c39495192b4e196488f86530ca2130494245d186c20c6406a80dd2a32569c03185d103fa081c88f509596ca198456f506badea049258fcb5f163e0e645794207840e41aa2e8c02b092e174417282528ba3447c10584970056094a107c6770cde275a090c9d9150219cc539406386c20fc409083192b4e0c6ca8c80dd01b61c943938d61284e070403185d10cb2425414d91d3091e009424a8497231e0934aca82e71d9a083c0cd896129d1474e0e080d501ba39940fe820d223f433488f8cd32aa2334284ac361083517461f883610ba2106a031c36105ee10b40318e649b8716142c18a4e8ba30fc41b0812106361c946b087270536509c18c80dd2a565464a4d85d11d9a066c6e1506b841a3992766c1c11d99370e14d81c107e2370c06d918f092a399484a85f71085370e06d84970932370c7324ecd80be58626e1c05f0336463a2e8c3f102420c64a4d836106361c946b08727284e036cad392390ada463c2e8822b2b9d17462f6831903820a6c9a1952b2a3254f442185d10a9a117cbd9906b1af655cc6c1ce8d01363f3a6bdce011aef028476645b5ae361d1c2da4be39ada2ffc32f8be29adb198433c8ca897eb2fd46b686670cfe32826b6cbf517be19945fb4bf58cb619cc3388be08b6b474c3c1412186c20fc420d81bd04d604848dc829b2cd504861b083f1083606f47d38317157616d4a9e82f71ada077c09096e1033504861f8949b024217b46bb412186c20fc420d8fa7062e2aec2da82f71ac23f1c14d812125ba1adc5fa4d7787e20d8420d8abb0b6a4c041a081bd1f4e509c6bb97070d5e066c91b9567091e019c7324d77aa7a0fc41b0841b157616d49808d7b1aee526a6bdd2d727e248dc96e829f033535de3bc8fa70ef60c5c3f288429adb106c135949b01da0b94113919f25ba1de43bd8d6d10864fc43f24d6d8bee526a55dc36101b604322dacabb06c20fc420d81bd04d60a6c7d3966b0b6a509a55dc36107e2106ca4d8d6123721c94a13831d24261f9c8c7826b093215b48ce8281053e2d1c6bd883f2bba2aec6b68d491a7a34ac6aa817f0f7e2b1a6b6cd6d013a35da6b6c09d1b0635b413487bf15f535ee1408b470ef61dfc1518aba968f2d1c6a4814f1a792d1e0a6814b1b852aee6a6809d1af516d61a0831705ee463c24a87b10ade16d4732874303ca08349bb45b5892a1264732820923390a8e15185b5168e16dc5ab45b58b6a16cc5a642a3957a2aec2d88ac88123017c1518090a76b1e9ca13509980724c3284ac021041a049c248856d0dfe4c92848c4a3094e3cc2847cfc31d0d4186079835911e52bc65788afb0afe2bba7d3c361021904861f881bd0336048402f802d00960432787c1d92b4d399606e956483fb08040fe48b39166469a2e4c8b10b911fd67328fa7212241847d3909108be3994053969501423c3c3fa8e7ca0c355dcbeb504989464ed27d3ce652fae41248a78e7d1f4e3992824d0491e1e029c73250498aea493cbc29061213241b4846849d008656f412a976504fa412474080770aba183c847843b08be5262847c8cf118e176cb269163211e562c84a55bd810a020c00c80452b795f762f79276afb71ee492957d98bca1ee464e501988de5262147c28f03d93e9e22f80a71e1e02843facfa708de423c239908d08f2425425e87f521224edc80c804501065f644b18240afb34edc80c9185025e4ef4824817d0ab2178424e84ab2fb216f448588ff252609f474057d98fd65e1484c57d584aa1afc09780848dcf1b9ca6247f5afaa39943fa8e812e3e4264bc297d781423e9a3fac27d0fe95f56aa7908c8feb1194bea95490fea1aa484c57d5a7da406446a887d010a05849d690488feb12ac2d69549298a426431e84bb0fea505437d91e728255f4e250843a8c571abc13b94d7037a1b7436f862b0c365bb43d38fc70e8615bc24d57d186123ca2b99c6a9056a0aacb99946b012e1c0489586daaac30a84ab057cf83b65e920fec1fd00595f363a4866f0f095f2e3d487faaf9300f40ab9362af8f07fc15c516fa2de0a5a49bc03d094e24dc8b157c588ce02d28abc4c922ad5f0e23a913881f746f4201819503364a8407d812aaf83167c1e887e2af7f1abc12757bd8f6256bab8ed7bb20ca5c7472c57bbaf7642d41098e9eaf77085410c8e6aaf73183c30590eaaf6f17dca5857b3808a4522bd8c5eb09a55eb623a914eaf5730447e880a12f552e86bd68c85034a2e82bd6c1b7034e2e42bd5ce8d0c16580ab66c73d0e6e15ca2c7c58f12653f4674780a11fa1580e72a80a11f31) (q (ReplayFast.packedGroup 6 0x17cc2e89449063117461b093bb011e23dc210884103b6151c2e84975825e4a64b1c8975049e48b41494975a6664eec36f48f7825e19141fa860300c654f41b08fa72a8623dc94c85ab27e248b4a944921924216042c18cba924332dc2c28cbe91ef04bc8c28fa68ba3511c35185d082a3054447b8e6b1bfa027c70b48f791ee055c0a98e2891ef37bc0aa8df682a305440538921014623dc0aa8eba92431fd40aa8ed682a324843fa901f02a23c52490c0a9014654b476448f79bee028ca968ec28cf32fa42c28bf28c8b0d84047841a8c07023c1b083f3083517ee6a68d17015236e22d8c3f5032d0e8e5b18f52862f0fcc1048d6083ab0d8406a8678811f0d84047831b03aa1c9ca959519062e151c4219189062e151caa541d5811e54aca8c8c4b0c060c5c0ea95950a8e14d4a4d83f707460a8c2eb847922210aa65aa881b100e2db20ddcfd506123b4a047c08f1f4e06ec0e28c4b0c06075415d80632a7a0aa42d881bd1cc9023e031808f05530b9463b408f9f4e03749198fa7062e14d42a380d501ba312c82d860300c60d849dd85fb04120aa41068645011e2452322d65d0546345c0538d4c8bf7018c63b45b39d4e029c7a945b19336269c2d8874b17e2529c0fc89ac8b6326744cd8cab134d06ee7d38c4b0c060c5c0ea80632a7a151c29a854b16a62d245a08b25037608345b885b10b661c843aa8b5d03be2b7c63c949b1ac220143be952116d22d944bb86e903f2248432245b380c631e4301806318960c5c2a58b25037608345b8879f0a8e2d4c29a8b490b620bd4a9e8b4109ae1ddc4d980d506c2526c6b088050efa54845b2897512ee250447b85fb2a7e2d7456293bb1e1e077c48a808f05d506ee301806318960c5c2a58b25136654f45a085351692151c5a980d501820ce40dd949b1cca201402f8915158a03cca9f85b311f625eca908b71106a2dbc3a8857f270d312e62580db02da226c18c4c4b862e018c7d380d501b604ac2488bd18a8e134a301c31703aa04bc776860317a2414c5ec4bd19896018c9c88bd08c07180c09790009897180c09790011dda075462550538a8e4f62800c2811f0701fc06e83189ddb11e418b4d3d826e3e0a0a1c1431a7a40040a990529a7b050c7764603825e180c69e905b20aa4a6282dc281230a0c6282ac603025e0c5ca9e96de9a7b04bca9e960117a30d84086812f00c60d8417b80d5230a2f445a384131ac1180e097806306c21d9ca9491df050603543019391025615c43f24603825e0d84a94828103ae34f414181e523be1d9c17381d52a7a0bdc625929927ca16949f884950f4a4aec3ef8603040e460a69ec547062d33460fb94a6995707dcb8d83590e9652925b1cea701363fb24d2cae100da2ce2209d5430256269448a4317aa7a2d8c3b383170632036c6558412995f2bbc58e8399168532aeb5685a89953201c62886c919a532967848f34882713545b1876b0ec21ca420984d1096e4322209c3170632036c06e92e9062e07545b1876b2a7a0c6406e844508262f9679a8b3f814e3a32209c31716c61dac18c87610ece1c9420983f3167d104ea9e806303aa035406d841317a24a646b0812b20d61244948441388262cfea5c949a88270aec1f183f708262f945aa8c7b167e2d745ad880f16c131ee59d8807166d0c5e5b18361062e043263cc3f318ef09aca604c4b98964d7c77b4c4b8266052c82a4c018ef21dec42145b598020e645928aff0b6a2b3a600cacb15ca2be42dac1f70b692fee5fd90d71d012fee3de87bb21d92d565b58b6f101e2dca1d1c3a316aa20844048b5696ab2dbc4138b5496c752e45b14bf7814e3ab22e8c5d120aa04dc86d4b6386c22d8ca4d939306352f967598bcf814e3d7a5b1d49b07e6018c1b0831b05ce530259fc43516822c0c59f8b45163a203c85d4b3380be44c2332c48f09a117460a7813520b90756031953d06c20bdc32c85d103aa1de43b0894b0a96152418e92130826460c41e85ab01aa089c1408665253204ac83589a589224b52332c665166a2b4c4d28667040e2cca332c66513622b74103866d16c5199633f86651336081c56d4bcd96722c6c1cc8aec8cd32fec6578be50cd21a045ff4bbf977e2f3456d866315b92f3633e947a977f2b7c5b4866716c92c8636f95dd27f924561fa8bf6914b175c1518e7c8a431484334868115b51486569866b1665115658d8669164108363bd83f71ac1075629081d5122a174445282eb03ca0d8488f81d703c6511c22a820d177e39940864bbf93a619f453844558efa174432c82f71ac2460c1fa845523fe0354b3a8e65085a194a22ac45500ce46c432a48a5922a07542e8806306c20b8c1f98bf1223e1dac18e921301aa0a045df82091ac22f3433e866b18ee312c4528b62979b2f3c3318adb177622945e64bcf95ba2f3c4528bbc977f2efc600866313ae0762600c9d51e1d2efe33e866b14f23c3a48ac1d5122a2fc488f876b24262efa5f8c3f30efa082c6b04bbf8ba20a0448a83f305c6075432c806306c20bdc3b5831d01aa30045fd8ca5041235842a38bf1189a2efc3338c5097e32fc463d866716ca229463c4c7b96d2229463d4bf195be06c45f84ca5994a32a433389d903b132a654081d8994b29ec0ec4c018efa02ec2e34bfb995e2f9466c866d180524562e88063122a53025fbd06b0325) (ReplayFast.packedGroup 6 0x17dc21183f507e6550ca968ad49243018c18880d505960f241d98417082224848358ad5813a029c7068e131c3a388470582672bc5248603184110622035416583c707920ecc1b082f7012224846b0497188c602d2490c0a7029a33f46828d1f04ce183c579407980f2037c03183c907660d8417b8fa701aa0b3c1cc8679082202446b0467980f225e44b8441384661a8a1bbc1fd09a908063ce818128f204920fec54b0596018c1e383c907960d842a3892100fe2b54047810d062207f423c84731e123294bb78f3683fb018c0fe8361021a0c441e583c90a8e2b5404783c70b061044165807b06ee2b5a048c341082608040484377811e0bdc23c84bd06ea358411d877d0cf20ddc56cc1c920212b5e22f957308f211ccbd54ad583fa248403183c7079201fc20880df07660d8417b810d01aa0e646b0841304020244167899d9bfa028476442cf813a029c70b4201922a065c263837483fb08042a380df00c60f1c1e483cb06c2248403f810d01aa0c444bc858305ae0afc1678679046a07fc0fe4979815a02ac6fe497598122fc462642018a8e037c03183c707920f2c490807f12ea023c1008361021a0c4477f80a71ca1080603183c9078e0f2c2c1892107660d840e281c90cf208044bbc0d5021925d678a8971814e39aa490c36101ba0432420cd35013a3592047c921011d1f0e42081c10412092a100c235040221020fec9f903f9160e57885830f86310a2c1c5850b0630b233cc9710cf2160c2bf8ad492e32fb45f9858115c123debba8f4d04b63c12452d55506fe4d02420c1c129ea094233cc67915ad1f0e2c08c328ee71a8c894869a8ce302747e94645828a40ca06fc5f101bd180e7db842281bf018c1e483cb06c216ac06f810c8b6747242d9814d1ded16de0c19452875b02ac1d645b5893a4bb22d9c13723910eb604e8fb087370fccab843999a92029c687437586824b52165c06307960f1c37141d580be0752151cdf51e32086477f420f841e050409e8ee6841f3d4409c903c83ab0ce41a094310129023e5af8b3d0afe2d3a031c361011e018c19c841a83030fac1ba412587361f0a031c08f00c654f41b082f7041a180c322833d07ea049410781d511ee549c0c0865905461d844a58537108220f42a588a50b5608f416593bb0b660eb433f839915ed0b2e32c823d059626745fa8d6d15b90a8e0c0808f0b6a0a8a2d9cad3179a2c0457682bd0fe90dde1bb909516b90dde1bb8ad90cba2b6a1bbc66b0cee2d62151c181041e23dca9381d5024a191419e86032a7a0d841bb876b0546569a1bbc181288e16cc106808f0a8e0dda2d9c181011e16cc2dac659230d16cea9e86030c8a0cf4092820f03aa23dca9381810ece1964106806305ee2efc165d2670ca219c432942a38cb2083417b81df177e46fc2fe86710ca1060604781810596083c47b9527024a19141fa820d0b66135429a9229054516ce0478420859720fc2104181811e08340c082cb06ef210c21042cb8302083c47b9527024a19141fa820d011e16cc210418186c216d49dd820f11ee549c092864507ea0f8c301820d011e018ca9e8421100a21044ba818116062ad45878b0b160e1d544bc8acd28ee255490687730b6e14c4582418186c254f41f193bb12ea06045b08b3d16b62d748f88b4912e106061b083e3277625d43a782cb16d22c8c5618b6d030225dc56e41818f3a0bd43b881f706b251dc4aa88b1241a229c3b9818106ed0b2e1b083e3277625d457282cb16512b963a783e305ea0b2c5b88ac90ee225e457181f706b251dc4aa88a701e614c45a6497986c24eec4bbc1db05261abc36d42cb8d861bb48f88979128e0b2c38d4975964e2dcc5868b5f16d62dbc3cf86ed0fda50dc4bb45b5841e23dca9381250c06083404780630b6a18144ba8ae5163e1084371880516962bec5b586c516a52d2e5a586c916a75304a404b4b95fa2bdc37691f10d8642c438d4b1f80c6180c092820f11ee549c047820d0b6a25d457282bf163d0e665b5839916452c7e2da8063024a083c47b9527011e0834301897515ca0b2c57b4975963e25d457d8afd15d22be440385c912ca550457b4975af7e530478045b5841e23dca9381250c06023c03185b512e92c7ea60951892eb1fd41b08975160e0afc5794975a982569a2dac20f11ee549c0928063163e0d84ad381df024a083c47b95270c8a0fd4106808f084216d442085b38f2214dc151c5d7054616ca2dac08f08420714a9e8063024a083c47b9527195e180c5a48ae50b6a2dbc570897515f516d640285b516962b2c1628af696970e6415e8ace95cb2bfc586839915c92d263a5875116dd25c64b8878291ef2aec47b4975857a334247bc8f722ea25d25a2c67d28ed23de7d3820f01ba23dc0404ac796de2b1c5708b4b20c22d0a562cb45167610d45b0499d95b22cc433f8b5a8a4314845bf497b958a022c5854975a4be0c6247bc0db02e1083e32283f500c6083c24c8abb0251083e55d820e8ba3159c2d1420f8c06018c32283f52a8648b418c41258c8a0fd4301820d011e018c1b0812f11ee108442085d12a860494094831d0a62006c01084910932159c394876b0a8e1c0422c86570d3602045ec820f194117461b0953d00c6023c30188f7084220fc4ba85d1025e4dac7c145d186c254f4031808f0c0623dc210883f12ea))))) (q (q (q (ReplayFast.packedGroup 6 0x108c2988785236616b4563420180c60f2c1e4808f0a7a0d842fb83f308460f1c1d9838705ee080414d820c84030fac154947708aa255c49c8abf16da0fb445941fb80c60f240fd8acd0402151c580420180c60f2c1e48b0d07662bfc3ce808f16161d1c2fb838706c21e6c4aa88b104020aec21183e306e5080629e806307922c0c0478b0b07962c343a3879b12ae24e48f1895d112625548d1868106b21dc41d98aff0f3a0bd42fb80790ed60e1c1b08201129208740e2810d0a62030458284d710a613b42fc843308c618e44ad86bb156a1f043c28807161d08061e583c9161a07d40fc820d16122c3c3be88071ac2104422741fb824a023c03183c907660f2c1c38361057e07ec5b78b2515be0fa48d481f7116e08fc14b808912f625dc48a41fb824a018c1e583b30792023c29e8201088a151c1f5838703f607dc15f878709de255459c8b1b116246a2222c20100c60f2c1e48125078e17dc15f8ae115c6201c175844e8403018c1e583c9011e14f41f5812506c20ecc2fb82bf070e0834298878503ea151c1008ae1159e2acc1f491a9011622dc11f829684031dc415f835909de08021f5cb490e8e2d0a100c2bf16362ae459782f507d2022c079916e83f707ec5938b4316722dcc5a48ad50f3507ee63d8747100e2ca43cd9569235104960478063078e0f240928af915960d641e58afb0bee2bdc40d87830cfa0b74227895d05d6224c5f88af503f2088c036854715d9049603183c7079607ec62981fb011e018c1e38c5103f6018c1e383b3182e08040fd8063078e2ef43ce82f50ee21d442c28063078e0e1c1ac844507d6060445a88b912b225bc09288070f361f14106853103ea22a4079854718451f1603183c70a8e30a23cdc3590d021e22222c7510a7a018c1e383cb070e1e6c2228c548f3717dc03183c706c20fdc1068785084607d415d84ef0a8e2dea277c68123c111163ce8807088a5092100c53d011e018c1e383b307960e1c5db8c3118260d643ce879b186a201c2778201026e4842100c20111691e6e29e806307660f1c60982f5011e30c43b885f7070e0d8410685310f0a07d46158b7d07d60604079884c89df14f403183b3078e304c0478c310e8e0f2c092844592d608064ac878683f717dc29e808f00c60f1c1d9838706c207ec47b8201176e30c460992f10e8e206ca91812484030d84031838707660f1c047853d0bee07ec47b80790ea211141fb820d0a62108c0fa82bb0f0a13bc40d820125e20d6433e895d12ae224c8f18939043a04940e28c15236a0304a504201976a08045ba44ef8ea2023c03c8063078e0ecc1c38361183230e417a879d0eee135c5c28181116a22e445f88e312de17e43e286bb021a1dac060831109de10cc31c478587ee172c3ff85b106fe0432222c751011e018c1e383b3070e111460c8c5910120fb4a1086ed0dd225d2222c81b088a25ac4b28959116248349788bc3176a1e6c41b818116e907ee29e808f00c60f1c1d983cb1782315c6198c1b06b219f43a581fb18b6203c3f689550f0907ee03183cb0a7a0f1c619808f18ae1d2c33e835913d60d843bd820d0a6230ec3c48955021a151c48f80dd01aa081c61382cb189e07ec60548f78b0a2edc6188c1325e2206c3ce8955116248340c08b7d07ea108c41b8c350b9646cc17547ed9162483447b478786b2151c3c3878b0e961d1c3408c988f3f1e7c1f688b1241a24843f68b0d0dd22fc45b34abf8f3a1b1c3e08b490e8e2d023c1caf925e22bea22acae916462c9c5948b1d164a1b1c3cd8b490f8225ac4ac92f1159e44a42a384550f0524861f4837291ef018c1e5838707da1e7c0c092112a421fb408785ad0b622ec45d68bf10dd22eaa41bd2112a42043c2d685b08a83548c3c144458ea22482209d0272af618e21bbc3f70ffd0b2e1f98317286107f62158431164218e20eac3f7106e108a0d8c041248e139cb5f40df86ee5ca476d4091abd22b5c77981311dbd023e2a4854b09a901fe7778f31027a3b6a03cc0790a7a150426a407983fa13542fb836100c60f2c1d983c9078e0b2c0fe80791f4e0c4406e844501be01fc04781b111ee135417b80d503aa152455f84111ac2024456284131e112b166fc80a11d892afe21183f707e62afc7818eef1e6e3cec788813704b61ee457d4abf957e2b1409b8ef90c1e3ba2562cac515b62bb421a8aee95b72b6c15f86c91616201c7b14abf9e36183c77f48f785ee0d8403183b30792037406a81d507ea24546b085b101225e6c21141b19aaa34d43078d40811f3e9c06e8063078e0f2403f80df03fa035403c82cb07660f2c04785eb0bee06c48a789148363550c0d88ef91dfa1ee45d3819f16bd06c609b8b5f157e05f47aa87b91eb1037e0fe8fa701ba018c18880d500f2037c16583c707920ecc1b082f715e201fc6a481d5036237f20ead5432aaa245495e8491092a07520d8c07f088a3cc477981b1293216c20d8cd4903622b942f58f4902fa2e0c5ca88f700da119c78a8b771e9610441194af183fa3e9c06e844500c60c4403c80df05960f1c1e4807f1e9a3cc43078f048363069c0d88abe95cb2d3c0cf8b9895b70afc586819f17152b5e0a481371da92b562e4895492430494a12879b18390dde0a68145205d01e61b0810d00f20ddc0fe80dd088a018c18885dd05960f241d983611242) (ReplayFast.packedGroup 6 0x37749db8de48827560c6eb849f0876231c199833705f20bf43538413209e17dc6f284d32b92124425e8d9f033604b2209c72d06520bdc3cb8deb0e12584c6368cd317f209948e843dba2720aa4a5c8ca3288e37ac3848de68737117c23384632d5a13446eb849321850c5e06e81eb235e124c13782fb2ddd07ae06e81eb016a11b425e91af062d07ae22f81eb07b6453c1cd43db99d2118c6a141eb81ba07ac67480a125c234a20f5c45f2932531c18b8455093e1aec20880dd0e7e1cb419482fb0e820cdc17b83db119a23448ad886503d618e411781e90096043428692b509de104c2ac968b014e34920f5c03d062e115424f80dd05ee07ac277814d014e01f41338cfa87b70f6c209c0a71a250f6ea63803d08be0c5c22a849f0d76104406e873f0e761cb4199832905f60cdc17b83db0c0a18e421e822f09ca07a400c804b2302043440192b5082615046c78ddf1bc204149ef4541a48e36549f48d968827342c9238cf287b7531c01e831708aa127c06e82f703d6029c6858cfb029a15642f0860f04ce01f461f88610bee456cb458d24862f0f6c18b80a71a310c5e06e80b508be119c230839b1a0e037418b9753055648d21edc72d08221aec39f863108aa33a46a7860907b6028469484bd2a0234ec35d873b0e5a0be417b8d470fca1efc6248c6f072231d21edcd4f0c121cb420886bb0e7e18c422a80dd0e760ccc19482f905ee104c1ed84170f2e356c8b5871319aa32a43dc881d19ae351c65e85e70ffd104e6749165119e176c304849f01ba1ed4b58841289df029c685445581ba104439f872d0d761154135863888ab115412a80dd09de00dc0538d4f08ce4b2c20944ef866a115419484ef04760374199833719d25ad405a845f0552511a277c26b01b911b669480a119d1115622a8ce90142501c694445581ba02d41cd844588be453a0f5c22f03d5104e07f8d5685531cb419482a888230374165839b04690fb61f6817f02fa35ccb388d6287db35e46ed817b2ce236721f5c5ed2a110e6e04e80a719dd0c5e99c8d06859711cc8a7423588e65624973833506660ca419b913909a25ab426a8d57095212e42ee8d4b046a570c69885f7270a356c696829b8fd6536211ad2e709a212e425e96ad06660cdc17c82fd270a066c096816e841b11cc26a4205853e5d5206eccff0536037410641fb8e7e0cd417d833705fa194c03394f50dfd03760fd8dbb066a0714194823519fe037439f8205062e0e6c31082cb2e461a8c29d94b1287a195a1cdcdad2b161cec199911d2272200c6df8db50e7e0cd419487351b62195c95784630d3e1e4436c844f0fd632d46588823084631f218bc1fb1b76309418b437399265dc464b4317840a07ec6dd8cff038a0a6c8a78335065208d439f872d066e562c32b80670d3e488c31c420583f611e46dd41fb838a037439f872d0cb25d3c10286330c6e1b642398659066a0ca411a8cff03f612dc26683170e5a1cfc19a8329046a33fc39d8333066e11b42fb85eb1b12113c3ff8423021a04146498aa0862f1cb41948fbf0f2d07ee32c873f0e5a0cd419486531b6219a4232879717c25e7c0fd42058cb20cd40e28329046a1cb4102860d1b5a11cca2382a9a9721e5a102d74f0cb20cd40e28329046a0ccc17c82f717962f241028dbd0d5e5d1436d8dab07122f5420e883f107a447cbc49234840b0cd40e28329046a5d3c5fc82a90fea1c1c67f80dd1ace09e410242a985ee2f2417c8bcb06660ca41c3838908362f5206ec1c50e7e1cb419a8329055236ec11b94591b7a18cc305974f17f21c1c06e8dbe859711d4310869e8553501cb9d429b814e34da11fc4672ae508ae3f585e3174508369278da0840f11bcba94205813634da0fec1f9044107ee6df86411b61077e46089590f150376ba5973a811f5abca368dca80f31bfc3fe406380c60f2c1e38079011e0d840868311270a035494e842481ab564426940bf8cf225e478a40bb81762b7c59b867f16d102ee05d8ad30cf62b7205dc6810cfa2cd2047c0bb00f2023ca8f80dd06c2151c0ef85f70a7a180c05f822b255a109205fc361011e018c03c81df0bee180c208951f01ba151c05d853d0ed6358439882048177018c1e583c72b09023e1b0810d0a8e018c18880dd017617dc29e808f00f21dac1e383c907660f2c1b081fb01aa108c1f980bf0bfa07f4102d2ad0c7107f603c83610bee018c1e583b307920f1c3b5808f0a7a02ec18881fb01aa0e6c21141fb8efa1cc41d78669082607ec31940d580c6035417b836107960f1c03c876b0a7a0c44208853101ba35840fe82cb040e02fa100c42b0dbe18e205fc0bb0a7a023c03c8063078e0f241d983cb06c21a84334810d0ed60c4405f81fb24ce18ca0fdd5dd2aaa16cc092d6392a2902feabd9027084902ee09285f7011e01e403183c907660f2c1b082f703f60fcc5f88423177e08045b789b316d208fc4048b710ef608343c291b3062e02ec10292690ffa399439c91b5017e076211fc06307960f240478b6f06c217dc5b486c707662c941f98423057614f41c38abf12da251c38f4201811e018c1e481fb17e22efc092853d07660f2c1c383eb04022b845678add1036150455f420180c60f2c1e4808f0a7a0fac1b085f703f62fc45df812507660e1c1008b2716d608fc1548b7328ee1e7c4aa423f87e6)) (q (ReplayFast.packedGroup 6 0x5062083c4d7020e21e4276411b87e6046a0efc753038e0c0c9fb8b5283af208c16d840e83434d3c2de411b85ca108a06dccb318fa0d5406d81a118d2075c08d8cb12766257c46182df11da2d744a641d79966068463481e301b6075c1e08c7307b232d463e881f07ca4e044aa88b1234d075e06d8c7d03ae32ca0d0c1e301b631f465983d30342075e65881d70c6506860f183d301b632cc63e8355196218cc4148b5f28362f9c55282db03be06842078b9707ca41a463941e3967606bc63e41d78cde075c3b18ca683af196433e866f0cc62f9c6538cad03ba1b6492640db96c631f465980db196a075c59d81e30b36326c3a58cb1073e31a45af8be710520b045a241e381b632d41c68c73073e31a43d3838706aa046c0f18cb1194e5f34160c95d035a224c5aa8aa483af32cc63e80db196a0e1c0eb941b18d20e246399069034a2e5a0f1c6d92581075e63e81b31549046e4148cb081b70e1c40f83a507420e3c59d8c6918e6036c552811b17ce0d7c0ed81d682370e1c0f18ca70ed607949dd8321065e0cac0708c9b06b6255444b811a83c754ec4aa889703c60cbc195811b928a0f9c16081f703422e5c08d819301120a5a0f1d53b12ba224c33b838706aa090c62e8a9f038a075e0d0831b172e1c9ca0c40db94960d8406d831903c6075c07a810c96ab0d841c393bb194e0d54a0d8b5f2a522cec5f381c5071a19dc5aa4b6398fa06dc64f463b8b4218ea5b0c11b07f6179a5afc3d52f9d2d761f3840e96b30fcc1e782e308352d5654f894d98e625161218c5c8e3b1bac4a689450e392d4e15e9530969f15842d34b4d8bbe401c0a28efc81334e2404c49ab869a54ba4cdc99b133e072c4d54b49a3fa05145a44b4b8eae072c1104b4982623bba5a1c0c32a5d2d061ae83c708392cf637d820b0e012cd631686dc965f05240a78ed896574f0c93e4b298c02194c218802c964f1aa437d472188e651a2309d0ed2f7241d2308c6110e42184a592c25504992c8e3bf915496431ad491d96fd224e551257dc5a92c72125457d4b1f89ea2fba45ac145025e5be40a58e231c7e4e1472088b509fe117cad148b5916a2c760558e3c916b33e467b80b51c960a1cae888b5024915962b287a30b512c6e6628cc7103e320257dcafb0db52c3e10a8e84961b1fac2588b0b8c825c0caa44b09a8fa57b427887cc960f1abc13d9514960b118cab94b038efe1df422b44f7a57613dc936942e96030cbc195819a860b032418241258fb6049257fd6f301c92bee2b1849126a52be63e8827b28292bde0b294fc95eb09e46064af388921904a728cd895e3125c01583f107e6094a577c45f0cc92bb613e801f01052ba61a78b8695cb2b4c36f4ae3891e258a570c64114612b7e13e86e095bb15145134adb901228ca56bc2710dbd2b5624b86de95a71f2c3eb8fc695a315643dc9370959f05aca254acd83820ab4aa94ac79f6e4ac255fc0b10aba139c99788c7119a44dc439915b28b92ae619c832b04792a8624e86df0dba1ed430297968e931d24a4f431981b60c6254fc1f7058208724bdc3c12b1d25e627384270b1223f448088ad11961a9498f924692ef23fc46f93ff0b1925d62ac873492db25b4729496f893e57ea4b6d46101423e5a4b5c4a30f72598cbed49658d4e52324adc4e5213525660ae85670fce4ea40cd494984b61fd249cd6ed0dbd1e763ce818092430f3420f485383fe214c11e48f78926258a471d20924e6491a460c6b906fa4a1a45fc4b90ad2126a2e3c5c72aa51e0e30f87830dbd22e626e94dc916f11cc96748a586f609440e188a4916b12649bd939691671abca6b919f26da188c1fc85e70dc121de964819690a70cac15c484d84fa554a41bc55909461b043dc85df27ce24ca3f6d16d2e6e46323f2c4b7093e485488a82550c7a504404147c5a2964bda2ffc19708061bf438085ff0ca51f0623080b48f3f0154989479bae0e0a7cace478789762f148a782ab26725cca3c2c47508851e0e3e587428e83025402e82eb2bd6089a39ac0752d891c7e38f82dd05b22caa38fcadd05be2b42350c04b2c351a161f8883f0772107a340c3690f2d04a620f951d07e204a233fc3ff2c3d19ee3a983a1060519e626b80c709d918ce20288452ee20902301c7612a3517e63b08363063d040e0819486820f03c408345ed81e2135c063851310ee041a2f3c3c527991506b8992c489df5f2c8f286de88ab05aca6a44138036049a1edc45f22710e6e22f84d0862f1b6c141863683d70a24990408f811e12f418b408fa696023c05381ea811f0e6c268873f066a11bc329845f011e104406e872d06520f6cbd9889b09a6540431b823b0a8a447c6f28ddd276e364a1edd7351aa50e6e23c914f062f07ac04780dd2e6a02846c041ebaea2023e20880dd0e7e1cb419a833306520cdc35d849f03d6226c31c83170476023cb5a8cfb2b06194c683911f08c24cd41548545118e134c46984bd097633bca7b8d20811f03740f597b32e9a127c208889b062e023c1cd843b119e213c19a832904761cfc39686bb0c720bdcac1865307b6104c88f90cd0a8a14fc2a584d309761154b8f87072596369c3428c6c88ab0bdc6ca8da904322f245f580c7153d104e06e81eb066a226c194831704761044047873f0e5a1aec31c97b32e9a364c80884131bce12ec26995010bd6) (q (ReplayFast.packedGroup 6 0x153caa4809b1fd1153e04d8fd68a9b128404d854d24a63f5cae38fe88a9b3f64ae38ff089c7128457984e302a6494c70c8e971d56145602b958c89c73a8c70b94f71d2912be0b7820f03ce552c0ba862d0c46134c25e84bb096e539425784e301362532271ca9f1f9112be7458e912a663a1a0f3c16f0332012c023801f0c5a1b5c36c860528b2079c25c83a3093659746a48d2f1a8215b40bc92eb1a65079e311862d041e05d402381e71e6612bc25d84b729ca3ce4a998f2e895f05bc26941e782de079c23dc49109a5079e10780bb08be06640ba8047003e00bc31186d70f6a181424d84dd218612f4a7284af093a079c23d44af9e923d3ca998f3c88f7127421d88c7119a234c8ad92531061079e9e3816f02ea012c02386230dae05246f794b11676079c76e439d893a15642ef94be841f02ec22f81990096011c017862d0dae1ed4302839d1ab63cec6ae8ee71ea2139c24e83a31eb2156438f94bf041e05545a694cb04810e8e00f86d7095d0e760b7954b00e605bc05d845f0332012c017862d0db21ed4302839d084e1284be988c7119a234c8ad83a31d4a38e4756815309ce156423d94008747117c04d84d32f1212f425b8fff2b6e3f821cece930136134c25e8fd486b705141ad416f8db21b5c31180bb28b205bc0ba861b08de15321add201205d05be2f585dd0176117c0cc817500960784023801f005e006400d861b0c5a1b5c36c87630f6a132c24d87a30df6155c3d287e108ba15141ce8bbf07a205bc08e83c505e2024cb4b83a306b635021d1c399154219c42fd8dd52a66371a1cec62d01be02442b794dd06b605340a28d9086b735246978151893a58f205dc19900960784023801f0032186c31186d709aa0e8c0a880bb06b60ca419a91ef0cd21c0c8df849b0b7e11621adc35b0f96078426a83a302a22bfc00d94dd0a9e19a429d851486b7011c0f0804b033213541d181510176007c3b187e109721e8a0a8c1e1074613540cc804b008e054405dc7d1107605dc05d82a986b6052c0a781471dbd079eaa48ee482a307841d18aff09aa06640f3804b008e006c30d86230dae1b643b191392d5a134486184bd0c9e19a429d852f0b3247bc15484e305e20cb41958b0129ba0ae43e587a702a205dc1ce4b3b89762cde59e91bf0df512be45f84b90f4653721d1d49909aa17740cc804b008e18b431186d90f6a18141d18f4b1dc23cd47a98559093a139ca5e92468747134425484bd074612bc6c196c70ab21294039815312f12c5627385590e3d2bfe3be87790cd12bce7168e0929ee38da43ccf712a923dea418cf3f1eae53dc765471f893a51549234599907a1a022a7c77d003e186c31186d70e06126c3d1856929b9153632994e509762cf20ccc5f103321352276c4e329b912be719809b1eed08b63bc854c8333012c00f801b0c361b5c36c876328b213b40cc84bd093616543d292bb0b320d0c198810d0a9d066636c86d7003e51643e487cf0fb6078400d822d0922467c26e81990b3614b4271871f29b9066636b86230c5a007c116849109ba186c8cf94350952066400d86050db2011ca2c84ed08be1f243e787db02ea0784017871f29ba47b428a84e30a1e145c41884af013a3f847ec8fdb10f23f7a54fc09b1d0d12be4a284af11aa2324be9894d01363a2c74995331d2125367e68fd52a663f4a257c44d288612bc70f4945813a3ec41848fce906323b44188d7a91db38140508ed0906320c47a38f3f10f31c343f594db180e19ac67048318c8220d43868cdd15e62044660471f86620cf41a082b9083e0bc2163cd4d1a8a1904a6d8d5c845b1b5c00f859509a5066636b801f0e3e159c24d84bd233e0b1c36b801f0e3e159c26e82bb00361b64023945909da1f243e787db02ea078415c8341065a537420e822d0a5a066441888359c0e20ce0508ed29063027c95142c78c4618b438f82bb00361d8c36c804728b213b43e487cf0fb605d40f0833d29ba08b4296842103320b1c1fc959a858f02ac70382c71ebd1c7e36c86d70fb60074b7644ed8f92186c3b187790a7e537495d853309c50666666819909da0b346468c8110223242276cc51184220ac6204199999a20c45ed41758db251640cc87a10ef6079c02581e1008e007c36b86d929ba22fc27684dd092215bc0ba92a123ce0ce4237946a815302a404d8fac858f086c16341758fa21f3c41a81750286449c1cec39d05e21c7c3fa44dd8976126a0ccc4dd033213b68fa919e83330664419943c833313743d0877b03ce078430d86230dae1b643b187ff0666537443c819889bb007c36b85c109ba131426644dd8dae007c3d0877b2966468419988bf29b906663d0877b0096011c00d81c509ba30dc8f2940510064c9440287d10f9e20d4b4b84ed02ea050c334819889bb13744764199966e0e740cc8b1491db007c25d84cd093620cc95088b98672194c8f3487988020ce400f845f117e13bc26e8653228d137600c84c108b2137496c4831880a301c5c088190a8a2f4a3d2c77f0f4a22e23fbc0e915fe5462319c637050618c22eccbe319462fe43368cce89db0ce43fb865081331324159809885630ac435a8253049a0de4149440f8066139c24e846728990f9e25691ce876f1e843ad88310fbd0d7e06389aa86b740ac5978f2486ab58a411242c18ada131c2ec41e3876e) (ReplayFast.packedGroup 6 0x125c8f787970eba1b6a152c3290e5a1e5a0fdc48f2de2123c24b9473164216fc04d8431085a07ec53c82030ca6048419a832d06722cf45a98a7083f71e1c59085bf086210ac00f848f085a21e417b82f906520ccc19a8dc103f6194c20f82a50716287243cc48f092e51cc04d8431085a21e4101865302420cb419c8b3d169a29cc5a9cb45083e137243cc48f092e51cc37d8879282a2d148a84b4d8136206c33e89d313b62d1624b8431091e4aa43d091d8964316fc04d84970856123c5908dcd168a51cc6e84b45885610b46e3877d167f19043868a789677112c8704b218856007c2578d0310ea2bfe0538d3e95e7026c8e595190f4219c2576c497085e1b7441d87a123f52b9624a85430a92168a26ec4dd150a2a0440f8a32957f009424782e30129277e4ef8a6914d6206c5334a9f936a26c4505c81b1365277e4ef8a85104e2a2a4efc821103a2a024d6ca4b148e202452049918ce22a244098a80907b281c40c8a12907727b44f3880f13d119c6338881710522a32419c80f13fd1f1e3e3881710462a3a3e3ca89101a2a123d2c06f132519c651c880f1469138e037899689bb137451b881b1469137641488231515114e4148a6883773e84049409b8856137441d809b08a606ec0538eb68377026c0dd84e301361964338802b0f8e118c3d247c78f8e026c8a7809d1c411f1e271809b0cb200ac22f87a5ae0e0c2204dc4e308a6026c26e8497005610bc6ad8d5d1ec61b7436f940923f5138e26e84e31c0e00dc7af84531ec635746ad842d2db219c404d8497086210bc24786dd0dbe51d430294dd25521e847a88b37093a3d9498a843a8daf51d43d094dc89c706ec15d808f014e114c04d848f1a4e3adca3a84af0c55114e21684e308a616fc36b96d901691b5e2158e93014e114e26e8e0709c6009436b842b09ba3cec35d842d0b7e114a36bc0a1245e3b4a174c49715c9046e1b2811a837702ac227409b89ba0ba441a84dd05d206ec04d8025091e10b470380ad089e0a1c91791af08a511ee218842f0f9a55d2174c0ab014e113c04d82870376123c75b976b09a106ee26e842b1075026e23d84e305d210c404d842d22420b840dd88330b7e029c75942e99066138c012848f2262134422f87c7085602747ea41bb8cb210c4215899113aa19cc33e8a6f107a29ea04dc4e308f6125c218848f085a06ec04d86d7054a1bfc1018653065a0ce417442a58862123c21682a509a25a3c329854510f11b5e04d883309c610ac87e87a505561b5a3d2c42b21fa009489886d78dae0c2204dc83309c610ac012848f0cb2026c898839b06121e9204dc4e30cb220cc26e842b091e0aac268845f013506ee41984e309ba125c215848f0c7a4b4437f82e109a2117c4d6865901370c2404d81ba935b20cc271847b0856264418490fc932310c421586630cce196c4ec883d13a52536331866713b121e624b848f0dfe29ec17088498cfa2752419c4dd09c611ec1208431004a123c2168e07106621240508ed32262024c917968f22423e847b281b3035e21e437489ad1322090c07c8a1d15760e245054879891e26dc4cc824301f2289455d8389142520ce26e84e3092e125417192791065212626e84e308f610c4012848f085a5a3c0508ed32262024c91791211eca3e8451886e9147120f63ae863289c7113c055844f09ba02b4703447b89ba10ac271847b10773cec3d2c0a71d25138e271844e88f711ec3d248318a8e264a3d2c48f09a2117c3d287c784e255ca3d2c4dd10691c0e0508e068daf10b4b6c467189ba10b47a380a71d3518b63b381ee8bf7007c041808110ea543a26ecaed249e13742dfc48f235d15363b6832089bb153400f91490856109422782390b7e17ec26e89d28bf7086c10a8e628b7f02b475944ddad5e13722a7ca7113a619f4539454d88563a4c2a680ad089d1536215854d1faa007c012842d21ce3a4c247889b245e21d48d7907f22064404b6e90fc8a9b10ac0508e9287170e2c4f0839114050e2e1c5838913bd13b600f8083079a0202271c2bb048210842038a32851f00ac00f8623051d1376306908a895f125c1438ae488f7009424792de88a73d1c7038f5f1eca5c7c7b143a3827612740208abe8137026c74942fd85422c820f3c2830dbd06660508e0082eb188c7008d770c46380498e80ad1e3105be0518f18817b0bf405e94dc8177066436c80bb28b205bc3e38175003617dc424847b2d3a14fc29984ec833305bc3e881990096011c0bb81e6841f028c78e41e78c46186c05d86d7003e05bc41f847b09361374107883d0332079c3e8804b03c2011c1548bbe841f114c32741e78332188c0f3820f014e3a7a107c1e70096188c10780a71c65083e0f3862d0c461ed4302934b167e054c273871f014e156475341e782de1f1c3e881990096011c00f862d0c461b5c3da86051a9e3d2c6a88ee11e6a3ca4a6e84e702aa1c7c2ac88bf1ea505be05d845f0332012c023802f0c5a188c3da816f03ce353c7a58d511dc23cd47af84e7073a0e8c7a941e7814e05bc05d845f0332012c00f802f0c5a188c36b86d90f6a181474f8e8d1c663acc25297d302a6139c466839d22b63a9c25c935c82df02ec22f8199009600bc3da860502de083c0f3954b095e5f4c46388cd11a6456c2699789097a12dc271854d0a9e054c04d88788a9f)))) (q (q (ReplayFast.packedGroup 6 0x1e964c384970db60ba40fd842b139e428c4c384050592026c26e8693149a399c27188230f4a2902271c4e3148d293604d8987080a13742478549099928ee5b18a8b105629aa4e7c2d9059126461ea96b6930f07ec04d842b130e2644569840d1b5926462068dae930f0b240fd842b130e102c04d498785b242321c5c02b003e188c0f742c983f6026c247838b15e22da416489870a7614fc266498796421de44c88987139e1a643478a5314762944416844b149e14bc5264b218eb61de417b8ad31f8e1e8459089dd102e275a590cc3d1641261e3bc89910eb610ac24789870d321a3c5bb8b7b1f8e1e84593840b21aa42343888a89148229e440c844b14ce14bc52f4b7b9b5a10246e04b77ae8a2b4a4c8c42b085a37145698b76930f1de4215801f0052272c5bd89d10a92261c07480c71322102480d4b7b905a275a4c8c42b2052362c56948498a72294a164cb691092026c164899096d321244e6838b013610ac247842d14660b243388a390d321a3c40a8a27164e28c451686e90a5e43942258a2a85932bc4164838b08024474a09480d951a20345454af196d20e2c04d884915e213725bbc42b085a427420490ce96d321245bb809a8593212416489cd0136125c01596d504a62da45bd869513ae20a44ec4b7b8136276c41189d68d2b1de424b8431091e1e9c95496ea85930e2c24b84310056123cb6a825316d20b243bc869515e24cfc3d396ea85932da424b802b04a6467c424838b05d2026c218842f059228d44ff9127237a46b483885ad16f628ccbd28765104e280c5148a2d069e44ac2e289bb0daa28aa4ffc67114650b261c5884913fe026c4c88b69092e00ac129919f05d207ec04d8431085e449c8de91ad20e216b45bd97a50eca0b245068a8114a620ac5339429225617144aa89c314be468ca5642c988560b24205908c93ff2da424b802b04a6026c24789f116fe27fc893907113f21bfc414868f13f52dfe40b89f896fb100c8d04af1892e1a5436d4ad588161034846484983f6125c015884906ca2dbc578827b15a92dee24b848f0dfe1a2c36d4af190920d940fd849700562bc420e8b6787720f3c1284b21892e1a5436e4849964221240fd833106522b4c210484983f6026c4ed89d7103620244ec89dd06d207521c5c09b071621245b3840506d20d944a6cb73129a276a5b3c09b09ba2d9c5bbc9d7139a208c4ed48498716212417481fb0856428c6e58dcd0136125c218801f091e00a49548ad321a610245b9871121f61bec3d091cb26122dec4e68a0314520dac5bb898a96f710ac00f802906ca0d9c4e589cf130e2dde07491f896e7275c1b28a32903b20745164b63903e2094534438b8716026c17481fb0856428c6e58dcd15a6434c20491ef16e628cc51a87110ce2209c87d87a1145a2d945b14b7383f62dc624b802b16df59545a2841c8717026c1c584dd16432bc45904b69892e00ac13d824c968b0fc41294849886210b41018653065a21244ed809b13ae0e2c4a6c81b13b1212631e82e903f610ac8518dcb1b9a026c569884921a6102436b4849886210b43be865315a61e3e19691768daf10c42168a3104062732174c2e90cb207ec04d8497086210ac247842d167e253438c870d1b5a429c36b838b065a0da43c786531f8e1bec51887a1104629f236bc42b03f6026c4a687191b5a196459f82e9086210b442484dd0ce22b4c5a2866f0406048436b8a2e8cdf29ec3378a6e909319640fd842b0136253438c870d214e2d941748431085a2c8419683650ca6212453d4b65892e10c4247842d11712c860fd8422929b196417481fb086210b453c82030ca60cb419c838b02421b5c2118a328cdb01a473342e98cda2da45b2809b0cb22cfc3368b690cd618f40fd84970856123c4a687190cc636b45908a3514e6479c37f8365083a07fc174823783ba08da4a6c09b0cb22cfc3368b690cd618f40fd8a71150228cc1b28b6f129a0cd411e4b6f8136125c215848f0dbe2a140ee88072b4a08dc544833903fe01e259fc497091e51cc59f494d8db251d42478ad30c5519ae4a6866b15012da632c838b16ce0da45198667139919b632c809b16d21de44a582a507162d9c3c786ab0cc219b4333882313a61b644ed466d8cc229c44eb86d90cda2a1452088250a8a299a330c65b0cc2275a5b4c6d716cb197432d8a808daf10140fd809b16ca1b5a5b3c36d07151b5e32c842b085e2a0426e8a730e3219c436c8dad1b5e1b5a5b2c4050cb2026c2178781105220ac40984dd14e2299c54486d90ef61e84a3a94dd06662d8e2f587fe96bf1dec3d08fc68cf70d2433d4b5d818e402a575c08315d63c8478882571e052c86215842d214e190484e4ae18eba18da0fdc5bf164207ec5ae842d0862193c04d842b06520ccc6e08dc51b96373c20f840b15c12d7604d85bf03f609c4a3a8b3f1642123c3154b3f885a10c4327842b1b8e373459f8dd096ab00ac00f894b16a747140f44b4d94f6203c53f4a1d950229e4335c66b13ad0c5e4fc89fb103627f20fdcb210b7e026c24b842b091e10b4a39831703f6372c50e937d166e2d1426e83f7083d28762df848f086210b4196865322cd21e624b86df05c6137218bc48f092e51cc218842b085a252c152838b065a0db43c786531f8e1aac37d87a1062d1aae218842b085e56ac31b86aa8717) (ReplayFast.packedGroup 6 0x10ac50881cd20f61b1454248bb8b92027c24b802b0fc61d6c3ee87a70f4b0f64128479d885641ec0e689e68b9307ec04f809b13461e743d289b30b92209440c89b5136e1d6c3d087dc8b9317244cf87a5136626a42a48029003e14ec07286030ef20bdc3b08fc7118217e22e4c9a90f4a26cc3ce81fb1346027c215801f085e00a417f83491176261407188dd136a1f8c3ad83870a1a1f74a1589a70f4e26dc3ac92031342172444e48dd83f6268c04d8823136122ee3d2854913651e960fd89a3013620a44d8479d83f6268c04d85f1135220b44d8478f95022a244038a848e93362c3e6462d8056007c3b1862c8d47125c0158b668d030f2c8b041fb8b7e07ea330c0690e91191624b848f07e622ea2a7c6c313c9142e0ac815b02ba107ca8e83f12bc9107600f808087bf27ac189c9e91036279a0fdc313092e00ac2859599092e142c01583132c5a026c1ad89df0a162cfc18984ed092a00a41ef8a9f083a04ac09381fb0a9e2a145408807151218462e591bc8a9f0c4c276809f013610ac012848f2ef21054ae0871329ce3cda0fdc42b03f5107604d835b153e277c18984ed0a9e0ecc20e454f8a16125c01582508a170d6c18984ed070e027c04d8495086210ac00f8029078e0f341da83cf02562a7c28580c101c603ac1b3918b0a9e5de4173812103f707ec79a454f8136277c5068a851502287c5388807069e4aac544889d07ee22c4211879d157e47744e1450b89da11ee2158b48883b10ac5a4838b803e00a4071853d01d50d6e247968f0a8a1342189c09b013e10ac1898421003e0d6c87c870921f60b24171808317c90d6e04d809f08560c4c21080250e261c3487f922f1fa10c4e189842104de0d6a189c42106b60b8c1738431085a0e2c1898a790592193a1c5c42b1e6a10841ad8abf0856360a1adc421013e125c218842b0056007c216808313ce4b1c126864f05ca29e418990f921a609a479a43138cc219ac538875d0d010b2624b8431091e10b45b286ff0592107a183c9db148e29d48548a1085d329c43648a84824304842a742d1886210ac015801f084a18c418981e8844b10c4216832d06ca194c50e407f86b601fa0fdc42b1b9637343228133029a4164875837f08f6142c7e3409f85d210ac0fd809f044a17ec0558f3485930cb4329420b892e00ac1e383b304a107ee04f81fb05920da4183849704161b6c30f82c9013e0da43bc86df03f612547e382d1076a07543d942d186d2125c24a91d52eae1072164c49704161b6c30f86df013e07ec21782c907160b448fd833d04f61072168c2d108410e2e04f81fb060f0ccc21142d1892e1b7c1da84950f660fdc21142c9892e1b7c04f81fb013610ac00f848f00520cc4194836706ba3f1c21083cd052249ac0718b49153d082e164821103f6026c215801f04160b441c5830706620ca45698aeb15d90c1e04f952b044a0b240fd842b05ba279c50682bd038e27e46d18da5060d0e2e10582c904220b4411282dd013e0da43bc952b044a0b240fd842b13ce283415e81c713f2368c183cad32ca9082e04f81fb092e00ac1e7820b06d22dba105c1fb013e0f3c3c782c904221b649f282e90d76026c24b8431091e10b434e820b0cae4f4c1f9965516820ca41a38367255211a41838a7714e20c8e4078a72860f10ac21781cb0eae184448e891910a2255c18380c106460e2c336c7650a1911a65068a0f101e284a1c5ca5514a6203c52d4323818e1e244ca420b8592084436c93e5013e0f3c11281fb092e10c4215801f091e00a421683f70f42448c5a0841d07160ca41b392a9261203a419182c514e228344c9820b14a50c8e00f802901d210ac4fb89ef131227cc105c1cb16b9027e04f827b044a1e9410582c885a300ac00f956a813f1e941648225013e082e4f082d11465027e04f820b04ee5464121c4dd0135082e04f82250f4a0b2417486bb013610c421686d9145e28cc1628711064627c40e28611122e246c48f88dd12a628c410591230ca627fc51c868d102a289c51684690a9201bc4c5409f84fa08943d282c90422026c24a842b0056007c501866d0db228bc0f78a3303960b143888f0313e241f41218981013e3e62336c4970db61e9451b82c9013610c4215842d14661374410875d145a52442a489cf131629440378e868647026c24b8431091e0bdca8c84dd0ce21b64579877b267d0a3e0889050844b125c4d6828f0db5087e1128323043d0a3e4d6842b03f636bc6d682e921461e941648211092e10c4015801f091e4aa4569909f211a1a8c5178a331642418c0f7828f1e22055c4d1941b0cda262a590c1c503962bcc5014af1ae1e071c0e48a088d4710ac0fd8dad1b5e2b4c4d682e921460b241088b7106d211e435149ad885607ec6d78dad05d2428c24b802b085e47ec4d686d9281126b657789ac94a328dc04d842d09ba28cc343882114622936516844b0a5e28aa505d1ad04a126b604d87a505d207ec21590a3139e29346d68daf085e47ec24b86df148226b41fb8a0b06d2108a526c42b03f636b417490a31b5e10bc8fd861f0136125c24a843100521a4c36f8a0b15022a144038a8907ee46b45a08a1f141a0e548468291079a3c444d8812b0266412a505c1fb0136125c215848f0842543c148926b1e22412c0998a0b1369273e513869309b9261e26e86931481)) (q (ReplayFast.packedGroup 6 0x125c215802b085e1f8c1e98765240e14343d383b707150f4e04f87e30136041c0fd8a35069204bc24a842b003e00a45408671285644ac3b3812701d60d4c03f83c3010d0ede1ea825086a704bc00f802901d610ac0978495003e00a409582d5810201fa166c0c9205d041e0838673059a17240fd809b05aa1374414882b0b3e299a16ac1070ce60b342e4809b05aa167c1a4c78d14d10b56083853683fb10c4215957e820f07f433982cd0b92027c04d81070b3e0edc3aa882d102e29b2083c35305aa071433982cd0b9207ec04f809b086210ac015801f085a0f4c22981ef020e1d7434388230c622b9453c8a0d1326275c32c898703f20d241d0875300de08821e9c09b0ce61f1c0fe82d5092e10c4215842f0ec246b49ee8ad486a707f4339809b092e10c4015842f04221d3c3e38353187a1d845054353813619cc108874f238a0b540e282cd0aea172422981071046209427441fd8cf619cc04d85c90d3e0b541e98453020e208c1c381c5059a07ec04f8431085600ac00f842d20e61d74343863115ca19644c38993141a275c53c806f06a61d4c0fe467ba38a19cc04d85c90d3e0b541e98453020e209441181c5059a15d4274ca0d14ce29c43ab867b0b3a14bc4518a5314be23bc26b84e888a700ac00f8b5303e10f4e2e482d5092e0f4a16ac2cd0b920b54229951902d217e2229c2d50ce60b342e4809f0136114c29b859f0ece475c1834453892e00ac3fb42d583f6026c16a84dd05aa19cc16685c90136167c3c6845314cd1e36416882b15010ff61fe8252860f0c1c536881314d10c1e415881915190b5616a83070e9f1724166859f0ce6026c247874f235e46ea3aaca891032299a3a7c9d7105a274234fc779059a10c4217848f0d1f1f34152d1af05490c1e16a875b0b920b342cf868f0c0a19cc04f809b08560c1c39d8da30fbe0f6457843078eb61de4218842b085e1f347e383b70f4e20f40e5906f0712286440c8a2485ab1a3c302867303f6026c3a78a110eaa0b54183842b085a276c0e5860508621f1c542869f05b6448c177906285ab1d5c3398349059a15d42e4809b086210bc3c6859d14ae1f1c2978a6109ae13a44788851223227ac16a8ae5235a265c511838924051e3646e809a8eab0b3424a853f0a8a168a3a7c68f0e9e19cc04d882510460b342ba85c9141a299c297859d14be294c26b84e911e22144a0f854913251a3e33982cd0b9207ec04f809b0d1e13740f28a75104629c2347c4310856167c347966f14c620ac539468f83ca298c4168a708cf3204451c4673859a17240fd809f013628cc3398a3709ba07ec04d8a33104228b42478545287d19ce24b8431005610bc2cf8a2d102a209c51c8a350eb60edc8d687a487a70ef494342cd8b920b3424b81fb07a619e451b43d383f6027c04d842b0f1a0f4c2128a2f0c261ee487c8a330cb619cc36b43d38856026c04f878d12321e745fd81fb0eaa0794517868f139a072c0e483d28d1f1a3c34c8a331462289c4108a4c87a727841e98a028f1b026c3da81fb09ba026c04f879d08562fec3da81fb092e00ac5198821145a14bc515878d0fef0f4c48b478d83f628cc04f842b0056007c3c6977904fe2d540f8478d813600ac00f878d139e289c34c81ee8f1b00ac00f8a51089607bc3478a30859b1724215809b013e0b345fd878d07a61d54139842b0136027c48c879d104a208c218842d03ca299c5388a0d0a5e297c0e589d70a8a22ec52082030fed246683d87b920e922ee2a2868f14821fde2258a788f3b10ac21690e30f72437a3c6c09b1046027c3c6875503ca279c53889190d921e74506478d8856026c04f8bfb104a208c3da81fb0056007c3c6907305a2261c26e842b085a1a1c4eb8a6714f21524297899314be01bc8d2478d8856026c04f8bfb092e00ac00f8755238a245c0f8475581361ed40fd84dc859b125c16685c90cf3027c3f183d90056197e1e28250859b0b3429bc1fb048514a6218842b038e07245088a750ed618e2166c5c911760b34083852907a65462294c107013610ac00f8029085a284429482d524161a3c34c8a8514fa291c4168a6b0a9214ec29789970fee295c53080c7089640b216ac09f03ca29d4215801f00521d7c52b8537132e0b543fb80c7206a182c3c690328a6f10c4215842d0f1a152c29b8203148e298453e865f167514a6508809f03ca29d43ab842b13b6072c83a8529013615242f28a6a8a5310ac217899705aa14a43af850d14c20304078853f09c6470a16ac9970856007c0148a570fee2d720f2c4310856246a083c09f013610c4215842f020e07948e2875d1422276c31886930f8e2a148d6882d05b6288c53583890a92138c73b827f1ccd041e0e28a75020e28443ab82d514d614ec52b8549132e2c4445188ef0a5e19e453042d585aa026a083c09b07a6076c30194ef13b60304070835114ae1d5408388dd94d60b564168a84820f265c2a2852f09c6041c53042cd9176027c215802b003e27ac46e82cd14ea07c40f6894b045e2a1416a86c521490b360e289eb013610c4217842d16aa4714343875d0cb2276c53e87c7150a0d4416681f90eea46b4416821d144629ac44782f507ca152429788a7132e03c453048dd8b92027c218842b1232237448dc75d0c71246624b802b2a32245e1de825091bb22ec53a89eb013e) (q (ReplayFast.packedGroup 6 0x181c3918b108193037c064809a81bf026c06f87e90f8d037e06f813f151e026c218842f085a07ec8e2875d0d0e276c8d68a7d02222a141a882db03f2288c3ba86670a5e152417a83e514c2265c07888a7111e088c2a284e283f704fc03f809b14ea04442a28a47086a14ec52b413f8136044406f853b027e026c411807f020f0314083413f8136208c2028431085e10b48e2875d0d0e15243e38a5313ae264c53c852f235a1d441a8877503f2297c50f84d701e20bd41f2838f114e0c9c44e88fb2406144c506844b130e252a09aca4b14ee10d452d41078a8a2902071c49700562c9206fc09b080a1372062ca71086a294a04fc76d0a1901fe04d80c501be04d403f8779086210bc247868f00fe1d6c0718107025e027c24a842b003e00a43ef87a70256020409f81451e4204ec777413fa052400c09f8eda826b01fc3ad80e3020e04bc04f84970856007c24787e30fba49ac16a40e381c601fc083812f003e00a409a40e3813e125c01580e3063607ec1db87e283f7038c03f876105ee1de4083812f092a10c400f842f00521f34301953901ca15242d240e38136031406fc7c7018a07ec04d8a3901932b6c51b40c580fe041c09781fb01361254218842f0052037c0648a3701c61d848d6812b018a04e651688211465038e03f8107025e007c01480e3026b54dc07540e383f6037c0648a03146e01fc083812f013e026c218842b085e0a045fd83dd235a1d7c51485850599037e03f848f0eb60a945af40c980fe041c097809f01361254215801f005204d407185430b5203ac064882301be43b42c28a528193041c097801f026a00a403f80e30a8603ac24a85a90856284452b80c9205e16045358611063d038e09c8107025e01fc09a801f0052038c140809f013610ac41180df206a28340618992850312542d3853b0b51037e04d8107074a04d409781fb013e10ac86b83e101be0a1420691aa8273041c0d68996826b01fc083812f01361254218842f00521d848d6812b018a044646e8823104a299a062c07f020e04bc00f80290a9214ec07285f90c0653f423d407f83f6026c26e8139020e0efc09a8a21071a01fc014812f092a04ac04d842b0692120c89589c5022236645af80c50ece0d4a09ac13900fe14dc09a828f05ee1d9c5af413983f6026c26e81fb146a01fc09c8107026a0e7c5af87630ece28bc18286770cba1b5a09ac107025e007c014813507a501fe0148107025e12541df812b03f6026c21585c9146a28e44038a3709d20f54140839300fd0a060fd85c907aa280c51a809b1472201c51b8307020e04bc00f80290b3603ac14043d5813607ec2e484e9146a28e44038a37026a0f52274c4e9020d172604d81fb060e172433685f10ce519e691781948ce719cc1c9828e8ce700a4083812f092a0efc095842b09d204d403f466d813607ec3388a8086a704bc215842f06a61d941c5850c818b041c09784310856007c2178029018a166c3e68a0f01d629540648d8c8907041c097809f0856007c01487e3018a166c50780eb14aa032481443bf820e04bc0fd809f0136007c01483bf0ce20c1c24185c90f4e0c6c90380eb051e2a02241c09b03f60efc4ff4307860e120a1dfc1fb013610c421791ad077e19b451d8a35103a28da336c107025e027c24a842b003e00a418d876501d616943f183c3010e037a1dfc42f086246b43d68107025e027c215801f005218448938537077e481c3ec83c301d6021c03f413983f6026c09c84dc8c231254014812b0c22049a2e4c80d103e204c54741398cb2041c097809f092a10ac0148139060a0c6c0958135169213a6097841c87ab00a4083812f092a027c18d812b08f504d604f831b020e00a409784950256125c01583b7025e461421583d5029604d477743d5885613a48284305820e04bc00f8029060a0f4e07584ff0727041c097801f005203ac3b281fb013e026c3ee838b0f420c1c33c8a2c860b041c0fd809f085610bc1478a03069e1d3414087e3070e50a44ab889f060a19b45144281813607ec083839f025e10ac00f839314722044516859b1452032414090290296020476d439f825e125421595c31b1604c46cc43938f421dec0978495086210ac21780290f9a3f1c3b28a290b4a03248959029024e0e4c8938a14851f026c215842f1056204c414828f0eca14342cd8a66851f0a3c083812f0856007c16a809f0fc6041c0978495005250e218fc42b025e007c16a428f820e04bc04d8495085616941cf828f081640a2147c12f092a10ac014831f2256049c89383d3051e28040648a16851f0e3414743d3937203244de439f892a04bc2d28431085610bc01487d905020c7c3bd912b235a1f340938d991386044450f431f94b603245094281886210ac2178d8d0e9104e6083812f03f6026c218842b003e10bc0148a3506920f4c2cd8a55018a283c075839f019236346c5831e818b026c08381fb146a0d242cd8a55025e027c24a8431085610bc01482f7063604ac510838d050204e44ca80c51b1a0c7e3e6902882731d9c17b812f086210ac217836127360c7c3e694fd1b36363409c8d40850304bc00f80290502039218dc7670f4e0efc3ef428186c21d9c0978495085600a40958a21071a0f5418d905115aa0a04274c1331e410f5624b802b076d0f4e04d810703f628d41a4812f013e) (ReplayFast.packedGroup 6 0x1dc43c082bb086210ac4ef8a8505d63e842e2867d0c66271c530808b01e622ac8b888930dd65e9c53e8689148d049e4ed83590f020aec53a8677039227f40fb81270136037c06480c5146e2a3c1fb88010b5a277c7d085c5138e2984079866111e6265c29e8a56824f276c0e489fd03ee29d433b835905762014a9d895d11265c6c11181c5039601a4508899705de1b3424a8029082e018c18c80f70b52049c20e9299136907264ed8a750cee1e0415d8431085a0d5c402953b12ba251c0e481f503f229f432b91230dca2a14422871b05c61b144f541c994ea276c3c0867706ae2014a9d895d11260aecb8d81c913d60b8c2fb884a86af29d44ed84310056007c21680df018a28dc54782e322461a744f581ed15b10d4e24c921683f709a40fd41df82aa077a1a6c4a315a10d260a68b2e868f10bc45f432784ea22ca18fc17907d90c6e1568ecc862f128cbed4313902e339209fc039027d0c1e25c97dc860b00f4be942ff896e5b4a16dc49f21210b5641f97c0859b1d6c2cc42c987ee5962037c7b500dd0b162379440854b01dc440428f84f656d2140c0392d05090e0209402844b010c9984221893a51320fdc0392d45079601c967880bf017c47541df8946516a0eac4a3244d074e24f93c883770ebc957419f894a457a0cec4a32e3104fe13496a68273128cb45411189464a4a07dc49f2be503c6214964a81df095c0e940c980de037c51b80c5151e01fc15d808f091e1344b47852d14c21ddc4ed86e507ee1dec24b89fd0dfe0bac0fb80c90cb2192c3468689151629d41ac8661132e526c0fb82bb070e10541da83c7068a288c50880ef05ea0fa45a580a122e1032603780df146e031454782eb092e123c37f8025245e0fdc2188029085a194c19f832d059224841da89b5122a067c4e3406f8136032403789de8187072c53b406f8cca032403780c50136009409c83f70186206c0dd80f1141a4e9454f8547132606744e18fa10b9648bc07d40f18186199404d881b1062030c332809b018a032409c852d1036297c0dd877b00fe0aec047806f07ee04fc20f84af070e1d1c3b88431085603c40ea889d1146227c8d188ef12ae50a432c853914a6135c06387ef09d616b43db837702221c9c3188a70827f030c332809b018a032409c881b0376117c03780df00fe00ac1b3835d16e604fc4c98a0d2852255c44f81d50f760ea41ca83df143e2afc9d592f704e201a40f241d586be21220ddc09b103601bc06280c902720fdc06f842108460e1c1a3836706ba2dcc4c98a0d027e4744a1483df12ae543c44f8b43153d04fe32c8224818701bc04d80c5019204e41fb80df01860c5c0dd8423065a0d941b3894d132a0754034813e83ab10c421686590cd6194c53d41bb81860324540809b0cca117c037807f092e009424780950376077c36f957303a9077e17381df13b1075600f831301061b1c0ea41bb892e2b5c00f91490cca117c03f80250186123c04a95730192026c18b8a81018a04e40378497086210b40dd86590e261c347678f6101161bfc4e286530b960cfc99341bb8cca117c03f80250186123c04a957301922a0404d80c5027201bc24b842b03ca1ee43dd87090d861b1c53983df03761bfc344842504fe3ca20ddd6470bd23d3a061c0c91502026c06281390cca117c037807f0862007c012848f085a448c53d80c305ca0b8c43c89d90cd60c4c04186c703be079491781ba83cb0c2470141df80d2151c4ca41d581423b3a061c0c900de026c062813907ee037c211836506ce25344ca8069019201bc04d80c502720fdc211835d141e1d4c2168431224629ec06f8365129a07e41b389950cd60d1c2108387150208840e383df2a1e26cc06189ab1142224c16e8222827f0324037809b018a04e41fb842306ba283c1b3899501be0d944a6834708420e1c54082c503ee077c11183df1122543c44f89b3018626aa09cca8d10362a2209ac5450269032606485450cc9038657889d3139607344e440c9891e13342a5806f06d214fc04d80c501920fdc20f802b003e00a4070813912960f241e386990d2603940f685f88273281c4108a0c81c30bfc03783690136031406481d50ef20fdc20f807f0576023c2578387092a007c01485a301d20384527898d14ce031c09c8dc30f7226a4490813f08a6079480981cd14c504e681d86c30e26298c349903881c31d4c4108a53132615fc1af80c7114623bc29994a114bd01be06f809b0272090c06f80e114062b7406f852f145614ec514807f086a28bc8e28a51139a15241a5898b00de17b2070c1fb0485027e215842f01c2167404f41fb81be01fc04d842d129619645198821145a14ec29785490a8a28a4515898b144e10d426b80f1145e47143438a51139a28c4289835703f223e449188930c8e1c44a9a413f93c620844f340c99512208453640c581361fa4062878f101e202454540c58fd2026c06481fb0a760a0409f80c5142201fc216852f0a8a15245308a47132e10d41a68a75238a1a1c4ed828f14f904fe29d82f7027d031604d880903f614ec140807f085a283429785450a92297c5208993018a0d348e2868713ae29e4147c06f089617b2140ca571012294a0fdc1fb1012202c53341fb950a2054535413f8ef2125c24a801f005215243b08fc70f660fc41d993a501ca180a088c2f30c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76a071c06f2d1e20fc04d880f012a0b7403f808f023619640618211092e10c421681210ec61a740e582550dba0b540719123136e0e9c4b941cb8cb220fc10881cb07ee0b24a0994330df216b43a594291956529c4aa89f5064a468c3f741cb813627b4a148cab12ae072c0e44121907e026c407874b00fe023c0618b5f285232ac0908957039227b40e5c89f07e60b8c588913f133104865af880f086210bca53897303f20e445a68a250efa1e9c3a140c3907e026c218842b038a54ac09080c30ec618e45af86d908d2071c41d4121838a10c42158a0f0396071c53989e90ec65d0a08dc09505ba01bcb47883f00fe023c04d8211059a038408d81c52a5604843b180c3141e072c53940c3838a54ac41f809b06b2203c06183f7282644aca1985ad03b6072c4e086d514b9076e4dc86d51409030e061846882430714218842b16be18dc23481cb064629da08dc06f012a084416e968f107e01fc04782cd01c2026c08d81da81c310c421782e702421df40708763236d076e037883f00fe2bbc166808f013640443168b5f151a0b640708b4d0dd2431c44d8f5d00de2d7c16c8de9107e01fc012848f016a0c2488992c9157e1a04355411b85ba084433e874b202218b45af80e12d9e2d32070c431085a0b64327409581c2046c4028094839320cc4fc4095892e00ac04a81c883af075c1118a8883af1bb43778a78839301bc24b802b16ce0d945b841818d4601ba08dd68f00de046c4ee83f701c220142f59412823703844eb880f06b62762070c06f013601e641f968e80df0604037820b00f20326571842080df16fc037409f807a4d8a037c35b023601e424b842b0056007c03786db024207bc808809f218a428c3078a7114ea29cc504881b019202044cd82eb0756051457440c980de046c03c842b06b6048404f90a30056007c0f79011092e1b6c862860f13a629cc53a8a7125e2257c46180e101920b9451787f503ae0f0450d40c9813e01e41ad811b00de048421590a30056007c0f79011092e1b6c862860f01c2095409782e91e320f343fa80c905c101be037809f8392046c4ed82dd150901be1ad8079003e01bc04082eb03b62b8c04f41db83b60b441ad81fc85d701e478c81db03fa0b4608d867d0392276a037c06f02360b441e6818085d3128401e807d10be232c577830485a3125c36f82d0813f026c4ef809f153e1844099904c80df01e4571806e85cf19ac4ea8a790cfa29ea037c42100dd0b9653a8a09074228ba170c11b00f2274c53a8a09131e1efc18080691cd645d471340c9892e00ac92a80c916890b6624b801f004a123c014842d167a2ca437d427f84fe275c16c8a3284ff0b7416f89cc83ff080c0ff40c987e60322093c127150207fe0938a790cba29c2093c66f0cb6198c539411b824e2b8c08d806e824f049c571809e824f049c015849707f9049e093818195c601ba093c18106ca01e421140df87f2535a064c4ed24a903160ff8fb7057101be06f806f146d027e03780c5151d01e604f8431085a01e432c820303b60324093866303fb072454540c983b610b4218809f00f2196410180c9024e196c0e48a74824f072453e40c9892e10c421581270eba077406441db83922a1203cc09f092e00ac03c809585ce4c1a03cc48f09a2027c03c869909ba0baa03cc49700f21b6c174809504de0bd204ac09f05d201e41728a8514e209bc170848f004a025421581db03fa3f3a0edc2e7146610b4b5781db04fe28341d090d92fa10b962478497085a10c404f820305d20b8437f8025012a01e4172880508560c6453789f70dd643ec13782f11eb90c662168431013e080c15d86c314fa1c744fe42e980f2125c36d801f01060bd417489eb0a9e279a174c2e90d8e1b1453a42f59eb6029c75742f187360c22172c42d0862080c24b86db091e037c0378a85146e29d453e82e705ca27ac4fe86ff0d8a1bac8894079813e125c218842b091e10b4175880501be01bc0628a37151e0b9c17283f70dbe01e410186310dfe1c9c3fe4079892e10ac247822f0d1656ec03c42eb95c6026a07bc0f7264d088e3758a7e84031de452a41d786a20f941c781d683fb027479a409f813e0726571806e824f10c42158ae0813f027c1ad8a8a81931b7c318409f93b60aec1ac81270192201404f89fd03ee2a1417782eb0cfa105c20c93bb14222c644ae889304465e9c0348a47132e123c5e8409f8192276c1ac8781057610c42168a850cfa027c171884b108a448c53e81f903fa257444981c9044507f64ed8a850cfa20141ac878a8393276c034806d132e151c523409f93b62a1433e80c9100a049c1ac82bb092e10c421589eb0dbe072404f8201084a1d1417a409f81920bc44ed84970dbe27ac0e48a850cfa201409383590f020aecad581fd0302210c04f8a570e960bd6a3b835512ba01b44498a472e361a240fc8a7c813f14f404f8997035626d20c0c8392d1d032609389db06b21e0415d8431085e0094216809b00fe037c062808f146e2a3c3bd83f701920b8c89189df150a21e44f58a7d0cfa07e40e4971b111e2254458895f05ea56ac3b593a50e8646b44da86110f32288c1cb8181138e172c33c8fa085eb125c21882010e8a1e220e4c1c50a5103264fe80c5151e03249d58a2307d20bd406f8a3707ee1ff4393880113b607dc04d812706b2) (ReplayFast.packedGroup 6 0xb76afc8e7681a7051c06942d98d5e09f436e42d7880e5df216ac14f2c8a4972168c25706021ef41d842cd829e34f2164c07727ad0a663f18b6a84ff0df4128424f86fa093a129c1fd0ae5007e00f8564846f007c595422d803e1652111c01f25fd040e00f810281eb007c07a421f803e399210ec01f22ad085e00f97948417007c9bc4203803e1702100c01f0d41076600f81d883ff007c92d41fd803e1e8a0fcc01f281d07d600f93c283b7007c8a641d7803e486a0e8c01f093500b600f802c839f1e4431e96770875072e00a84890d9e073a0e4c4e70b11071e2b491fa83675ef412841ab842a4bd20d2c043161d060615584c9012e48bc011947f0d6a094c02e8233250a5b5c17787ad03164fbc1bb4143920221c4067413584f25e12096d1451099049e35789388243055c961411b8e5615ca083c5550aa61da426c40d3860258240e840cf81a6001406740f3960247a40cd40e5803e4a84bd087fe81c7511c8df866881c311ccbcf40c9803e12e42f4849b24e248dc79540c7894e551a061c2171151026e2e792a0812b12dc23584592ece115a048c07f2179022e237949c80ff086c10c906680f7094c1dd824c80f309348ce935880df0f3c20d406384ca2522015c77f045900961948333004900a69df917901f5009604782bb0845007e015807b146601bc03c835b00f62a04045865915c601fc04d802b003e0094014842d10262a245af8329066a023c59482bb04fe018c11b812681171964218842d0e5a1d8c0ff80e080f70d6c03c865915c601fc04d802b00de10c421687190ce2023c5af80e10ec6080c093407995c601fcb47802b0116025451780790a7628a421a8adc80f300ac03c809514060bcc0458a2f00f62b8c03f809b2d1e01bc24b848f0ce228d43d0912b0ee20d3c04889bb145210d4513852d145603cc47985ad285247943ff895507c610045b291e7114e27c434881f713990256045807b15c601fc04d968f00de20a416f808f012a44ac5af875b034a271204acae30136205c03f968f005619c429d8134811701ec03c8ae300fe026cb47802b00de125c218842b003e10bc2478029085a1d8c04a808f16be19c43bc853b0a921a1c8e2874301d21bec3d380c3102e284c52d899913ba2894063808b00d20e240e281c71c4e38a4add828713d9030e00f802901d228e45018a29131628c44e680c70dd201a471b409580de1d8c0158431085609fc16f82d7012a278203dcae301365a3c015806f146601ec5408813151244ac0d289c2812b0774ba1409195c65a3c0378497085610bc3b2859b0a1a481c3f091f3071501ee571807f2d1e14ec083806f2d1e15244c98ae30a76294c3ad877900f2283403f802b086210ac21791c504fe275c047808b0e86071406186d92b7501e6571809b2d1e00ac03782f70ece2d7c03c8a331512204c54085490366264a03cc06f0ece0bdc5af8ae3013600ac1ad867080c70b4c16f89e680570604064806f00f25a3c15d807f011e007c0318081005601bc218842f005201ec0488a5b134e1dec1fb94130c22048407581db0bd2050a048c07b057601fc047806f0eca2d7c29c8aef149501ee15d807f011e026c00f8063010200ac0378495086210bc0148095101e038c1e583b9079e04ac03d87cd01ca14ec2a489a701d20242072c9b30716024203dc80f0fd2007c0408497091e1df43bc9473169a26cc41d86e900f63562071c06f01ca038c3f140e5805601bc2cd835b14a9038e15d807f011e00ac03784970862123c071859b04024aa2071c2bb00fe023c00f8063010200ac03784950052038c52a89a70a921a54072812b0285038e29d853915de290a04ac02b14a614e45778a4080c701bc00f848f00520f4407182bb023601fc047968f05aa02542fd8063274a526c074853909a1046e03c806e81c701bc1e880790841018e1e88497092a10c4247833d07e20fd495495e480575a3c272806f092a007c014883f00560f442cf82d5012a17ec0b992b70a1500ae272806f003e00a401591df0242039419d80628057007c01584e5005203ac0c080e3136206ac4c940e380de20fc8ff40c3941a071c4f3402b86b600aa04ac06f107e0f442cf82d50bf605da015c11b0cb2025416e806f2d1e20fc03f808f09ca1254218801f085e00a406180e30392283c1a581cb011626541b3949b00561a1427683d10ef644ac09681f4811701a458893f7043d00ae2478025012a01bcb47883f0236196416e807f011e030c07181c9141e075c0498a8d011627ec1a581cb0422139424a84310056007c217802906ce44fca4d8b592dfe13b41e881e9108207d64d980eb03b71f3404841d7951a022c4fd834b05ba01fc047809b03ae2284449821d043e07d40fc8069169a26543be83670cfd075e3ac830316220e1caca899481171d641a582dd03ee0fbc376821d111e224444b889f05320c0c588808b070e2654aca89c4839710c4216833907c60fcc32283f507ee27ec32b89c503ee075c04595bf04390726071809505ba01bcb47883f00fe023c2188025091e10b43b38b5f02420cec19c83f3259219141fa806313f6195c4e2899503ae022c0348e1e824320fc34040e380de0254b4782dd107e01fc047811b0cb2030c04d8359101e038c090876716be32ac0e483f30d01048641f8a1307ee504c89594330b5a)) (q (ReplayFast.packedGroup 6 0x127c989805700b60a5a2d3c609093e24f21dec3bd090607a20ddc795037503468cc80d08aa71fd42a9844e8acb159c2d3415584ca139c0aa85648347139c0d1459986021662332c7b902a1169e0b085a68cc709b41bc95608cc35d6c88d94e08cb72e746308cc88c6b18d49b3932285eb15b40e840ed837a09dc35782f50dc21f5407644e989d24d5a325d25f1cc1104e0b0856708264ee2324c27d0c89191e09988b48c8b1abc011806504a24dccaa9463b8d5e2b7a319d4d7233e075c1fc934483e309dca6b919f272a07c456683f92e4d0bf6a3f82fc8c5b183c1f246198a52391c0bd8e188c235c1c01192de8a270994b52431580c6183c289430d862a0deca3742018096467c0f8830d04010ba6174923726c1181e3e785ce870708641328301070517eeafc8e80838f0cec16c81c703ad17e69708f428be72b3cbc245ed806a00cc80a45098a125da22ecc5752dcd14a60bf85288b9f1abc56b457f8f5e15fa2e5c1c30499172613886af16691716aa482c911a90c963dc83248b8314f458b45bf853e09b492445a983fa18ec8cb94aa8b3b581c9cc937e8b37047c0ff45998292050c0ce44c38986018428f851b07d91656a168f988b1309c4bdf4585a996160624c943a8aff1ec40e841a3816201042ae813707ca491c97581a3233515a624e86af04fa0b6436f86050f6a411c21e45658f7e155624e860f277e1554467848b2bf9155624e9455277d03be30580ee8aa71eec3de90b68a9f0954941425d84ba098474043838c1e0e0a0d2c4610349152e3e586de8a87127ca5d92468a6f1f8c1bf87dc81bf467c06f95108a5b02c498181a3019903f622c94ed01f91226244939487ef0fdcba4422384461f9a294c17d1c15088e2b3804b02ba4ea411140298d4e00a2289d62b277d14360a484048a171ad415991c089db04dcb1d88832b890f860aa83e087ef212c1fb884285bf0b7c912965a89b31c5426c44eb9c36182c70644e9865a0ae2271c2150c165e3a1a5d7a306951386932884a89bb19045ff44d98c16524a26bc4c903fd131e879860b20ed03de07b8c88892b129424a447785761044310972508ee13163be87790d35106e4028cc92c8e479423d841a85d71f6c14395d12bba0baa0e4c13703924e6499b44c1af961fec3d581d0824b0efc0b5829127d60492257c8ff12fd126e0a9929522ba072224bccc92c8e320224ac03b04c6578208dc11b03a10dce6668373092a20ac40c8ce0892b0dcc6668c9110223232247c6af04ee1b7a244d19f0907037cbe3447b90021fec19587270f2d11a6248978c839312740e443a1898a0e821abc27706ad0b7e25182de85e717cc17940e38cb2038a090c4a3024103262b080c888bb12b458541818e0a06021bac73906e910ae17c842a8813128420443eb897e0faa1c7c4a5071d06ce24c81b281335d2c04c433f866a0cfa1f9c4c307e509fe35c827e88a70ee49da444b89fe5a02221c49d12f110c630a8782858b12dc16243838086523a1acc359251d0dd6397838281331c1404c433f867e0dd2217c4a52f9110b639487370fc108f61988341047910ae3d884e10e8510760bf817d1f09035e01b8041007a37ba00dc0d70036584207ec0fd0059106e58d841b199620a4642441b9046208440d8c828833100c0724409807a48120f8c1bd04ee07c21ffc40307fe1c021b9cccd232a33144098c808627324c1b991910626206c64a43c18c1a0f02202c60d07c90ff60a483e487eb130435486492f190fce03097530a5a11721f8c7f506023daa1f6c87701250f061e0924687cb12741f243e984f653221f2d247120607221f1c25d2d750f86273871e87bf0a541b897be87bb098c12c87f487ab236c436808c87a7139c020822086970d2c70043cf8e4a5c221e6d5a507621ffc59b43cb8c1a027e250809e84ff09ec13f4225842a095c1808224861337b41848e1287931b6c3da82d485a3055420487bd24a6241c16843c786421db43ea85a88783454c07743bf852254521ddc27d010200741bb43b7803a020218ad43b114a0dfc2b6850506290ed639c87270a190ecead296cd0ae61cac31b434b876608546f943158e560c542b980b702b603aa10fc0b70059046e0fe811b0fc107be5fa85d8837f18640e840d9ad521fd202fc1bf0096017cb3a81ef043e035c06c834a87675e8c15143b1867246fc8f343ab84d209843fa4141828222d21d4c4f325590e9e2b194dc874b0a34a5143a18ff2445a1cfc2f50dc20fe43ea82b92f8e0cb40764397a102235219dc6ad06750e5609b855d02210e4e2b381fe856f100c15b40d1816204ec06842238446066a17bc2f71e590e4621488ad11a61b9a1c7c1572d310e362cd97468717018c12f8e5287131ad40fc43778d5e5454093435f90ea0074144812686bb5184708435b9caa182c7474359878a25ea1abc1bd024d0d5613e86af228a5e4a1a8c27d0d5e451449c434fa85a387a1a5d65f27a10cee2b581d0864b1efc120432397f643c218cd3a906890b7616e8e4086070dec94042f7a916075a17ac6af04f6528a179c7cf1802573216bc2d7089e102c3fa42f18ac2131c0e8419386860cf40c9965c85d74fac2d142e98faa5ed2173c7db02d62d3a172c48b0221034e01f825701a50b8e3df80492b26110c272860525720672170ce0b2bf2384216fc7bf2479) (q (ReplayFast.packedGroup 6 0x5660ac81f7076245d49de86a909760744b6687ef0d5212ec0e88469227211e4237876683ef05643e681f709761fe20acc7cd0d7a0ec4bd987ad07620294bd984bb1cd639b4b1f87f529a224040ac81ff119619fc8ac845f2d591af60fb84bb0f9a109c1d880750112380c6ff8dfd093e12cc0bf85e10ab21cd447e94d11bee202c0ca8df1026e0e5492e8e070f6a17dc20b8b9d108e1af43f481a08e6b12cc47287350b7a1a943f492e4901702241a146bf92ea1afa1d8c0a1076114b622f8fbe87631e741d8852d0f9a44e43f7958308f2079c3d7480985061c621e6c4bb0d5244e4144889b08f211bc3f783cd22a10ec6050879d0a5a0ec43e684bb0eb61fe63f79583235e079a1d8c3b10f3b17acbc443b1813a0ec43e6913908be11bc74b93b71d290ec629684bb0d52112489c97890fde11e42f881e703ee07441d8846922a21b6c148842d0ecf39d4329833901c9079e25d86a90f3a079c3b3933a8d6712ec2f886b28f47127c3d184388a3b1ee438987812faa12020c3c1870a3914b6050852c8fef12ecab987e788be50fa3ead4c71db914b629687af0f8a02746fc46bf925a1e02296c52d0d7e1eb2359c77727e61acc35891ec8d7f14b43e2809d1c0514b604e87b30a5a1f9c296875b0faa14b43fb80a50d7d199672785e50cc91afe735911d1cde11843048967265e113c46787b90e26176c2a184810d4a1afc079813d1c791fde1c487d58a5a1ecc3ea87e7814a39a23eac52d0eb614b43ea80a50fcd1fbe2fb97888fcf39b473583db276d1f5629680a5184a010424f8e6d1cde1184304843b118e44dc9d683931c7914b63e280d71bde1f346fe84e7285a37cc0aa93bf1bee231c46693af226e21cc8ad852d1be11f3625d95008a5b14b4b3043e18ab20f823e3c5e102a11ede7338e551d1e1094746823909b11ece23791388f4b3964731814909ce1e923d7c0a51ccd1eb60528e708f4b491c3d1c90320911e8625d86a90c420ec659b83b101c91e7625d86a903ce0f348a882870f391bee25d86a90df6479cad0479d885a39d445c94128f33139441b478fa57e52da3c6c71312d51e2ea168e548f13162c090d15d02411e0e39592f882b32bdc0ac47818f721c4c365477f8e2607920fdc71303f51dde2b381d08eeb029485347718d5245441ec86da851b12ec3548767079a0a34a0a476d8ec617f431b476b8d5212ec3b581d08d131a2489c475b814a1d6a3b5c5972f11094e12981d0871b12ec3549723071a49da3b3cb370762504a0f3c4bb0d52079c1e686da8ecb02943a64757814a1d5a3b0c09d0eb1131eb5784c682b309d40de925f03fe05640d9475f85760eac12f8df68ebb0284736475b8142389a1c9c4bb07251d660508dfe8c030a8435a96fd0c02459a332ce230cca393a3abc0a11cd51d5691290488ea324cc3a7d15b072902460488e6c8e9b0284739474b81423a823a4c0a11c051d1e0508e908e8b02846fc472d813a0922361c6c319bd13a60508e04877b028471e40c9809a03221c0d4d7233e06f41de84e885eb1abc86140f389720bd2064d67f0fce4e4405b815d070203240794729894644f2391c46b2af1188e311937c86ff023c681434384da0deca1d815b09324f54128801d04da02dca1d96e306fe056c1bd84990ade0a74835954304a20d0c9b2424f84da093a38fd133018d1c760a582690f76488238dd5b12185152e143854a8def094437b824a8e3315bc2b894dd27e91bfe9ad83210eda52aa317c62f254d087e025826b037a495c10f94f92d3d1be630796648ddb47ecb7243dfaf3209020e6d13729c60f7a067c1490d4e1c243dc9049120a24042ed88712d861b2c0e680ce8b6f395471285b71c751b9ead2835489d31abc13b94d7233e06f49ba83f909d11b6630793bf04ca594236bc6af2ec5163e251929f0f7e163a36ac55d00ae3f0a296c13d0a5919b6021866c8d9b118491841c98aba0722092d72f024911f62f186cc839711f40e542c5ae620b122d3c4610b4d1b3e13b912488d312642344181ae9606021bac73b06e907060e09366867f0cb419f45078ade52d2083cb23020d0c36b3f830c89ef141c27b443188621b7202fc73100bd1b363889634834b1c3c0d246c788be530a361c1fd0fb91aae99084d280a7015c0298e2c8d4747943fd87ab0b451a8626095328d3f1abc9be82710c691a7612d88368397001c0e546999d1e0d6c3838cbc8d2b4894b3246919e8e1a3479d468f850e4c22346c0570b231274989458b894a53c21efc867226e02341ef811489f3164423f858a81934a9427c80c88d1709c41bb468784d2544a342c0a11d191a060508e668cff02840528e50849302846fe42238ace088c12493908cfb023c69f46738c12127c49788c90ce65ac233dc0a11bf519e62fa950482f705fc0bd4677837a495cabf81ec8ce710dc3da912c8ce30fbc76080ad1bd90fbe05081f7814a37d20bdc17b1de9030e0508df280b738043838e0280b318340218641095a1a9c24f87070b4e016cbbb931312521bc444c83ef03ee016406140298e1600a214bc289052e0212337c4c12c81199e33385d48cdb183c13296128cd7327c8f28c9c88371fac20d44bf897e15840e8466988ce0e0e24f83828ccf2df42e942bf8b4e587415f9776852f1344b8b84d480b7169cbbb84ad0e0e190435386f107de) (ReplayFast.packedGroup 6 0x127435387bf10750ce60ac80a5014239cc004815901420ce400497b302b2028471b81490012226c0ac80a126963aac73085590bc20f9420286050c1e3ac43c781eb235d0d4e2a987f886734b9c74842d986a60b642e94327aac61abc2e785e704a10b662b587a903a1094e23088292b190826973800883eb53fc3f641ed801215d40ecc47909a2124c13e81d9228a1b7c042865f06a1076616c861f04fa1abc36f9145245207d412841038d5e12dc32484590a2e094a00dc327037a497c13a889b2e82011c57b83790ede040c92c93752ee649040f6801b057208240ec4103a4de1ae40d984f501724d24a7a81030a2e019c19c928f0f850de63f188f72f010dce0d788e5099500260508008832720e48bc916480f3056404e84e8801302740048079223a37fa03cc09d024e00240c98df9084e0dcc0ac8e050d4e12d425180750ab225d42f0817f11be23f448594d1099616f46fb8e070fd2105c2fb9244801302740c98df919da05647028127057619f41b98e010c120fbc25c85eb00f2155c2ae8df100120de449688d30a2a37ec237851b25e62544b7b400980f2155c04e8e0107de17ac1b981931bf2182400481591c0a016c3538127057619f425183fd1072150c4968def11a614546fd83eb0fe21ff21fec55d1be237e470086090aea1efc2bd857d0af237dc65c8b51197a056cbd44079813a38041b981931bf218240ac8e05084e1a9c25a84a300ea01e44578dfb0bb611bca5c837887df0dcc04e81931bf2182421381591c0a1a9c2518dff0ab21afc03c8e072f6e37ea1dcc0650c9a0bfa1bcce052cca381a1b9c00906af02743a44193813a00243a48159013a13a48368192868f146c04a41cda45238020d7c8fd125a59944ad834c832702743ac817f0ab212d42399385013a0284a5c8def1c0e0524411811082e7128c2ae93a7072904ae38895f680130024093c09d07dd0236357827b2a2d002604e8159001213a203cc429096a01d424e88e10a290026372857526fa1abc13885cf0ec6070400487d100f20d5c09381732532070cbdb8657011a1d8488e906d0c6d023637280890b5a05fc0ca8ac315821bac3748ab523ea2b2203cc009013a48a40cc809d00125edca4492290d5e03cc2e7937d0ec6181413884b5025601e414a819308be1d840bf808d10d221ac46488d729ee37ec797849d2ebd064ea5c8008825711cca5c40278a32141a004c5cf0f6a09c4357937d0ec65cd41a381930b12094414a801d0386002400e80270ab212d404e85e102fe04ac2658913014221b4a2795831bf504ae04e80751aba1c6cad88f47025610a4a27812f10d223fc0d789768013156425a809d02fe178400484cb1dfa04dc0e688fd24ba06be27c849d09ca3cec23992ac80130274485891310fa21b4046944f0012560ca698ef08327173c9be87630aea1e9c3f083c506f207d422980892e6a09c40c98195068e05fc37284ef0d5e070404e81af0d3e0dcc7af8efd2b0604dc7a3864115810dce3f58baf15921c342d941af813a18840d78eef1e7604dc3f58ac8835f17842ac8605013a0ff40d78d5d1dce47ec9c18b1e835f1fac56481af17250d1e9be973504e2173c0c9876083eb1e9c1bd87e083271d8c35786e50aea027404484b9223a07d407983470bd641b4a4c87e103265374a58959b07724eac2eb83731ebe1a4478645d78f2e14cc90785d6907b1a9c31748338ab2127421386a7106520ee21393c10da520e630496b090674e9c0ef47438c1e491a2e5d26f0b961d0a418c49d08c610ea18cc0b702b6511418c482da12e044c14a91348da70994369482b9cde51c41cb8e6890535c2c46a416f813a05ba36ac4a300ea3a447208e870daa3a32413c46f25e5087e117821e8ffb11bc4a7806509722c0c28d85eb1afe174c20187fd2d364e0c9154825811e373a411d3b10995208622f83ca8b0317c4b80430d8b020c32265c55928cd088e90e84cb0a11032611180c88537178c14d43a988e60ea214cc177053120763da85ce8d7f1a9c35f481b8be2492a40cc47329851876278861c8d8f1b1cab9462f8e124b4a25fd2f3129e5cac25f43758e4e0dd21d4c04f075218ba40bc6a70e0e2c3240ac6552a65204623c910a901f1abc13b93108f572304317478f82b23ad21cbd58d08c20e5a38fc70b0e0e39ba34bd2c509224f6a1dbc03b076d13de0ab8120876f099c305871f00f906760ce9225253d04860908686840309f40b883b7036507c6025820100ba07c21c9c0ff284612ec94287ab2d824ebc300801d0f1d03fe25d928522ce1ad4150948301fe0e4c407912724ce1a5c91d84f70ca60074a5b480f89761ad4300824f08d65a321bec6b506f9203613082671ca10df6126923b05260df41bd92be901709b4ab04781814237ba0acc1590ee311cc89c46638222122c3c0434b88c61184757428d8d520a348a886db0ee258da0acc09d02b10a8e1a582a2876330943314159876205640528680876305641d897b30e8905663ce81588ff31f8c210844f05ae4a2a289c4610a25141628295b30fc61dba3b3ce011bfa380c70385e50e261ee465e8cc70ec6473239accbd036a2aa2331d17d0d5212ec0e8902707661b6c12987ef2009079e61297890be21fbcac181e6849f4a141508663049e1ffa0acc0a102b11af6213849d256507de78d91651e31)))) (q (q (ReplayFast.packedGroup 6 0x115413e86af228a0214426825102c21b9c987405782b20284015801700123a8c3ab84b5265a21d49a58e892b06007474e8e9502fe015c0ec884d1d3e0a541ea958c805700ac05087ac824f059c8e3402ba6960824004874b002e5ecc016954f0be2531c94e802b00ae02843c78e351d1e3abc28a931302fe235423f887d25fa09bc7258161010900ae0508e98802f0d5c004809d0492056404e84e90be24a742f8820d002e159c2f881270576027433e802b097203cc30e82e88057531c04e867b024e056404e80a11c0237fc34f82710c0e13bca998e06802f17c40ac934b09a6124403c80170d2e21ec8f280a102f5005e0168127298e4d2c0e285f1013a00ac15d867d253a069c26984a9092601e4a4480171e7e37ec7788f231e5e1f540c1855f006a109c0e04017813a04ec6fb8df11bde37fc01f8016827702740dc813b1dee3bbca05870d0c0e3bf209dc09d02763c84794940b0e1a181c12041b99e663d4ca0586070e1a3d6209dc035013a005c76d8ee12816181c3868ee6802f060c2148075016204ec9c5887f002e06e434541c1816204ec138882c834f574c1e782ea82f702240ca809d1bfe381c0bd822a805717c411a938508e613ec266802b25ae0bac0b640c3a6b624ac31d402d805a030a0bac479037a4dd4249943e82df06f4088867710a62ae4125966b251d044639b86b72b5d03b616284b708de2c0a016d24f013a1d24004809d005a0922033d4c71bf500b601681590112019a016c02d013a0224a638ced004d00b60ac809d005a083c0ac809d005a02246ac94c7004f0a0c35781bd1e5a173c0e0868b0f9202ec013402d805a17c4076929d02dd03b604e802d02ea17c414186aa817b1abc13b919d29ae06f49be839e805b0564044802d00cf09dca2c86af233a535c1fc82b9068217c4241832d01da4cf40de8377091e5db405d8380805b0564b4a94d7264a06f413b86af0cb20274044937d0c0e173c0e095830c6a0ddc3e480bb058e009e30d827728b206f405e91ed29ba00b4013806681ab11bc25f40c3a6960274061867f01aa028472f40d5834e4da4144932d02b20024044817f0142398472c85f10a820a5c0b084d301aa398c2778479032a07ac3b685e308a5002600483792f66226c08881ed014238920f6c1ed022200241bc889b2f660ce425a857502920fbc239932d0fda41b4ac994b929fe421c272908b12da17840bf87bd09964ec427c43ef83da04440048379067212d403a80a111364d2c72a81491136396c72f85590bc20a2422141ed822200241bc889b2f660ce42ba81ed097217ac827906d235e52c4808837301423954b5787a486e73894805971f201907b619c86a709460444004837911365ecc25a807503da403c0bf83732016109c050939d07de23f4a68896c86e711cca5c8373202d07b619c86a709460444004837911365ecc2ba81ed0bc2116423987ed22da53fc12a82e312d91166050811100120de444d8339096a01d41f7896d106639521f7c5e1022200241bc889b2f6653fc2db41ed80120de444d8111034f028472d411180120de4973934b034e04440f6820981423aa20d3c111034e082423c949907de028474543ef80120de4a4c81112f660ce430783ef014238c2104c1a70946044400483792f660ce410487070c16116426383ef20861ee40c98e3087df05240d184e702aa0fbc73e94ff20bd131ebd990f72062599445e89331cfa456ca7f839520ad1166104800906f25ecc2f594b108b2131c0508e2a898f00241bc97b300a60ce42c880a11c591166a4c845f0bd652c410481a7067212d403a8149007e1164b8584e7014223543d185151d35116600483792932117c2f594b10412182c19c8707034e05640508e930daa22f4a7f8e768413069c088800906f2226cbd983390412526422f868500120de4bd983390086456422c88cf208a176c37c44598292139c05087a31d65082635384c7207e444487987090f72150a0d3c11103da00241bc889b067202242fb904f2452109426380f70e0e028475340f7997a069c0db873501ee2e92088c0a1022208241bc411182fe07b400483792f660ce425a80750222156471a8e2b09461a9c30784270086237c456890b118e132c21d83d3af1638e2088c5e10ab207b4004837911360ce40a481110bee52e4914845f084a0f4c34c8e8c822304440a485e10ab207b475b862d1d2504460a4817f0ab207b419c84b50996242c47f95f502223a3a0f6c00906f25ecc19c84b502b201d4996934b05124da4097958303da116406a86df0dc617742fb97cb29ca141c2ac80a10a32110c7438e8d2a663a4a28cce2d1c6654cc71c445983da00241bc8875003a4da4144934b265a226c0ac857526fa1a7c9a186af04a256948fa8b61078a47642fb84590a0f02840f6800906f2560c9a5932d06723a9c745868d1d2d116619c85e102fe114e5ce8ba30dd22e6a1bcc0a506f1101635780f287fb406c80e859120110de69a58378819b041406643ef8d2a41221bcc3790eb90faeafc8e3c86f3029400483790fea58fcafc973d0d021d6c0bf85e10142514c71e437986f2002492780a11ca10de6004837907de0fac8a180490d010fbe19c80752a9a0284ac18e6886f3156419c84b500ea0de419c80090aea0fac8a181d9008a560c050882b1c4d0fae0508e7086f3) (ReplayFast.packedGroup 6 0x35f20c1c0091b0d05fe0048d8482b3071457383c712564d6cad6407b86164a6c03d411d895a3c9a07bc7eb0962178ca6c40998e0a5d2c95e8098819b0cec36b403380660332068caaf100e2ab2052c6e5081a1fac2f184968147108416b8177165902260048e1701122f12050c8c10751022600480891cd6385c25e84d101423a5419f86e50bd63a742fb84791d4a130440a8e9e8143002470b808925c239aa044c0091c2e01e475086a70e1602242f585f71d3a3a9425887eb01461bc4050863d07e63a52051c2bb011202fc2fb8ea50bd63a743f584b10bba01e4750893f121a2424b1d847d1c8a1eecafc8e7a8143002470b84bd011217ac2fb8ea51d3a1fac25880791d421c2c35386f10c8246bc74f40898012385c3908e8901123a7c23c94688113002403c8ea1002e1a9c70b961d22d23a54496806126720bfc84288e7052a18f4ac38e9c80f3002470b84bd05761b9405f917d00f23a54ac58061259245fc99c91430d5e09f40eb9145055a085c0248251010a047413f8359264617341d940798012385c15d80bf22fa12f4372844900f23a7cb8e82390c82450c357827d03ae451400c8acd04a2021404986550f62078c5dd82d317ad01e600494071c2d01d623082be80571b942d685e30835005e12a826104b637f48bd8e5880130294004802b01121d72004c08900ea00240158017014601e427284ff09f6519444d8bc71cfa02847458e311c8e034472d4079801217c403c8491001201d4aa7889b298e133c22f80a1011200ac68a80f680f301d4004808900f200ac00b85a50b4605ac3da8e7d2a9e226ca6380a11d4e3a2c72d8e970e0e144a07bc08900f200ac00b8ea71d16396c68880591d2d0346180803f01a24efa076c2d903a1027638488bc80eb00ac04e80750eb1028e72e800880eb002403c801702b2027488e80d5291201d4076819908c2028a076c009103202743a240a3a3ee19cc46a4075813a005c0ac800901aa206433e85f10ac212e491b80791bf63d04797849f03261ed49d184f100e901e603c81590e9a0024a6380091cba0024015801702b20224882910f2a9e519444d97b321ea39f4844904108c20e0c7554089ad2a002203ac4fd046d0026015800901424d2c74e40538f6a5acc227402b8142014c015917500a600acbd980a5001239aa029c009013a37f401593850966005c0ac809d00ea5db42f88df91c0a37c4213849f0d4e157c46f88d5298e37ec28a929d1c0100ae0c181eb01122f1c015954f0f5e060c0f580f72a9e00ac0448bc702c2005c05180ed213a014c85196dd24be418a029d22900a503de01581eb0112060c5e381ec805707ac0448183178e0564015874d030607ac044816124be005c0c181eb0112014c2fa8bc70cf200ac3fa86a70382127c2b287b502c239440c981ac805707ac0c1808901da00ac02080530bea4fcc2728161002e03dc014817f0d9a06b6914925f202105fe0f580530bea060c04493f309ca005c01481610146497c72b40f780a648a40c181eb00a617d404485650f6a4fcc2728679178e05840ac80f701463ac207bc01702b2028c38a83150c95022605280f701120ef207bc18303d6553c044802b0966005c0ac80a1014a39cc73386a7084e25ba044c18303d6553c00b86bb1136014c2fa929d084a16b40bf820f01121a14050835a8113005c04480f70e0e1a120bfc18303d6553c00b86bb1136014c2fa929d084a135422f802b0b5a0564044849f00825abc050843b01ee231c89b93ad1c921c1c726405383d6060c2d680170d7602240298433035a226ca328bc7032a05fc2f8929d2d5e10945cc81b7036a2e3c8ff8a9a835b02940f585f10306083422785e304121fac0bf81eb0b5a056404482350aca47941158b57160247acb6d8c87035a2a9a11ac01700a6127c259802b04121a9c21395fb0779083610481eb030605ac21085f1041908260ac876480a7014c104420d8b5a005c0ac82d7014a113c3fa87eb0f76178c64391e51909014e10681eb030616b40ac8089113617c4aa78bc7253a41fc83e819500a508360f58e5d041207ac0c185ad011217c4aa794c7178e065410780530419083e0ac8746841b005c87390fd2dba3a4a029c17f02b2014a104c0a5030607acaa7868083db553c0ac877483d7060c0f5889b03da02849148209041a0aec00b815900125edca5c84731d4634246868e9508be0164744420d80123962104c0091d3d07b605081ed02b2002475141ed830607ac44d802b0966005c35d80091d4a396414d87091c8a53fc73d87e30f7609941378c5283d700243ab41c1893e4fcc2b284e50f6a1b620dcc79107ed069e02086cc8307060c004872c8307060c72e802b00f2531ca5c8017013a117c23980a11c0237ec6fc94f7093e010430493c68307056404e84e9013a1c0c0bf85f10b5a005c0ac87090fd6178c32d40538bc616b4115964723ca11ec5c68ba1103e2e7a015c00900a600aa0bdc5dd2539014e029809d0f01014e029889b0eb5014eaa7801702b2014c80a85f1253a531c0bd40538306069c2f8929d298e005c24f8053014238b49898e32834f05640508e368307060c2f8801702b240dc94e94c7206640b4b6e8e2a8307553c805417b86e6404202bd61d202100b62f18c7e80570284717401780ae00ac00b802d038a553c2f8929d0277)) (q (ReplayFast.packedGroup 6 0x35ec21381af01be23b4013899d017a0f3c25185e108fe064c8b287b9118e20d4b2785f71479004e06f88ed0026146c1e384b10a1e109c0d780bd079e1a9c013899d0946079c236845903ba17849db85bb0daa087c30e41e1878e037c47680bd079e009c4ce88350f721fac2ef866a802706bc238847f096e115c31e9229002602f41e78027133a20d43dc80df11da1c2401b84270d4e128c0f3855909621fac1ce86f109ce24ec36a82c911be187452285050a6d06be06f81e708fe07840d781ff158a119c9148d7a83ff189c04a41af906a12dc22f81e108ae18f40d79499078d06be05e83cf004e26743dc80df11da1c2422f86a7094612c43f586f11276239c47f892f035e0d34b5984351589078622f80df11da02f41e78027133a143c28d83c70ab212c40f081ff2f6e20d43f595b9035d07fe013899d0a3617841e341e18a36145c28f850f08fe2b142338d7b077211fc2338d7b078e117c06f88ed017a0f3c013899d03ce11b422c85e103ba08bc0f088350bee5a1c3c891832652189430b87f283c312c42ac84a30f721fac2dc890b11fe24bcb5c834c83bb009c4ce85e101be23b42588559017a0f3c23d9229106a1ee43f5847d0b7223944be40df88fe079c056942d08f502f605e88ed0976079c236845901be06f413b94d703fe123c8a88719283a02ec0f440df81be2b1405e88ed0976009c4ce81e708da11640ee827729ae07fc31581fd22a21c641b8941d078a1f5c30281e10c36537430e842b09b6238c07586d483bb1aa4a0a81dd0db5037e45b81e6817b02f46bd880f03cd02f60f388b7158a11fc23380bd0a8212dc23797b7106a1c3441a86e5293219bc1e340bd83ce22dc562847f006e009c4ce80552a920e5c46a86d51192012c418860526fa1b9424481e6804f037c0f3845908fe531c01380bc81bf079c3e688ed08822b1472e8d7b079e531c2a0971f08fd02f60f387cd08f602f42a084b708de037c13b864508b502f672e8d7b0f9a23b4387821b03ce110456284672a92190446c884f281a02f211ac5a507a2168a0f3c47f0e5a079c56293850daa08d409781490262267430e8567103508d61c883cf08fe079c56293850daa11cc08282351af6447414c94b911da0f1c0f38ac508e6560c2a088350bc61fac3848477133a17c427d86a3199111de38487eb0ab2128c3dc81af2c9a2a0c8f28a868533079c3b88ac4846b560c2a0847f046a079c56293850cb2215447680e120da03fc14c4391ab06150423f823503ce2b149c286d508e604141c88d7b10aa44e4476439183ce2b142399499078e11fc9c286d5046a5c8c23b94cd0aa605dc2a6899d06022a4c2f085c083cf11fc338839111da12ec21995830a8208d4231934b078e12ac0f383cf22b2231c46996f129890e4623f8587133a1274ac18541046a118c3cf8d7b08f21a5c2fb85eb106a0e441e7915922f21be21c8d5830a820f1c2ac88350fd619c411a804308c6127425686e526fa09c430284ef106229246588391118d1a5eac18541046a161c4ce849d0f3e1a5a2c3c47f0b0e0f3c2f895830a8208d4b6e8697a53a35ea2c3c5f1253a11fcac18541046a35eca0588550e1a041441a86970da9004e88e83c6801b128c009800d2c9d0d2625192b90b0d0a661e78d7b106a1c4c4ce87b920da0e4c1a482988e6b05f45cc450d8ab21784286472d815a11ea381d31706291bae3c996328dd31d54b6146e7894e09840be898289931ad412742fd89920a7c19f92e125be060404b802305f918a6251964c8b2b01dc2ae862926fd121e0de80f5157604341b592568227004c2438112801300242ca44eb801213aa1f8c00907e10c26004830886bb00241ae434f80120d3a170c00905c10b3600482cc8dc70024b7d46d98012304236ac0091d751afe0048d788d6f00247c946ab8012387234cc0091c3d1a560048fe68d2300247c4468d80123f72345c0091f651a160048fac8d030024707467f801235a233ec0091ae919ee0048d6e8cef00247be467380123de232fc0091abd196e0048f728caf00247ba464d80123d9a325c0091ed518ee0048f6c8c6b00247ef462d80123f12310c0091f0918760048ebc8baf00247c845cd80123e022dbc0091c1516260048f868afb00247bf457980123e322b5c0091f1515960048fb08aa70024761454380123ef22a0c0091d8d14660048f708a2b002470a451380123f5a283c0091f2913a60048e16898f002470844b5801233c2259c0091f2d125e0048e0c890700247b4447f801237b223dc0091d8111660048d2a88a700247c7444980123f9220dc0091fd50fe60048f6e87df00247bb43d580123dea1e7c0091d9d0f1e0048eca877b00247f8439f80123ed21c1c0091ffd0de60048fe886ef00247dd437380123f021adc0091f710d660048fd486af00247e943418012384a19dc0091f510ce60048fd8862b00247d7430b80123fb2175c0091c310ba60048fcc85b300247f142d380123fba163c0091fe50b160048faa857f00247e4429b80123f6a14bc0091fc10a0e0048ffa84ff0024704426f80123fda125c0091c3509260048ff8846f00247e7423580123afa10bc0091f49083e0048fa2841b00247cd420980123e720f6c0091ff907ae0048ff483c7002471041c180123f2a0dbc0091f3d06d60048cee835b00246b841998012) (q (ReplayFast.packedGroup 6 0x17ac11b94b12dba0afa083c6210b5a178420e948d01ee06544df85f706b103ee065804325ce0d6a065c6a70022006c0218065020a05241328301019603ec827906d06b25c34b6140fba5ce0ba2065d4d111fa24040068871019501962518575068241b40b3916d05d60d7412a85e108e60b8a021d7b300360044307804304fe05540d184c729fe16da021c01b0022128c03294ff0086052408284e702aa1d0c06788cd0482456c82793171cf9010e03294ff0036183c02197b30022128c353863b0f7e09940c9965307de118cac5851880cb0194bd980110c9a052407d40658022006c307810708665ecc0e286bb0346019433b87510df10196402904f245217dc0328195084a1cd207dd7b300360044251864d020a139c067818d01f5041e2f085e500ca068c07dc56b209e1ada032d7b30cee413c32b401b80221aec07d81070222019400d96030a0e15f4bd98483034607240bd86d880370194083811101f6004425186a711360cec2e68427006e006c57b864b020a139c0e485950bca12a40b7c963089d006e44d810701f6004403281110cfe15d4372801b02dd019608381751136004407d833b2eba1fd43df81110946064c2b2801111365d743fa814f277a45ec914864b04aa01942274175820e044407d80110946580c28397b329fe25b424187bf03264044ac5820d08c61f1c23c9499036d006e92f801b02e103ee00880fb02ea0a2c078418d89464c5c47e8901226e0034438938d0b6e00cc32641758aea059c145850682cf5ecc0fa40fb80221a9c92784b30f7e45b412a906d036e15640ea80fb0e0e4042088c6811136125a083c0ad013903ee8b68255009211d43c295930c0a13946b58348813b493c24b4011802202749278208813b0274353954f022205840b380fb08f2041c19d85cd0c96109c24f948d29320c5207dc09d0022553c07d811102c205ac056816f8d4e1aec372833b0aca141c3839215008e09540b7411180220274083925f0a0d041e05680fb8022125c92f954f0682004424b809d0d0245d413f80412a16131c12f849f084e1a9c37281610b6e03ec12592cb22c6587422f892d0a2a599c25f82ea81f702742f88011092e542c8ba816101f6011c0da86e508f209d40de811102ea58c40f486250c060c74083832d06560ae4b3540fb808e09d4243400b88be002a008c011013a06acaa780fb06821a0424f81a5024f531c28a40fb8cb2071435d954f084a08e430582192dba02b419d82c500a7119c2378bde80230274008818d2a9e009e05e833a8023127c2198427038a027435386e5035617c4008824b0aca1c2c014802701f6139422f8463125a4fcc14d8579097e599c18540118be2183c24f84270d4e06b42548491097212dc09381af039e0b1418a864b08c657ec8ac80110b9a233c3fa86792d12176c02941cf893e109c353870b0052589c07d84e508c624b49f983392cce16220d7c49f084e1a9c34082eb04fe00a4afd84e527e616da0d6c479287d06ae04e818d8112061e0568684813b1a9cbd9809d050a5194a7f916d0382196c3488427093e061c22491af223a12a4afd82d8830f0274a32828522da070444d8209035a19f404482bb0d4e1c1c23380590a2611bc3f2409d830e02740c3835d0a86531c72e83772dba0dca0c3d2e71136125cb018209298e3974b90820c813b5ecc0c6809d04fe196ca638e5d0a325b741f7409d8c1e061c04e845f2972106c0f194c71cba5b220c6d2e706820704a638e5d057e5b7411b4187807e099400892cb0496397404440df8e160752032c4e70dd1002e032800b01be11ac93040df81be03c6056849681bf589c05ec0ad0681019605684970496589c23a8340804f08dcb1390108017493c3858641001647dc46c884f03561a9c1f386590d76009c36c96030d060af4b0e40278e16190400591f711b2213c35383e705865564341400b8c821c2c02a924f092e000400582150c162234271401388fe004c2a0842901be23b4013899d017a0f3c25181e700ca03c41e38559030e2b142318037276e073c36a861d031a593caa688c70aa65cb421c418d80ca009c4ce80f1078e15640c38ac5039e1874009854108c64edc36a85e1017a0f3c0f38a3d0bee161441a87e30f7229120c3c0130a82015406f88ed004e267405e83cf0946079c31392a71af653943208465147e3f0a078c1af0bd612e403280130a82037c4768027133a02f41e784a303ce11b422c971f08c600dc6bd81cf0c3a15b40c381e111aa2324997843b03ba1b5430280f1031a28f40f985e52b9e20d20f0c1cf0c3a15b425c85eb030e004c2a080df11da02f41e7971f1af6118c0328027133a079c236845929d6572c31e850f0ba6175420181f32d2220d433397d883bb15b425c85eb030e009c4ce80bd079e128c0f3846d08b24cbc21c843b0daa13942bd85770c0a0634ad98c9d03e6573c3f141cf8026150406f88ed017a0f3cb8f8d7b006e118c03284ad08521a9c013899d094601dc2ae82c902e6593446a8835118e073ca7541afa0da2b12032c0130a82037c47680bd079e11cc23c8ac52e3e35ea009c0df03ce06bc0098ac5009e189c23594b703fe0d1c29297b703c1004e00981dd078d004e23780df11da02f41e780131af61c1c35381e7104e253c31e847f00ca25a490a93230422153a0eec46f0026) (ReplayFast.packedGroup 6 0x1aa425d80630036076c3bb8065008639f42a1835b07364eda032c7710069010e01a86a90036076c1e68047028e00d425d86a900361ddc0ed8063018245f402185070d020fc418a868506760414afa84e70285010e01a84bb0d52006c3bb8043015a13a2021c0f1017a095c0238301080e00d425d86a903a2006c2b7857103b651cc24e83c1015a092c0da82eb23f60f2200dc063006a12ec35481d1008e030400d81f90401006e03180470182030c032936d26d24d6c02181950182006c0a38301156e03145498618818b49d458982d7035217dc58b40c380c600d402380c10ed605c2032c063006a1aa436d84bb0d525e243f7822d0235018e0318035052250543eb915109761aa40e8947303b65cfcad885fd0df5018e9a5917d006a0a44a0a87cb22a21aa41df84bb03a21bec95f80630d121db2031c03505224544bb08049296e1e8201ac03500c645f410b4063806a1a64058803500ca030c0b5837902be1a64023932d00c5030e02381c5018a03040614065806a4da403240c5806a1a6402380c50c5a0a4422a94d522da0de40af806386ae139c2eb964910de018c88e83bc818b00d41c380c5073e00d49b4812f265a0d5c02386af26fa173c1af80f30c0a1ed45e383bd162a0de2062c03522fa085c023830105761a641098257025a031413e8bb2808f011c06986572f660c5405682ea81a71e7401a83d500f35ecc032c39f015a1a62023c04700ca5ecc013d385004d019602383f9265a192c056827e808f01e406984bb0d52011c32d876b0eee0eea023c04722ea13a2023c27d0b5a4ef4bd99027097650549f681fd0d0a150c20386cf0d0a0824023821300c9034e01a837922ea0f5203cc03501a60f54813807881a716b407d80d31e3e09fa07dc14f026e03ec16693bd0c7503ee35484bb03a251cc14890272ec250548a8865f0c9a11a43b185fd2b61034e01b85e10d5212ec0e885590b5a01e414890272ec22a8423184670a320fd41f740798aea01e2058c0ad073d02569de83b080f300d4357827d228a450c1288085008a0f540b884bb0b3500d601a82892f6621d49969369005e007409786af0b9e0934128829d0f4e0f14a0c85e7082603cc08f82f5012a09fc1fc865b0cae14642f0855900f10256357803526d221d400e828904a2173c126829d0bce03cc1e287a72832104c3da937d0c0a04bc996809506b6150c58a8e7c812b00d444d932d26fa18142e787b526d221d400e82890d5e09441e2824d053a179c3d39419082603cc04a812f0602034c05882d905d604140d840d3806a226c996937d0c0a173c3da936910ea007414486af04a20f14126829d0bce1e9ca0c841301e6025408f82f506820afc082885503b208da058c03511364cb49be86050b9e1ed49b48875003a0a243578251078a093414e85e70f4e506420980f3012a047c17a812f162a13a4289810510aa07642244095ac0612cc10483e1036d018e22f846308ce0a6c2248579096e07247df85e5049100d6031803480f3118c55040658d220b640ca817d16ea2b1c5bc40478a86095c104403584fa019406984c7012a09fc0208035028e03ec03c84e7008e092c05885b70d5e15a407985e105d5011e01a80fb00f209f406984c704fe025437283c1008e125a07dc27d0dca03ec023c04707024db207dc03504fa034c263827f028e125c0ac816106a1034e13f84b5006a034c07d812500f103ee1c3809505c202c624e84e701624e7c88e82ea81a709fc8be824b070e025401a8239092e085430680d300f205ac2c085f105ce16dc1758195026214a455940d3812a033e0d182e0812b09f4031916d06810196022808280c702b401ac03522fa141a01ac27d0d02019419d8063012a0b1423184790d5e1b7c3408035038a033c25c831501a61a149f68b070f9e24ac1f8842105ae318a069c6af0bc24edc2ac8aa12892192a067c6af0dba185430f867f01ba075c17b84cd0aae56c434285dd0b9a04dc550409580c61abc13e86dd0c2a187c36f86e50cfe037425b84710e360bdc0e3810280c7019419d86e5038a09f434082390aca0864031860d08ce0b1425b864908de53b422d85c717bd019637286af0cfe037413e936f009255ec985856500c60b1425b82f50c9211aca5b92fb0a0603f2031c68110aa041404180450c95014e3888c90808703c4283401b8fea02b4263400d89620a92005c00d015a006c0e2800d0016010c302860f22e60d02021c01b038a0034005825b0e16004425186a7227a24c449988711112456c12d804304fe48641a095932e7a139406984c6808758fc9de84c70b6e07541ca82eb2966078a006c01b038a004435d86e500861a040318105001a08e42b2860b2dba08641628053009252dc04a83470a56149418a85e11539014e2b2833b084a014a006c0430d02018c08280110292006c251800d0676139c3a180cf119a113c8ad904f0e050036021868100c6041400881490036128c23a959309ca033c2278307062a1c0c47e8901001a21c401940638086192c0318315002258fc25c85750d7617ac4b1835280c7010c00d801109461a9c031833b2c7e1fd43df94d1244a1b4a031d63f00221784021801b09461a9c3fa806303aa0b8c38384750ac9010ebd9804300ca4b9c1fc40658086006c00884a30aea1a9c03280fb02ce53fc08382e9223a))))) (q (q (q (ReplayFast.packedGroup 6 0x36605280cf04b60714024918d025e5e1418d81b10e423a0c15d81af08ea11ac73f823901b2195426e8e78835f128cac9917309ca1814374913d11d20f7a052c0cf04b602f415d8407029e1efc0d780152f0a06c40db87e3014906de06180ce83631c2c38a914f08ea3ac20d7c0cf01860aec0e280bd019e101c3df84330c1e1f8c2108c8b280e1092067c147019e131c3df81af000a183c0aa827f277a1fbc04a81e30aba1c5c2f282de835f051c25d80bd038a0aec8c697c30b52092c11c8715042a3012067c0bd070e58fc13f80cf2e7a0052067c60f019d026e46282b315f209ecab8809b251a008c94b41ad8a2a593434c41ab92c60e0a0d4c4b90ac214fc29986670b4500c601e80310029066e0f182eb0fd61a620c8c191089e0b1c5fb94611eb106662339648832302b4756418d874e0e920c1c2b30d6a23148de922c82ff006c0bac0a70025051e095800b0d31050e0558e728283078c34c814105d504460888680828303dc13f41318156004a096c0ab1c0504ae00d86aa812b02548a785b6812b04b4722845f0256001423784791c9204c42ee85f70bd6393c72395d7276e388c04a8e4b0c121c4c0a08df12f6658fc71e82df1c7d05060958005016a2c7204ace471c9e3924721812b0b6e12f404a8df1015638f419f87870caa1a847264095800a391424e97b3012a45f471e8e4d034a38ea098cbc50b6d04b6b3485b682570b2c2db411b8206135a08ac6471be204c46f741139bfe00fe0558e6c800b005405e8df9000a3a441a08787025500561a0966902260d0408a963f1c560054720803f1d164eb489b88fd02622f147478e89062e04b208ace8f1bf2046c08a813dacd20d0208dc0051d220984133811a822b3a246fc803f1d16178400a8e41026605f474784a70abe044c0028e9106822314b0a87e91caa00ec03e885b226e239408a85bd06e212ac4058e870a161eda00ac113000a3a449d795f90029046e3c58e668227001474897850681033615984bd2c1a0bf201fc0050f3a3a42002c341097a00141c381751bf200fc0798113019a3a3a089c17f011200141a0803f01e639042ae8077028e399c251929f125a59348428e86807f00140bf8089028e399c745803f1d1e1a9c385825f03a9043e3f58bdc800b001401fc0bd028e00560958df8800b051c733811b1cee00141a084bd099e57e408940059d1e39dc0a38e6726963a2c00282dd023500160bf80890ab2117c2518341097a01dc00281790126050c23c8e8c800b043c03b817f0112156425884a30d4e051c73380151bf209840a08c0f10b6544c002800726310056258817f0112128c35381471cce0a2cb1f8e551c5600fc09e931b181e005421488851d0e138c2388e8c82ff0d040bf810f02262f120bfc34102ea37e41228e4082eb04ac0a3c14702ea552a0bdd28127560b020bac5eb028f0d0425e92df068212f40a384d282c31fac2f181598c82330a0a3c341028e51846fc41478bee051c74784a700e60d040308e8708523a2c74985f101121564b2788fd0271051e01197070681050e1a0805100c2423a089c1130be20222089c5eb022504ae0558e66824b0644aed41139c8215740928df9094a04cc03b85dd1d1612c40be80ab1cce17dc74984cb121623fc43e8139071e044c7478e77050e25da092ce410bd63a2c0928e672f6638ac07b812c824b390409280890bba04ac096c5f71d2504ae0be84b10e221fac07b84cb1c56243cb1f89112a1a39da092c5e90bea45d47458e9301ee38aa08dc0ab1bf104460558107803611fa079c4bd03164a040798247012d040e159927b012e008c02e947f20f2065a07ec4bd2a4902965b58c8f2a1e314a047c4a524b901be085962e80a749441a24025a696009417d82f926a2014c05681b480a7009439f833508220374047867b05564ce40298c250ca5014e06e80250822023c33d82ab0e760ccc37e87ef0ffd009601280530822023c5e2867a80a700945e282bb004a0ccc39d8803066a0cdc35f817f0572066c0298199246a029438785e1063e2e245d486ef175d014e029818305760ccc012873b10060ca43c8924507ee01bcb9d40a585760ccc19a82b902fe066491a870f198233243778c5e80a705fc35f8025100a1c44052402586661cec40183290bee014c35f817f03061fac012867b08220aec07dc40d084604aa029c2cb06661cec401805301f617dc6e9808f015a349207dc4bd01f6209406e808f1a062bfc44d97b31b46362c8d79583020a372c42a8dc481f717dc199832905761034211812b015a3482029c2cb1b92023c0568d12804b023c012840d00a5032e28c83770d1a032c31a40f180e64e82069c45f08e62512068c4bd0972178425d83bd018a004c05382ea818b006c00582d2818717dc5e240bda8ae011a042c40101c9011e00d80470d5a021425e81d10ae20d54023801b097a45f48d795a4810b1ab439d87390e5e0a443e586e122fa10c4ad24047808e006c22a82450dad0196a0288030802025a031c06300d203445584063980e300c4038c04808f1abc023872b0e7a018c00d829122fa12f426886dd08f218da023c01b097a07440238063803612f40e8827d228a094436b811f0109011e00d84bd29aa55bc0af80190ae6024c2e1954a808701541fe8397020a2154831403581123a8a00dc047006a) (ReplayFast.packedGroup 6 0x3cc26386990d5212ecbc492850406093a079c0ab0f3600b206cd6690056131c3ed8111050e5644a80402b81e6098c06c824b005604a40a5810f01c20012094c02b209e0364015824b01e6098c175814b021e001409480350b1602ac430868122b6207404741298bea1f3c269849109f6168a087c3cb08c203debdb8514805700ac25d80f301b2078c25c82eb092a00d40cd8491070e052c20580f7021e25649c8815d065e4c940948b2c821f03640f1802b0972102c25d824b0d3212dc28a86410e1a066c1c381c504fe0c040878c7126b624ac849410f8ff6591c39387370642193c63240f785d61a640f18095032a14a40a0887b0be24794115402b81b2078c07981c50056044407b84e92d2a4df48b380ff0eda173a07bc58b092a17943de886105d6456c10595df012900ae07980d903c603dc1758495006a092c34c870d0be200aa07bc0d9049603cc131814b20da5264410800481e7005406c801281df1e1c05140d981b20b2c00240d9870e071400a80d91c024d2c077802d014608e415182571c0a03cc6fd8015014638146ff84bd2f6e108416b8e070982043a079c70f0c1a19042308683124e249444388d32e224502077c0d9002a4d2c6ff8e01097a2f143c3833f09a2381423785f71bf619543508e0681b30364131814b229e117c1e5934b1d4d03660a58263097a02ac0168bc50f0e453ca80845f006a0f2c2fb96bb1d65033e25884ca80af0054009814900ae37ba051c111043a12ecbc485eb0205027623c80150092453c009409b897a074202bc015025e04dc91c8df0809302ac01640418fd60562016c6af00ae1b7400a8df5009200140208e6d0d0212f412a827b0fea00b473596bb02dd00b613b8e5104f6015c0248005008239b434084bd01ba17c48d782f31cde113c16b84210c1a00b202bc0151bea015c3238049000a01047368681097a181404d82550146027c3f38e6a813718140208e6d00ae38f400a8df500920014250803d0d0212f435781d112c6113c2f1809d013639cc25887eb2c76242c464839b0875027622785e3002a37d43fa81b305ae10840de8e5107ba125460f85f11cd5015e0248005008239b434084bd0d5e074406e8d01002a37d43bb85710ade39ac0a680571c4e027430294dd1ca2028c18687f507ba5aec217852d089d028e12a827b013e1fd422f96bb1f7e113a04ec0411cda1abc34084bd0eee39ac2f080151bea05340248005094200f40e885571e5a095403e886122b64cac2c64057808239b43578681097a1ddc73585e1002a37d40a681d1009200142ab849b07ca095498f4049808239b43578681097a037468080151bea1dc47398473270a3efc713844f0982051407b87eb1c7a1ddc0df80a322760fa2020c681002f12f4bd84015802a005c06c80bd1ce1005e00b9461002a03bc73680cf1ce61a9c02b80350946010400b916d04aa012404085e101e638f40af809d05c6075423a871e81e7015c0678035002a03bc7368e7309621a9c2518041002e45b412a8049010204bc0be8c0f125a5b0c061844e81df41b40204057aa9e010600b801500ae03bc22f8041159e0272077d577002d010600a80d9002e015c00280cf1ce612f40208e510cda4b142274041800a005406c801700ae45d47138041019e39cc8bd82552596501c7374057819e005406c8e730d4e005c0028e6b01de015c713963f008a027404187bf04aa57549278e5080af03bc00a80d91cd6005c002932f119a456c02b809d03be0e8c73680f31c79015e00b801501b212f4002828b1ca2183c02b8019012605e497583ea81df111400b40d9a8c2005a067c0a5002d0276a3087f480af58fc00a808301020a140b5815f1cd6389c0d18e3c802f005434087c5028d0056927801522ea005c24b8e252a9e531ca0380051cae404402b8e5f034e17cc7304057802e005424b94072a9e04ea00ac0bd002e02749278e5f1cb2015c00a916d08e641b4aab80c304aa564c72d86050f32398a02bc017249e396472f809d00ae58fc712814909ce01040678e610fde398c1ed87a2819f010472c8149019e4044b5786cd0f4a5edc72b40cf88f248a4a4c8e631cb61ee418b84af08f9015e72c8e5f0576394c1c597851cc21a9c38581d51cb6526480c847900ae395a04ec09d002f033c00b96690255033e00b80cf01b2051c25d943e81b3033cabb8016819f005c22f8479019e036400291592c4e233c4458135027a3ac456780ef035d04f606785f3002d04d68ba85f31c6d0366aa78016819f11e422f801722ea071413f824b09d6051c38a84bb258a078c067813d00922bd445e84c6819f005c8ba827f093e089456784c6814b0acc93d86b5026a4f1200bc0a5002e453c2744017814a00d427480bd1d42005c0e282bb08e611e411c97bb2f72109409a8bb8814b02f4052812b01b2001424e8171012a033c23c846f1d5e3a6430681a503463ad48658e3482e302f405280d9000a127409593bd01e638d4754850d1d5e48a475b82d10bf50366052938522da463409584bd017a071415d8e3504f25e1474086ff02e23ad4203830101e63aa439080c32a4a3adc21087eb18cd033e8a7812a814b0294b9e80a52c7e033c12d80050c1e036422f9159119e176c36080c31c72068cafc866481b3453c06740a5819e029406c8005088a06beb1397851d05)) (q (ReplayFast.packedGroup 6 0x1404780e1005a145425b8722805b00e42ee802d0496005400984a700e600ac17586990882125c2758267018e24b426a88d32c9a117c2d7844c8073023c016824b002a004c01c80050f8203da01cc039017213a43df84c704da023c016802b072617dc12586990e0e005400981b5096a310413380a2817302ec047802d0496005400984a700e600ac17585f5013a001407f86990d4e12c43838a65115e176c05c84c704d2031c620826b09d502e6047809d000a19e405c40bb80721ed4047802b05d615642af84e90b6e17d404e85d1007713ec0024039811e00b4125802b05d6005400980bb0076122c2ab85590abe508c27485b70d3217d433c85090e0e131c13f826900725a8201dc015002600ec064814d09d1032605d808f005a092c00a8013094e01cc01582eb0bea03fc34c86a709621c1c6638a650fa622bc26385db04d21b4201dc0bb011e00b412580150026129c039802b05d606d425a803b09d217d407f86990d4e12c438383b7198e2d4453284970b42111c457403b802a004c253807300560bac2c688fd0192001c01d964f069e125a064c0150026129c2c688fd017600b4039802b0242131c1c9955f035902ee04780150026005c002978b2ae5023e016824b00560bac00a8013002e078c04784e90ab2177c05d8005006255cc3e093e909ee145434c84c7096e132205dc1e300560bac04784e90bbe1ee42ac8015002606d425a938504fe00e40a9819f0242099c26380a38142125a047c08f014602e62db80150026129c01582eb270a110413f84970a52099c4c140a3813a0012047c1e3005a092c015809d011e001204ec02d0496005400987c1024d023e0da808f04fe088c064408f8ace0054009881b02c6131c0fd813f0d4a1a6425d81d0805b00ac1758015002600b404e808f09d2028c313977f092e09fc133803b028a544c42d9137275a02542b381631035028e04e808f09d25dec04e808f09d2005400980a30c8e0514bb6827e81470014213809d011e13a40168015002600ac00b87f705d6078c2f180150026129c34c819b0d4e12c438480a30ace058c5b6932518c257c2051c015002601cc04a85290abe068204ec659002a117c23a8308811f00ac1758015002600b432c808f000a0c24a5c81e327d21a6425d84c8811f0054009814d005a00ac1758627092e099c01d951310c2456c04783170f6a078c20b85f725c500b601582eb002a004c263809d092e00ec016409d802a004c263802b05d6005c3138031005b052c343886122b6534472e84e88057413c015802d09d2027440c8004813b00540158013002e1b1a016c02d00561a640f180150026129c3dc85e5013a09a413384c7092e230405180b9000a20e488e824a817306d425a83a881470054009814d1266456c27c95df012a0d0c13f84e7009102763dc80150026053438486a7002e5b0c0f286e9244224b413f84e5000200bc01888d32f064ab428a845f08ea47dc1254049a0da0012015c02b2d2a00540248e070bde2f12046c07702e501260168035011a5eb4024408d802a380483687b9100a128c00a802d1c0a001441c893322b60e542f5817b1be101264028005002e00542f5911d0ece1824700402d819a0054009802ba0da526422f80b50009005e00b80b9263a027405c84bd0146005c00a86af04ee535c04d8acd28b215fc9fa9323005602349aa86cf0c56047c3bc8d1b047a2d1c5df402b8172005c8cf82af005a028c015934b00920cc46938d2301f6345a024c0b9097a005ca6b857f04ee5164357809b0146012405d8035031a18ca05dd34b002a37fc70385e3005a10340518e050fd612c400b94d706e202e4357809b005613b46f894df023e37dc210814f165902e60838049002e535c13b81bd036a12d4051934b0b9e4df405d87630f4e186ca6e80b90922202421584db0c560254193941d01d602340a040b9a6fa18142e787b50146005c311869f0496172400282770d5e1a649a582eb020e00ac17a81d10a2a54cc23081e3060a0234b8988cd0dc613a48ad808e8147005c37280a301de0d3a015c01726964c94a6b4017802e00546f98049002e125c25e833f229e2f140778e610bd646bc2fb846f1cb654948088e63102a395a00bc02b02521a6400b80d9000a03cc0878035002a027432c830908be526417584b10ab2041c03984b5093a109c15d837f029a178491496ad03c6066c24a84c70a960a1c37689770886242c13f85b9017213d4b2b4129a80e005a087c0f3002e027415d80d906fe00acae8810f097a5d645e2914f05e20744260822d0b2e164c36d8afb0d260cc419e8d270223107c189410f802e027407995d101b200ac32c8015020e0c24263845f04c6530c175814b0c0e173c13884ef03c6066c57e85e30b3e3112079c493235e005a06cc017260a0272015c0170d5212ec05187ef00565c8c1c6974727c607f4347402b81de028c00b8659002a0f6c1844017802e00ac061808d098d005e06c80f3002a005c00940f3802a036400984bd0c22005406c8e071bfe004c0778e050fd612f42608e010e1a071411c82a3180d036601581c5021e1b94079824b098e4d2c0cd80d9005a08e412c821504f613bc5e140d981e6078c06c810f26960bac372824b0056131c0e2828709de4df434f95330a2a557c17a828f0765043e055802d0056) (q (ReplayFast.packedGroup 6 0x37ba05cc5d90069027e01d803500a213940148015013e37cc0a781371bee028e2c28df0813f00ec04ec14d0069014601d84e50056008400b80151cda37d47388e730d4e12c40288035013a00140a68056813b00840158e6d0ab200546fa80171ce2129c039868108e655f42f088fd11ca5574a7d8e6880af156425886a7094e01cc213803d0d7a593c2468865118e01f4364843c80a3014422f80212aee1a02028c4e50042005c738803b1ce61a9c0158e6d09f6001421380151bea129ca6788cf118e23444a1966710ca025402884ff1c4d014601080171ce21a9c00a8df5094e1a040158e6d0e6609541d586792492113c14a862e8077139401d805101c2001402b94b908be027202bc021002e095402b86ab1ce248fc12c8e5e80af0954010826104ce59b434040518076015c028409d804210240a681450c8e02ac735976d1c4d016626b802b0205015e0158021002e005402b968500b1023e010801700eb02ac738405b87f6048c0cb4059856612ec158928d26a20a4c1bd927b2c86025a02bc02b030500ee272802b0042005c00a801319da33a402b8005007637f423980e109e61404703926d00b2026c30292a722760acc1be403b8076015e00a80211bea005c70180570e2e1c540e68e0680af00ac00a80571bfa005c701801309ca01d402d860f1be648a40c1405b88f2016c26a4075805600546ff80571bfa005c701843300261394700860900b601d46fb85e1197a58542124075802a016470380171c06127c0108df52cb624c4465978b086d016600a80211bea00ac6ff80171c0620dc02c875e80b700ac00a8dff0ab200846fa80171c0617742fb8e0705be37dc02cc015004237d40158dff002e380c009869d2c2a37ca02bc015002e380c24f8013097a00ac6ff8ce919da139461284ff09fa13c47008def01ae49b43048777087a588c6f84001895a1b34000800304a5014e03b855d274e581a024d4071c0100ae00a804900565a546fe402ba0da001400a8049002642146fd802b0972015c029911d0d6a0acc15a927b1c02258404b83a108c2381c0c5805900461ee42f28df3164a490a02cc1bd2c2a0e149a84053802a012400990851bf610a483680050bd600846fa802b1c0a1a9c25680751c0248a4703817b011a37c2024c02b004201cc253804904aa09841d582670d02340406e8e51118248fc73986a700a6389c0a29085075239a40028429095a0c0c04a96951cd6139c2ae81a30d921232029c02b0092098401082671ca20eacb0b81bd0d02063c12a80dd1a02012c18d9503046239bc108923f1ce6230484283a91cd259f40024049a93211e40298005270a0122029c049005600840289085015639bc734860908c2027c09792390c8d014601080ab0d01012605580490056129c0108e6f0d02389c84281450e6639a442f88611196456cacb800508e6530c0708e6b089e0b943bf4049805600840558e6f1ce61a048428e692c3a0122015c021002e39c400a812c8043005c01586ab0042501c757402d88e655da010c01700561aac01096691d41008600b802b0d560084754802d210a3a62016c01700561aac25e833f00423aa40c78d1f1a3a04941a280151c0605342528659005a235442e88c920da0014018834b266a01f4182932f1cbe095430295e71c6900b6015801700423aa435584bd20da00140168eb52b1a014496f402d802e00ac06686aa8043196400b802b0d5612f42d6802d1d6a0aaca79922f012e3a6402884ab0ee200141a5802111aa114431e86fd0fde1062010c0170056005470186ab005a3ad4a798e990ee2001432c834b095610a4917805d004212f415580970ab2129419f80731a3e347446488df266a4cbca6786a51cbe38d427283ff00a500b600b802b005a3a6421484b10ab2005470184a50d5612f4039829f012e05e401c86a511be242c26580c31d6d00e625e92df00460a7c04b809b2dfa582a016c01700564b84355402b805a4b840478039002a00ac6fe80351d3e027474a402b80b2023c02d8eb12d7a00ac0168015011e016c70080591d6217842ac84bd0f12180473f405b8056016401680b90176031c02d8e6104ce182c3c680c31d71016e0638059017202ec047802d097a0cfc155959f04aa028c02d40c780b202e405d802b011e00b425e833f002a38146f982ab0c16567c12a878d1c0e030c01640bb805a12f419f8015025e05346768ce91c0a0aac9178097004200640a78149026e37dc6f796251be102e602c802d097a0a7ca16826b040a348c3a040a3805602d43e0860908be1e34a5c8e9a80570164047802b002a37fc74b8ea71d5602763e0805b8ee2001202cc08f005a00e401580150112128c02c8dff1a26345c74b8ea70f8200149c285d9076e396c1d486b92d95016602c8473229e00b202cc0390112023c0028059016a4fa422f94b91d361f04759405985760dfc00284b10d4e023c01684bd002e00546758ced19ce38046fd805b0c8211842d3961d0de6016412a82950e8237ca047d229007200b4bd68005084e0aec1bf84bd067e00ac00b8015011e33b46ff8e071bfa15643dc85df013a381435384b10fd61c2437a801900c201746fd8479253a5ab407e8a8719c605cc2da87e31be20c646f7409d830200b2047c02d2f5a001422280b4807359a4016c02b05d600e42f084e9013a) (ReplayFast.packedGroup 6 0xc9e74001805600540068dff005e38140108df5002e380c385801f1bfa12f401d8001000a11cc21f92ad0c0a013c6f9825b12d6028a000c015004200346fa80171c0600bc702870b0d4e007c6fe84a3005637fc003803b084e00a4460800108f2030c70387fb0f720c5c3f5890511fa176cb2786cb14b210d45244001800e09cc0de8015001a381400f8dfd004237d400b8e031c0200043048dfb00c20bfc33086f71bde0dc41bd88e31be100a601580151bfe12c40108df5002e380c38585591be600a40e984e700ee37bc6f8815b135d00be00a801f001a37f40108df5005637fc00b8e03000e00ecb0a8df304b600bc002860f006248a4703871712d500c600a80171c0637cc0108df51c0208e421284d8801b001c00f802b0042005c00a800d005a00d2006c14d011e0034028803d000a109c00b8031094e01cc003802b0042005403e885b007e396cb27802d1cc100fe029808f094e005c01e8031001a014403e885f1196218c2ed80050c1e498c3a191590d8200fc1e94053811e129c00b803d00620034028807d10be232c42d8005084e01cc01580211cda3944b278743007e389a028c021101900fe00384bd005600840558e73056649ec081809700460174a1d95ee801b00f4002808f000e007c01d802b004258540de8273006a014401f95b30cc2583caeb82070c0a02540a18427094e01cc0158021001a39b474b8261023900363538427094e01ccb2784b1001a231c046837101560c14227928708be17dc897403f800e5854028801f006a09cc01e8005084e005c018808f094e01cc0158021007e014c2738e271c620984b27945080a700ec015802100ae39b4130870b185d00fe00396150042050a01ec08f000e007c25e803d015600fa028c01f013900fe25380211ce600fc73780511ca202741db40518042037468080a0807f008473986a700764f8423a8e51087e4ab41338605009a02747138053126900f625e8058805f508c15986b5097a11cc07092ad0e02006415b92a0805b585415984bd24f6025c011805d26a20ac41bd8196800f007c25e803b0056008400b8015005e022401e8005007e129401680071d523a040ab93851c6a4a54430847322b605dc956838f24ba013c75b87b5052617dc2c14007805a01cc04486e5007600ac01086a7000e1fd4b108e7d0e1612c4028927f2f06181473c84292f210146016803b013a38a449a86052951001e016808900424e1402880070e16014e384816e800f1efc35384a5261a1b44003892c80a300ac0108e6d1c621c2c84c403f811200ac0108017002a00fa01ec01f005e02240158021002e005401e803f9c0637fc6fa8df70d4e1d7c06f403d803e00bc04486e500e600b401e808f007e0274a89403f893a109c015802110c6216c2ed964f1cda4a7c73e402f8042005c00a802f00ea380a017c01f007600ac00a803f000a5e1401a8eab1d0638142ac8473255a00bcab684f6807f007cbc2849f086600ac0108017002a00d47558e831c0a39cc12f83e30f7e055c0188eb900fa218c2ed92291d62182438a8480805b008400b825d075639c200fc03f003e00b40028021002e00545e285dd0bea0b5c02880531c0637d47028e071bee127c3af870b0fd620ba029c5f50042005c01881430042005c0558e710fea113c35387090e3901460158021002e00546ff8ea91cda39f4755819100621a9c385871c807f5e1400fc5f1003e00b400284bd0076005401f80530b564fc42d287b50fa61f643bb8557290a016c033809f012a0454028409f8042005404f8e7280cf4a341e1935080b7005406b802b0042005c6ff8ea91cda38c47238ead094205141308717022e48841b886a726a23aaa029c02b004200540898163012a04bc0168005003e12f401580510236008400b80151d6a381473986e71c6d01462138017002a01447018def093e2592028c021002e0144353807480a31284258817d084e008498d80ab1c4d00fe00f802d000a109c01d802b0042005c00a8ced1a3e1c146918d171a0233d403984a70d4e1c2c258826127f60a040b18cf8803f00ec00a803f19da33a425e8169003e17c48e3844b16124fc42b187d903862644a4b810b02124a6c02883c30b9500fe2f880530056008401f405382d200ec029967f012a16ac01287d90b4a4fc4099802b004205f40558d01089e52142f18991157a525c085810900b60142029c5f5292901462b1948525364a22024c6552ce62cca01dc0b900a60054033801500a613fc27d800501ae004c01d8e05002e380c02886cd0091014e00a8053000a02e405d93851bdd02ee00a80b9007638142728035002e380c028802b1bfe17840ce8df7002612f46748ced00a600140a4847309e61eac6f9825b0dd2028a003c4a30006001cb2740538076014400a8053013f02ac7024053802e014c00a80b91c05014e219803b006a0144272802b002a1a9c385809f00a60ed406b80bb04c2015c49b92211d4e1ed43dc8ead0bee06e205dc01500a6027c35384e500a200a401d8035093a109c01580131bfe37cc6f784bd0ab2163c6fb948d262e37c448295ff12860a5441e80a392c6381a029c09f0d4e13940288029007600d40158015017237fc6f985590b1e37dc01580151bfe12c424e84270bc2014c05140b98156014204fc09f007600d400a80b90292)))) (q (q (ReplayFast.packedGroup 6 0x5b84212404b800a17dc3f1829f06260db41774045814e355201fc34523061e4c994403d800a12f419f94f30556025caad86530e6e1ac4ac0403b800a17ac0bd403585960012018c545062500be0538f5a8057001402e81850125006e00d8f32803b3cfc02a801c804f029c7a540218f36001200dc01b1e7500767a98f491e7e3ccc7ab85911e0d006e7978f392a663cd200bc005097a0a9c0c48096802b501c002401387ae0dba007c6132d5e4424841400d978a0012005c00505560bba004c0a50009001e146842c800b001400a8c25000a15d4003800d00120924001801300365ecc0f585650f721794206800b0fc6108464285eb06164ef42bc819502fa2e42005d63f000d00260028015003a002c0048017001a001c007963f03da113c38a80050aea0c943f1842105ae323a007c021001e0002010c007008a001424e87b90c121c4c0009165119e23342ed915b09020954043812f0cc5002e0048027000d002600b800d000e4e140108fd106b21c4c015800b0c160022015c0072f665ba4009400b800e4e14bd9801300160714004400b800a001c9c2800d00163f442ba84252c0633545ad82670fc60f646234021800e5ecc009823f000100362fb9789002a00160068003000a001a006c001000e05d4bd98186800f4d2c003400b80563f42003c00b000e000c00980010f8a0032003c01d0042001c005802f0cae0ce4612830b08c24cbc46785db00360b4c304849d0fde1474163402f805e14640188463000100c600d86730fde19dc3dc8031184a0fba018c01b0ce61c4c00d86730f8a493c325848304b65a92017c02f0062117c9db403180361a34273979f052e0d3448088cb0e86493c106402f8002118c9db400d801a02b419d402b8f720d62003c00700431ecc0054007801a001c0e0800b0a26008400080170056004c05687c50d0900aebce80a88043001c0058c250891004615097af250900363b8800b800e002c009801500360de400886948017001c00a80a70041001e003954f0039001e00385f10aea000405384d3002612ec00d800d002219ca003c7cd0016005c00394c7000204142ba800d005608fc009889b28ca00441078855019500ae0068017003a15d472e801103d5001e00b800b00020094003802b184a029c00980ad0cfe1a2c18a85650d664594b1185cc80570004006801d0aea0044007400b8016005c7e8400b8006004c00587cd06ad001e1c4800680530394189402181120de2003c015000e000401081750036004434a80ad0bd245d434594b10ce6226c346810510aa083a010d06d004244740148001015a1592014c5eb09720aec88e81eb003613340698012804317ac00a800700021aec005801300424a742248237160a035414d4021800e002c009802108f20eb2010c0070016004c00a94c3059d007e2ee80d1099900760018012802f05fc0004015800205d400a918d002a461400d800700163f4424e8001006e19cc2738017265e4bbc233801e802f23348ad84e7093a052498b801d0189005600d80070016000400a86732f66003a00ac0070016006c0008015025e005c7e8801d018a15642f093b7081e118c00fc1eb2b161a3200ec00b0036526480c84790d1a07ac02a8396802f001c005801b000204140608e810aea11ccac98017113641b4a5c820f0dfe03140f687e3060217843de8aa30a7a31aa00bc01b0016003a00ac00b003605940af867308a6005427284e72f0e3f4200ac86f26960312007c0ad0d15001e00683790006004c000800f002a005c00383d4802f00741ab801b0506005c0e485d702be18b40aa8217113602c200ec4792b2613949e586270bda085c1ea801b0506128c08280170b3a175c0af85990c59005e06885e5035500561bc826f002a18b40b2815f07aa175c0cc835702ce02c200ac01b050602b41cf97b311360f5410b815525ce0d5a007c00d06f2000c0098015001e000c009800d06f2005c1cf800104de086c00d828329fa085c11c825b2c7e09e41ea81491595003e007862c802b000c009800d06f2007431680152c7e05241ea401d8006004c0068379001f006c141925f230a463410b800f07a9005e00d82832f66226ca31918d07aa085c007862c802b000c0098015230a0f5200ac00d06f2000c009801b0506000400a862d29fa085ca31839f04b648a48c6838306ae1ee42738554802b0de400d8283015a0e7c44d918d042e003e0aa8356801b00040018013001a0f54058954f06ae006c141889b28ca397410b862d0cd209ba006c00300f2004a003d7b3016100168ba80128007029c000c00100421a0400a8130800300ec00a801f000e00346768ce91bfa0004097800f1bde000c00e81371be20deca1d9543093206240c2907900f60ab49c180e68007000c0068015003e37f401d800719da33a4000812f001e37bc0148df3005e001400b8e030c1e00846fa825b005637fc25e89631c0e04dc3dc86c11be224cc1bd80b72876581448495432d561264084847d08324a6c3808e04805f11d402692ac805306f413996170622012c118822901ce03d4a814003802a003400b800f1bde000400f8dfd004200ac00381371be21614001802d1c09003e0008015003e00340a48dfc8007005400b8e03004237d46f9825b005637fc258870b0ab23804151860b03961ca4bc88931001e) (ReplayFast.packedGroup 6 0x6a40094017800a5184002800f002e00842fc4017800a003c25e80170c223d8200bc015000a003c25e80170c223d6a00bc053000a12f400b800f0c223d8a00bc00500021fac386803908b9003e002800b05fa0014007800b00520072007c005004e1ed40058029006a009400b805b097a0cfca1696d1002a540416d802b001e3d746a88f411ea6006c0c781250bd6487a007c00500b600d40058029285a5b4400a84bd2a020b6c01580010046002c0148035285a009c02d80010f72014c007402b8016000479c8f2f1dde3cd47988429095a1712013c005006a005c02d84bd0002009ca1680152a020b6cbd88f331eae064c7a94027800a002c01482fd004d00a600284c30115009e002801d806a005c02d84bd00020054a8097b10039006e21386a700160004b8f84ad1dee01cc0468f4a802f001425e800b0b5a005c030917f07da04040454017800a501c00285ad004e006c02d84bd09a2134c01482a7006a17dc00b80451ebd00a600285ad097a002c898809700ba16c40cb82ef05da09ac8c94027800a12f419f800b055648bc04b805d0bfd006e01a8005100a16b402d84bd0016000401f9501004e00a400d9165102e23343a78efa802700142f484bd0ac203b4a61800b0a6a149c9d192a503fa004c0b687df25be0c3cb3d4013846a004a014cf531eba3d7c77b8f4b0b661a9c258817d09465c5418b40279de23cf47a2817d026e128c35384b1181e23f418b8f46802345fc002400b800a002cbac801080170164005401b8002006c026401788f211cc237845f000217ac2f8803d009a005c00dc01b2f8a008e7a7971f1e79006e01390de802f43ac05a8f4a8017001402d801b0046009425e802b0042005c19f8001001611cc23c800d0bd617c42a28547007a1f8c02680e5005e00a41a2836500c61c4c3848810807f3cd479980511e75009e874881721dd003e0278f3a8017135400280212aee1f8c00d8025097a00ac00b833f004e00bc119800f293614c4005808b009500be19887790ef604446f1400f800a009c0078017097a00ac0178021006a009419f834504661e5401f96930f061da42a892e10a4500fe0138005002e009425e802b04665b82013c005001e005c25e802b0046006c02d9577005e00843f18035004a0cfc000803d009a1094400932307e6009c01f87bb00ae02dcad486310e620d1411392510a76038c0318709221500fe00090d11e4a5f1486d4027800215241cc9383044e05dc15489a50a4200fa007c005002e12f401580230036016cabb802f00421f8c01a8027007a0134007880129361524189403f8f76436a013c005004a12f419f84c5271d003e002801b00b655dc0008027000a005c01084bd00560094011801b00b655dc0178035001e00f419f8065007e001402f86510cea14ec4a5945e80cb0014011801b00b655dc00b84bd005e00843f18035009a00f4400833f00ca511c297808b0caa07ba032c23b06da0d94189404d800243c488697c51ea100fe1cc8226801f1f8c00081770552015c026832300ca003c304803f044d0196598806b152d016ea30800480370014a30801a80a7030c002401b800a4b8402c801a809b2a54035806d1521006e002804d00360d8c00685490a7615142ba80110046008425e8001064a1f8c02b80b700a603a202bc17705522ce40358a9880a3014479740398d4a00e2029c01925bd006e0028053097a0cfc00b800d0aea0044017803d0caa200402680230056008401a80570036019403987b900ce016c000841506ce1f8c555806917f9019e2ba800100ce10541b387e300c61b1438490fb1eba443cb5d90dc80e7000488390fd12e23d7a033c00106261f8ca5780a71949019600280230aea00bc008800d009a014c00b803d100212f419f8655006a0084015805700360d940008bcf00b715d401780170022003401e880100420c4c3f180598b7e001200dc045223e1c4c1b28003003618248b58c891026335a02bc005006a0cc40128425044e5b82029c005009a0cc401284bd0056005c19f84790302012a026c005004a12f40158021002e0cfc1a2877d0e4a1cc43bc80532f5a11e41d7804d0d35014e00285750022008425e802b002e0cfc8dc8025068a1c943ee87790e621df4006802f004600f401a8631007e011438987b90d86336c32e8cd480a3205c79c4045894600040c88559008a5f14027cf472e3e3d92022cf3b21ce03c4881403f800a0004aec8dcd1bb225c46a84011800a00bc01284bd0056008400b833f245217dc0228011007d0116392872f2d3a5ce4600402f800a12f49664023800a030c0029461000a4b840028023097a00ac0108017008a17ac0178181007900be0028035004a12f419f8001005e11e402583310e4a1cc43bc83af0ee60136117863880970d1411981ba808b008c0108001253a00ba011c005008a00840009461001a17c40538f4c8023001425e92df00465c1414f809703164b840108017067e459c04c96690022194c93286ea808b001432c8025097a00ac0108017067e15d414f92df25c2025c011818b2e0a01143829167013200448c186530f2617dc2704045800a0a7c25e92df00460dd4b828097031651840158021002e019400685f7008a000c7b14045800a4b8432c84bd067e1954a308575004a0004022834500960d941b48035223e)) (q (ReplayFast.packedGroup 5 0x4cbc46888590022013c053810502920154013807100160884242934b00220524001849d09ce0414121932f11a2029c013803710b2013c02a8071001605443a982210ab623344398033015e02cc46388d328865314049808f0a2223d44a0863f0c860214612806e80174d2c00f8479249e002a008d3b7000700d4008804b000601ac00b801900da17c48d78059258a5e24009809f001e0584031401980065a5403540118006531c03540038006004480c804a8023000c01d80110052018403b855d0136018c3148089001a170c0484011802e00bc02e80010076234c00b80632a9246bc02c400380da0044001807b0ab200ecb1f80a3277a012c0308077017a0274044862900c50046000800300f6004404f97b7008500460008011000601ec01d88e5019e00240314011800601ec00b817902fa0044015806100324ef4040808300d2057c12a80a10086027c05487bd016e493c01c40b7800601ec18082d5094602f40444043809648a43f78059249e010c031403b802e00ec4b1809e8077026c47e8805016e02241ca8061007601b42ac94d1062e04e4050814900f658fc03440b7808e000c03d409b8002029c004807a81231abc04d4031802e00c4268400581fa0012005c00b012100b6002800b0059026e04d80048087002c02140b583e20012058c00b03ed02ae00583528153002c16b407f801601fa052c00b017d028e08c80048143002c3fa409f8016113a04ed7850009026696d8004812f03e40024095a8d20012049c00b1b6d023e0058db2811b002c78d408b8016408a044c00b2149021e00590be810b002c85e407d801642ca03dc00b1e2101e60058d3880eb002c85c407380163c52037c00b218101b600590a080d7002c84f40698016406a033c00b20410196005902480c7002c85340618016412a02fc00b1dd50176159800480b7002c21040598016428a02bc00b2169014600590aa809f002c856404d80164072025c00b2139012600590ae808b002c77f403f8016419201ec00b201100e60059062805f025c002402b81260012014c18b0009009e0058f168047002c78e402180163b5a00ec00b1e25006e0058f18802f12f4002401380920012007c0050832021404b400b8006001400582fd000a12f4308800500b6005c00784bd067e00046a98f611aaa3d54842906d031e04942f58f431e6e0d1494e805508c600dc7ad954911aa23240098ee32d2a3d3424e8591106210e4785860509ca089c0374013800a00040078f61210a3d0c2f5929d1eb6552446d885920da3cdc01b846300aa12f419f8d531aaa04940c7834500163be4082819900e23d3410892c52aee) (q (ReplayFast.packedGroup 4 0x44e4bc487ef001e2cdc29c85471cea001c9fc4013802a006405380110006007400f800b016200b40094019802e46bc0538023002201cc001849d00f200740058037004a006400d401f800600440538073093a01e400e800b006e009488e801b0f3a008c00cc01f2a921e7c46a80190089002e005801700a6027c01091af00cd008600580a700420134013800900c9009e001971f0e1a502c045917d0079006646480b50c0a20c2009c08d014201cc46388cd11a6456ca6880270bd6004c055805f00ee157431489670045004e2f5800308c601cc2b695070052026420280ab09be143cae580228017002c0098019269601f200cc013000600642318055020a029cb4a8003006e10cc0138e5d010a493c03f807110ae011c4649165010d006600580188027002c009801980220142009c013013e00640058017258a029200fc0030036008cb8f808c8027007c40280190b5a002c00b80a700e6178c2f8800f2f12006c00980410045007e00c800b1cba029c03940198006118c00580190cb216b406080171cba11e49148c25012a027c0078075020a1fac55280970a920434659836706c20dac63e80db18d22f9c8ed8c288033002c0088057020a493c01f8855001201d2008c0172a01002e001800b08c6119c00a804880174d2c00184e7006e) (ReplayFast.packedGroup 1 0x1015a560c001800b000e58fc00880bd001a17dc2f5809f00b61f8c0028030800f0024001c0110016005c0018433003e006400a80130d52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35683 : (runProg 6 (evenMask 217) (s35683,get4 s35683 0) p35683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h68 h80 h85 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3262,Z7177,(R u1 Z3 1)⟩,⟨(R u91 Z970 91),Z4424,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1597 91),Z5409,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),(R Z6727 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3446,Z7553,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1133,(R Z4712 u120 120),Z1133,Z1133⟩,⟨(R u37 Z1876 37),(R Z5734 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2667,(R Z6836 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z557 91),Z3745,Z7767,(R u91 Z557 91)⟩,⟨Z1324,Z5105,Z1324,Z1324⟩,⟨(R u108 Z2157 108),(R Z5984 u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2856 u120 120),Z6948,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z737,Z3890,Z737,Z737⟩,⟨(R u85 Z1487 85),Z5215,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2342,Z6158,Z2342,Z2342⟩,⟨Z3052,Z7056,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3278,Z7234,(R u65 Z25 65)⟩,⟨Z1013,Z4504,Z1013,Z1013⟩,⟨(R Z1656 u80 80),(R Z5460 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2579,(R Z6747 u68 68),Z2579,Z2579⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3568,Z7647,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u85 Z1178 85),Z4951,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1912 37),Z5774,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2698 u120 120),(R Z6871 u68 68),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z656,Z3787,Z656,Z656⟩,⟨Z1358,Z5133,Z1358,Z1358⟩,⟨Z2211,(R Z6022 u68 68),Z2211,Z2211⟩,⟨(R u57 Z2916 57),Z6982,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4144,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1513,Z5296,Z1513,Z1513⟩,⟨Z2374,Z6354,Z2374,Z2374⟩,⟨(R u121 Z3132 121),Z7091,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3309,Z7285,(R u1 Z44 1)⟩,⟨(R u85 Z1069 85),(R Z4576 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1760 u102 102),(R Z5490 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2600,(R Z6769 u68 68),Z2600,Z2600⟩⟩,⟨⟨Z459,Z3616,Z7680,Z459⟩,⟨Z1206,Z5068,Z1206,Z1206⟩,⟨(R u101 Z1996 101),(R Z5843 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2762,Z6889,Z2762,Z2762⟩⟩,⟨⟨Z680,Z3823,Z680,Z680⟩,⟨(R u91 Z1391 91),Z5162,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2264 108),Z6064,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2944 121),Z7005,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4232,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1534,Z5325,Z1534,Z1534⟩,⟨Z2411,Z6494,Z2411,Z2411⟩,⟨Z3180,Z7124,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3376,Z7501,(R u65 Z127 65)⟩,⟨Z1111,Z4644,Z1111,Z1111⟩,⟨Z1821,Z5587,Z1821,Z1821⟩,⟨Z2651,(R Z6804 u68 68),Z2651,Z2651⟩⟩,⟨⟨Z504,Z3663,Z7737,Z504⟩,⟨Z1228,Z5086,Z1228,Z1228⟩,⟨(R u121 Z2109 121),(R Z5870 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2804 u102 102),Z6913,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨(R u91 Z1423 91),Z5182,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),Z6104,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7034,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z925,Z4328,Z925,Z925⟩,⟨Z1552,Z5377,Z1552,Z1552⟩,⟨(R u16 Z2439 16),Z6670,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3207,Z7144,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3266,Z7203,(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4448,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,Z5428,Z1621,Z1621⟩,⟨Z2553,(R Z6731 u68 68),Z2553,Z2553⟩⟩,⟨⟨Z300,Z3491,Z7559,Z300⟩,⟨Z1137,(R Z4720 u120 120),Z1137,Z1137⟩,⟨(R u37 Z1883 37),(R Z5739 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2676,(R Z6842 u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u108 Z595 108),Z3750,Z7837,(R u108 Z595 108)⟩,⟨Z1344,Z5110,Z1344,Z1344⟩,⟨Z2161,(R Z6005 u68 68),Z2161,Z2161⟩,⟨Z2861,Z6955,Z2861,Z2861⟩⟩,⟨⟨Z764,Z4068,Z764,Z764⟩,⟨Z1501,(R Z5231 u120 120),Z1501,Z1501⟩,⟨Z2351,Z6186,Z2351,Z2351⟩,⟨(R Z3076 u44 44),Z7062,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3282,Z7238,(R u65 Z32 65)⟩,⟨Z1019,Z4520,Z1019,Z1019⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5472,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2584,(R Z6753 u68 68),Z2584,Z2584⟩⟩,⟨⟨(R u8 Z365 8),Z3574,Z7651,(R u8 Z365 8)⟩,⟨Z1183,(R Z5043 u120 120),Z1183,Z1183⟩,⟨Z1958,(R Z5779 u120 120),Z1958,Z1958⟩,⟨(R u101 Z2729 101),(R Z6875 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3799,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),Z5137,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),Z6030,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2932 121),Z6988,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4164,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1518,(R Z5303 u120 120),Z1518,Z1518⟩,⟨(R Z2380 u102 102),Z6394,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3142 121),Z7108,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3315 u120 120),Z7332,(R u65 Z68 65)⟩,⟨(R u85 Z1086 85),Z4585,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨Z2626,(R Z6775 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z478,Z3633,Z7684,Z478⟩,⟨Z1210,Z5072,Z1210,Z1210⟩,⟨(R u101 Z2000 101),(R Z5849 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z684 16),Z3830,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1395 27),Z5169,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2268 108),Z6080,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2948 57),Z7022,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z896,Z4256,Z896,Z896⟩,⟨Z1538,Z5346,Z1538,Z1538⟩,⟨Z2416,Z6550,Z2416,Z2416⟩,⟨Z3192,Z7128,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3384,Z7508,(R u8 Z158 8)⟩,⟨Z1115,Z4664,Z1115,Z1115⟩,⟨(R (R Z1844 u40 40) u44 44),Z5616,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2655,(R Z6820 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z509,Z3670,Z7754,Z509⟩,⟨(R Z1249 u120 120),Z5090,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2138 u44 44),(R Z5954 u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2811,Z6918,Z2811,Z2811⟩⟩,⟨⟨Z716,Z3875,Z716,Z716⟩,⟨(R u91 Z1427 91),(R Z5187 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),Z6124,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),Z7039,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z930,Z4360,Z930,Z930⟩,⟨(R u27 Z1564 27),Z5383,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u104 Z2463 104),Z6696,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3211,Z7161,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3270,Z7211,(R u1 Z15 1)⟩,⟨Z989,Z4464,Z989,Z989⟩,⟨Z1634,Z5443,Z1634,Z1634⟩,⟨Z2564,(R Z6737 u68 68),Z2564,Z2564⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3509,Z7637,(R (R Z347 u69 69) u72 72)⟩,⟨Z1141,Z4905,Z1141,Z1141⟩,⟨(R u101 Z1895 101),(R Z5749 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2683,(R Z6846 u68 68),Z2683,Z2683⟩⟩,⟨⟨Z621,Z3756,Z7845,Z621⟩,⟨Z1350,Z5115,Z1350,Z1350⟩,⟨(R Z2193 u44 44),(R Z6009 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2868,Z6972,Z2868,Z2868⟩⟩,⟨⟨Z770,Z4104,Z770,Z770⟩,⟨Z1505,Z5266,Z1505,Z1505⟩,⟨Z2355,Z6212,Z2355,Z2355⟩,⟨(R u108 Z3095 108),Z7066,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3291,Z7252,(R u1 Z36 1)⟩,⟨Z1030,Z4536,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5478,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2588,(R Z6759 u68 68),Z2588,Z2588⟩⟩,⟨⟨(R u1 Z411 1),Z3589,Z7659,(R u1 Z411 1)⟩,⟨(R u85 Z1189 85),(R Z5053 u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1972 37),(R Z5785 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),(R Z6879 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u16 Z672 16),Z3813,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1382 91),Z5151,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2256 108),Z6038,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2936 121),Z6995,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4176 u120 120),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1526,Z5312,Z1526,Z1526⟩,⟨Z2388,Z6458,Z2388,Z2388⟩,⟨(R u121 Z3150 121),Z7114,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7343,Z88⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4604,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1788,(R Z5503 u120 120),Z1788,Z1788⟩,⟨Z2642,(R Z6794 u68 68),Z2642,Z2642⟩⟩,⟨⟨Z484,Z3641,Z7691,Z484⟩,⟨Z1214,Z5077,Z1214,Z1214⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z5854,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨Z2777,Z6899,Z2777,Z2777⟩⟩,⟨⟨Z688,Z3841,Z688,Z688⟩,⟨(R u27 Z1399 27),(R Z5174 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z6088,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2952 57),Z7026,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z908,Z4288,Z908,Z908⟩,⟨Z1542,Z5361,Z1542,Z1542⟩,⟨Z2427,Z6564,Z2427,Z2427⟩,⟨Z3199,Z7134,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z165,Z3415,Z7518,Z165⟩,⟨(R u85 Z1125 85),(R Z4680 u120 120),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 Z1850 104),(R Z5649 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2659,(R Z6826 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u27 Z522 27),Z3715,Z7758,(R u27 Z522 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5095,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2144 108),(R Z5960 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2827,Z6923,Z2827,Z2827⟩⟩,⟨⟨(R Z720 u80 80),Z3880,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u101 Z2322 101),Z6145,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7044,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z934,Z4380,Z934,Z934⟩,⟨(R u91 Z1580 91),Z5400,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z6715 u68 68),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3240,Z7165,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3274,Z7227,(R u65 Z19 65)⟩,⟨Z1005,Z4488,Z1005,Z1005⟩,⟨Z1650,Z5451,Z1650,Z1650⟩,⟨Z2573,(R Z6743 u68 68),Z2573,Z2573⟩⟩,⟨⟨(R Z352 u69 69),Z3539,Z7641,(R Z352 u69 69)⟩,⟨Z1173,Z4919,Z1173,Z1173⟩,⟨(R u101 Z1901 101),Z5759,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,(R Z6853 u68 68),Z2693,Z2693⟩⟩,⟨⟨Z645,Z3776,Z645,Z645⟩,⟨Z1354,Z5127,Z1354,Z1354⟩,⟨(R u108 Z2200 108),(R Z6014 u68 68),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2877,Z6978,Z2877,Z2877⟩⟩,⟨⟨(R Z774 u80 80),Z4120,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1509,Z5292,Z1509,Z1509⟩,⟨Z2361,Z6254,Z2361,Z2361⟩,⟨Z3105,Z7085,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3300,Z7279,(R u1 Z40 1)⟩,⟨(R Z1038 u68 68),Z4552,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1734,Z5485,Z1734,Z1734⟩,⟨Z2592,(R Z6763 u68 68),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z441 65),Z3596,Z7676,(R u65 Z441 65)⟩,⟨Z1199,Z5063,Z1199,Z1199⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5798 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6883 u68 68),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z676,Z3818,Z676,Z676⟩,⟨(R u91 Z1387 91),Z5155,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2260 108),Z6056,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2940 121),Z6999,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z830,Z4204,Z830,Z830⟩,⟨Z1530,Z5321,Z1530,Z1530⟩,⟨Z2403,Z6476,Z2403,Z2403⟩,⟨Z3172,Z7118,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,Z7358,(R u1 Z103 1)⟩,⟨Z1107,Z4617,Z1107,Z1107⟩,⟨Z1813,Z5507,Z1813,Z1813⟩,⟨Z2647,(R Z6800 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z495,Z3649,Z7701,Z495⟩,⟨(R u8 Z1218 8),Z5082,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2093 121),(R Z5863 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2797,Z6906,Z2797,Z2797⟩⟩,⟨⟨Z702,Z3860,Z702,Z702⟩,⟨(R u27 Z1403 27),Z5178,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z6096,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),Z7030,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z918,Z4304,Z918,Z918⟩,⟨Z1546,(R Z5369 u120 120),Z1546,Z1546⟩,⟨Z2432,Z6588,Z2432,Z2432⟩,⟨Z3203,Z7140,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z247,Z3433,Z7527,Z247⟩,⟨(R u85 Z1129 85),(R Z4696 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5699,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2663,(R Z6830 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u91 Z546 91),Z3721,Z7763,(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5099,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2150,(R Z5968 u68 68),Z2150,Z2150⟩,⟨Z2850,Z6929,Z2850,Z2850⟩⟩,⟨⟨Z724,Z3884,Z724,Z724⟩,⟨(R u85 Z1475 85),Z5211,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2332,Z6150,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7050,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4408 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),(R Z5404 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,(R Z6721 u68 68),Z2488,Z2488⟩,⟨Z3251,Z7169,Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z7178,(R u1 Z4 1)⟩,⟨(R u91 Z971 91),Z4428,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1598 91),(R Z5412 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,(R Z6728 u68 68),Z2537,Z2537⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3449,Z7554,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1134,(R Z4713 u120 120),Z1134,Z1134⟩,⟨(R u37 Z1878 37),Z5735,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2670,(R Z6837 u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u91 Z558 91),Z3746,Z7768,(R u91 Z558 91)⟩,⟨Z1329,Z5106,Z1329,Z1329⟩,⟨(R u108 Z2158 108),(R Z5990 u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2857 u120 120),Z6949,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z739,Z3891,Z739,Z739⟩,⟨(R u85 Z1493 85),Z5216,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,⟨(R Z3073 u44 44),Z7057,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3279,Z7235,(R u65 Z26 65)⟩,⟨Z1014,Z4508,Z1014,Z1014⟩,⟨(R Z1657 u80 80),Z5465,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2580,(R Z6748 u68 68),Z2580,Z2580⟩⟩,⟨⟨(R u8 Z359 8),Z3569,Z7648,(R u8 Z359 8)⟩,⟨Z1180,Z4989,Z1180,Z1180⟩,⟨(R u37 Z1913 37),(R Z5775 u120 120),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2699 u120 120),(R Z6872 u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z660,Z3789,Z660,Z660⟩,⟨(R u27 Z1364 27),(R Z5134 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2222,(R Z6024 u68 68),Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6983,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4148,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1514,Z5297,Z1514,Z1514⟩,⟨(R Z2376 u102 102),Z6362,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3136 121),Z7092,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3311 u120 120),Z7286,(R u1 Z45 1)⟩,⟨(R u85 Z1070 85),Z4580,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1761 u102 102),Z5492,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2606,(R Z6770 u68 68),Z2606,Z2606⟩⟩,⟨⟨Z471,Z3619,Z7681,Z471⟩,⟨(R u8 Z1207 8),(R Z5069 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1997 101),Z5846,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨Z681,Z3824,Z681,Z681⟩,⟨(R u91 Z1392 91),Z5163,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2265 108),Z6066,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2945 121),Z7006,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4240 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1535,Z5326,Z1535,Z1535⟩,⟨Z2412,Z6512,Z2412,Z2412⟩,⟨Z3181,Z7125,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3378,Z7502,(R u65 Z129 65)⟩,⟨Z1112,Z4652,Z1112,Z1112⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨Z2652,(R Z6805 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z506,Z3665,Z7738,Z506⟩,⟨Z1229,Z5087,Z1229,Z1229⟩,⟨Z2112,(R Z5871 u120 120),Z2112,Z2112⟩,⟨(R (R Z2805 u102 102) u120 120),Z6914,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z707,Z3868,Z707,Z707⟩,⟨(R u91 Z1424 91),(R Z5183 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),Z6106,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7035,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z926,Z4344,Z926,Z926⟩,⟨Z1553,(R Z5378 u120 120),Z1553,Z1553⟩,⟨(R u16 Z2445 16),Z6672,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3208,Z7158,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3267,Z7205,(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1622 16),Z5429,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2554,(R Z6732 u68 68),Z2554,Z2554⟩⟩,⟨⟨(R u8 Z308 8),Z3495,Z7565,(R u8 Z308 8)⟩,⟨Z1138,Z4724,Z1138,Z1138⟩,⟨(R u37 Z1885 37),Z5741,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2677,(R Z6843 u68 68),Z2677,Z2677⟩⟩,⟨⟨(R u108 Z607 108),Z3752,Z7838,(R u108 Z607 108)⟩,⟨Z1345,Z5112,Z1345,Z1345⟩,⟨Z2162,(R Z6006 u68 68),Z2162,Z2162⟩,⟨Z2863,Z6956,Z2863,Z2863⟩⟩,⟨⟨Z765,Z4080,Z765,Z765⟩,⟨Z1502,Z5233,Z1502,Z1502⟩,⟨Z2352,Z6194,Z2352,Z2352⟩,⟨(R Z3077 u44 44),Z7063,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3283,Z7242,(R u65 Z33 65)⟩,⟨Z1022,Z4524,Z1022,Z1022⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5473,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,(R Z6754 u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3575,Z7654,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1184,Z5045,Z1184,Z1184⟩,⟨(R u37 Z1969 37),Z5780,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2732 101),(R Z6876 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3800,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),(R Z5144 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),Z6032,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2933 121),Z6989,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4168,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨(R Z2381 u102 102),Z6450,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3143 121),Z7109,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3316 u120 120),Z7333,(R u65 Z69 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4588,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1773,(R Z5499 u120 120),Z1773,Z1773⟩,⟨Z2627,(R Z6776 u68 68),Z2627,Z2627⟩⟩,⟨⟨Z480,Z3635,Z7686,Z480⟩,⟨(R u8 Z1211 8),Z5073,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 Z2042 104),Z5850,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2774,Z6896,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z685 16),Z3833,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1396 27),Z5170,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2269 108),Z6082,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2949 57),Z7023,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z898,Z4264,Z898,Z898⟩,⟨Z1539,Z5357,Z1539,Z1539⟩,⟨Z2418,Z6554,Z2418,Z2418⟩,⟨Z3193,Z7131,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3385,Z7509,(R u8 Z159 8)⟩,⟨(R u85 Z1122 85),Z4668,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 Z1845 104),Z5636,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2656,(R Z6823 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z510,Z3708,Z7755,Z510⟩,⟨(R (R Z1250 u72 72) u120 120),Z5091,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2140 u44 44),(R Z5955 u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2813,Z6920,Z2813,Z2813⟩⟩,⟨⟨Z717,Z3876,Z717,Z717⟩,⟨(R u91 Z1428 91),(R Z5188 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),Z6126,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z7041,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z931,Z4364,Z931,Z931⟩,⟨(R u27 Z1565 27),Z5384,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6698,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3219,Z7162,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3271,Z7212,(R u1 Z16 1)⟩,⟨Z1001,Z4468,Z1001,Z1001⟩,⟨Z1641,Z5445,Z1641,Z1641⟩,⟨Z2567,(R Z6738 u68 68),Z2567,Z2567⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3512,Z7638,(R (R Z348 u69 69) u72 72)⟩,⟨Z1147,Z4908,Z1147,Z1147⟩,⟨(R u101 Z1896 101),Z5750,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2687,(R Z6847 u68 68),Z2687,Z2687⟩⟩,⟨⟨Z640,Z3757,Z7849,Z640⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨(R Z2194 u44 44),(R Z6010 u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2870,Z6973,Z2870,Z2870⟩⟩,⟨⟨(R Z771 u80 80),(R Z4108 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1506,Z5267,Z1506,Z1506⟩,⟨Z2356,Z6218,Z2356,Z2356⟩,⟨(R u108 Z3097 108),Z7067,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3293,Z7253,(R u1 Z37 1)⟩,⟨Z1033,(R Z4540 u120 120),Z1033,Z1033⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨Z2589,(R Z6760 u68 68),Z2589,Z2589⟩⟩,⟨⟨(R u1 Z415 1),Z3591,Z7673,(R u1 Z415 1)⟩,⟨(R u85 Z1190 85),Z5057,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1973 37),Z5787,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2740 101),(R Z6880 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u16 Z673 16),Z3814,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1383 91),Z5152,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2257 108),Z6040,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2937 121),Z6996,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4180,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1527,Z5314,Z1527,Z1527⟩,⟨Z2389,Z6473,Z2389,Z2389⟩,⟨Z3155,Z7115,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,Z7347,(R u1 Z89 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4608 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1797,(R Z5504 u120 120),Z1797,Z1797⟩,⟨Z2644,(R Z6795 u68 68),Z2644,Z2644⟩⟩,⟨⟨Z485,Z3642,Z7693,Z485⟩,⟨(R u8 Z1215 8),Z5078,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R Z5857 u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨Z2778,Z6900,Z2778,Z2778⟩⟩,⟨⟨Z689,Z3854,Z689,Z689⟩,⟨(R u27 Z1400 27),Z5175,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z6090,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2953 57),Z7027,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z909,Z4292,Z909,Z909⟩,⟨Z1543,Z5366,Z1543,Z1543⟩,⟨Z2429,Z6566,Z2429,Z2429⟩,⟨Z3200,Z7135,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3417,Z7519,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1126 85),Z4684,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5671,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2660,(R Z6827 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u27 Z531 27),Z3716,Z7759,(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5096,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),(R Z5962 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2829,Z6926,Z2829,Z2829⟩⟩,⟨⟨(R Z721 u80 80),Z3881,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1469 u21 21),Z5192,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,Z6146,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7047,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z935,Z4388,Z935,Z935⟩,⟨(R u91 Z1584 91),Z5401,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),(R Z6717 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3241,Z7166,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3275,Z7228,(R u65 Z21 65)⟩,⟨Z1008,Z4492,Z1008,Z1008⟩,⟨(R Z1653 u80 80),Z5452,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,(R Z6744 u68 68),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z354 8),Z3540,Z7642,(R u8 Z354 8)⟩,⟨(R u85 Z1175 85),Z4931,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5760,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2694 u120 120),(R Z6855 u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z647,Z3782,Z647,Z647⟩,⟨Z1355,Z5128,Z1355,Z1355⟩,⟨(R u108 Z2201 108),(R Z6016 u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2881,Z6979,Z2881,Z2881⟩⟩,⟨⟨(R Z775 u80 80),Z4128,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1510,Z5293,Z1510,Z1510⟩,⟨Z2367,Z6256,Z2367,Z2367⟩,⟨(R u57 Z3106 57),Z7086,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3302,Z7280,(R u1 Z41 1)⟩,⟨(R Z1039 u68 68),Z4556,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1735,Z5486,Z1735,Z1735⟩,⟨Z2593,(R Z6765 u68 68),Z2593,Z2593⟩⟩,⟨⟨(R u65 Z443 65),Z3603,Z7677,(R u65 Z443 65)⟩,⟨Z1201,Z5065,Z1201,Z1201⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5805,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨Z677,Z3820,Z677,Z677⟩,⟨(R u91 Z1388 91),Z5156,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2261 108),Z6058,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2941 121),Z7000,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4212,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,Z5322,Z1531,Z1531⟩,⟨Z2404,Z6478,Z2404,Z2404⟩,⟨Z3173,Z7119,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,Z7383,(R u1 Z104 1)⟩,⟨Z1108,Z4620,Z1108,Z1108⟩,⟨Z1814,Z5508,Z1814,Z1814⟩,⟨Z2648,(R Z6801 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z497,Z3651,Z7719,Z497⟩,⟨Z1219,Z5083,Z1219,Z1219⟩,⟨(R u121 Z2096 121),(R Z5864 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6907,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z703,Z3861,Z703,Z703⟩,⟨(R u27 Z1404 27),(R Z5179 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),Z6098,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2973 121),Z7031,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z920,Z4308,Z920,Z920⟩,⟨Z1548,Z5370,Z1548,Z1548⟩,⟨Z2433,Z6654,Z2433,Z2433⟩,⟨Z3204,Z7141,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3441,Z7528,(R u8 Z261 8)⟩,⟨(R u85 Z1130 85),Z4700,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1873 37),(R Z5702 u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2664,(R Z6833 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u91 Z550 91),Z3722,Z7764,(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5100,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2154 108),(R Z5974 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2853 u120 120),Z6930,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u16 Z726 16),Z3885,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u85 Z1481 85),Z5212,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2335,Z6152,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7051,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4412,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1591 91),Z5405,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R Z6722 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3258,Z7170,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,Z7182,(R u1 Z5 1)⟩,⟨(R u91 Z973 91),Z4440,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1606,(R Z5413 u120 120),Z1606,Z1606⟩,⟨Z2541,(R Z6729 u68 68),Z2541,Z2541⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3488,Z7557,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1135,(R Z4716 u120 120),Z1135,Z1135⟩,⟨(R u37 Z1879 37),Z5736,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2673,(R Z6838 u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z576 16),Z3747,Z7789,(R u16 Z576 16)⟩,⟨Z1330,Z5107,Z1330,Z1330⟩,⟨(R u108 Z2159 108),(R Z5992 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2858,Z6953,Z2858,Z2858⟩⟩,⟨⟨Z761,Z4052,Z761,Z761⟩,⟨Z1496,Z5219,Z1496,Z1496⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨Z3074,Z7058,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3280,Z7236,(R u65 Z27 65)⟩,⟨Z1015,Z4512,Z1015,Z1015⟩,⟨(R Z1658 u80 80),(R Z5469 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2582,(R Z6750 u68 68),Z2582,Z2582⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3570,Z7649,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1181,Z5020,Z1181,Z1181⟩,⟨(R u37 Z1914 37),Z5776,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2700,(R Z6873 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z665 u69 69),Z3793,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1374 27),Z5135,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2250 108),(R Z6026 u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2930 121),Z6986,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4152,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1516,(R Z5299 u120 120),Z1516,Z1516⟩,⟨(R Z2377 u102 102),Z6364,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3137 121),Z7093,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3312 u120 120),Z7289,(R u65 Z66 65)⟩,⟨(R u85 Z1077 85),Z4581,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨Z2616,(R Z6773 u68 68),Z2616,Z2616⟩⟩,⟨⟨Z472,Z3620,Z7682,Z472⟩,⟨Z1208,Z5070,Z1208,Z1208⟩,⟨(R u101 Z1998 101),(R Z5847 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2766,Z6891,Z2766,Z2766⟩⟩,⟨⟨(R u16 Z682 16),Z3828,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1393 91),Z5164,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2266 108),Z6068,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨Z883,Z4244,Z883,Z883⟩,⟨Z1536,Z5329,Z1536,Z1536⟩,⟨Z2414,Z6534,Z2414,Z2414⟩,⟨Z3183,Z7126,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3380,Z7506,(R u65 Z130 65)⟩,⟨Z1113,(R Z4659 u120 120),Z1113,Z1113⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨Z2653,(R Z6818 u68 68),Z2653,Z2653⟩⟩,⟨⟨Z507,Z3666,Z7739,Z507⟩,⟨Z1232,Z5088,Z1232,Z1232⟩,⟨Z2117,Z5872,Z2117,Z2117⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨Z714,Z3873,Z714,Z714⟩,⟨(R u91 Z1425 91),Z5184,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),Z6116,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7036,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z927,Z4348,Z927,Z927⟩,⟨(R u27 Z1554 27),Z5379,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2451 16),Z6674,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3209,Z7159,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3268,Z7206,(R u1 Z12 1)⟩,⟨(R u91 Z982 91),(R Z4456 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1626 16),Z5431,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2557,(R Z6734 u68 68),Z2557,Z2557⟩⟩,⟨⟨Z326,Z3496,Z7633,Z326⟩,⟨Z1139,Z4728,Z1139,Z1139⟩,⟨(R u37 Z1888 37),(R Z5747 u120 120),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2681,(R Z6844 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3754,Z7839,(R (R Z612 u68 68) u80 80)⟩,⟨Z1347,Z5113,Z1347,Z1347⟩,⟨Z2168,(R Z6007 u68 68),Z2168,Z2168⟩,⟨Z2864,Z6958,Z2864,Z2864⟩⟩,⟨⟨Z766,Z4096,Z766,Z766⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨Z2353,Z6196,Z2353,Z2353⟩,⟨(R u108 Z3092 108),Z7064,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3284,Z7248,(R (R u65 Z34 65) u69 69)⟩,⟨Z1026,Z4528,Z1026,Z1026⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5474,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,(R Z6755 u68 68),Z2586,Z2586⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3577,Z7655,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u85 Z1186 85),(R Z5051 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1970 37),Z5782,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2734 101),(R Z6877 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3810,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),Z5147,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2254 108),Z6034,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2934 121),Z6991,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4172,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1520,(R Z5308 u120 120),Z1520,Z1520⟩,⟨Z2382,Z6454,Z2382,Z2382⟩,⟨(R u121 Z3144 121),Z7112,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,Z7339,(R u65 Z70 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4592,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1786,Z5500,Z1786,Z1786⟩,⟨Z2630,(R Z6777 u68 68),Z2630,Z2630⟩⟩,⟨⟨Z481,Z3637,Z7687,Z481⟩,⟨Z1212,Z5074,Z1212,Z1212⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z5851,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2775,Z6897,Z2775,Z2775⟩⟩,⟨⟨(R u16 Z686 16),Z3835,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1397 27),Z5171,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2270 108),Z6084,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2950 57),Z7024,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z901,Z4272,Z901,Z901⟩,⟨Z1540,Z5358,Z1540,Z1540⟩,⟨Z2421,Z6556,Z2421,Z2421⟩,⟨Z3194,Z7132,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3390,Z7511,(R u8 Z160 8)⟩,⟨(R u85 Z1123 85),Z4672,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u108 Z1846 108),(R Z5639 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2657,(R Z6824 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z511,Z3710,Z7756,Z511⟩,⟨(R (R Z1251 u72 72) u120 120),Z5092,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2141 u44 44),(R Z5956 u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2815,Z6921,Z2815,Z2815⟩⟩,⟨⟨(R Z718 u80 80),Z3877,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1429 91),(R Z5189 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z6128,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z7042,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z932,Z4368,Z932,Z932⟩,⟨(R u27 Z1566 27),Z5388,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2467 108),(R Z6713 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3233,Z7163,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3272,Z7213,(R u1 Z17 1)⟩,⟨Z1002,Z4472,Z1002,Z1002⟩,⟨Z1643,Z5446,Z1643,Z1643⟩,⟨Z2568,(R Z6739 u68 68),Z2568,Z2568⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3515,Z7639,(R (R Z349 u69 69) u72 72)⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R Z6850 u68 68),Z2688,Z2688⟩⟩,⟨⟨Z642,Z3763,Z642,Z642⟩,⟨Z1352,Z5117,Z1352,Z1352⟩,⟨(R u108 Z2197 108),(R Z6011 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2872,Z6976,Z2872,Z2872⟩⟩,⟨⟨(R Z772 u80 80),Z4112,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1507,Z5271,Z1507,Z1507⟩,⟨Z2358,Z6226,Z2358,Z2358⟩,⟨(R u108 Z3098 108),Z7083,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3294,Z7254,(R u1 Z38 1)⟩,⟨(R Z1036 u68 68),Z4544,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1726,Z5480,Z1726,Z1726⟩,⟨Z2590,(R Z6761 u68 68),Z2590,Z2590⟩⟩,⟨⟨(R u65 Z434 65),Z3593,Z7674,(R u65 Z434 65)⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨(R u37 Z1974 37),Z5788,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6881 u68 68),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u16 Z674 16),Z3816,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1384 91),(R Z5153 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2258 108),Z6048,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2938 121),Z6997,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4184,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1528,Z5315,Z1528,Z1528⟩,⟨Z2392,Z6474,Z2392,Z2392⟩,⟨Z3158,Z7116,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z7349,(R u1 Z92 1)⟩,⟨Z1095,Z4612,Z1095,Z1095⟩,⟨Z1801,(R Z5505 u120 120),Z1801,Z1801⟩,⟨Z2645,(R Z6796 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z488,Z3644,Z7695,Z488⟩,⟨Z1216,Z5079,Z1216,Z1216⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R Z5858 u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨Z2779,Z6901,Z2779,Z2779⟩⟩,⟨⟨Z690,Z3858,Z690,Z690⟩,⟨(R u27 Z1401 27),Z5176,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6092,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2954 57),Z7028,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z911,Z4296,Z911,Z911⟩,⟨Z1544,Z5367,Z1544,Z1544⟩,⟨Z2430,Z6568,Z2430,Z2430⟩,⟨Z3201,Z7136,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3420,Z7525,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1127 85),Z4688,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 Z1856 104),Z5696,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2661,(R Z6828 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u91 Z541 91),Z3718,Z7761,(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5097,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),(R Z5964 u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2830,Z6927,Z2830,Z2830⟩⟩,⟨⟨Z722,Z3882,Z722,Z722⟩,⟨Z1470,Z5193,Z1470,Z1470⟩,⟨Z2329,Z6147,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7048,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z936,Z4392,Z936,Z936⟩,⟨(R u91 Z1585 91),Z5402,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2475 104),(R Z6719 u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3245,Z7167,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3276,Z7229,(R u65 Z22 65)⟩,⟨Z1011,Z4496,Z1011,Z1011⟩,⟨Z1654,Z5453,Z1654,Z1654⟩,⟨Z2577,(R Z6745 u68 68),Z2577,Z2577⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3563,Z7643,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u85 Z1176 85),Z4945,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1910 37),Z5772,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2695 u120 120),(R Z6869 u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z648,Z3783,Z648,Z648⟩,⟨Z1356,Z5129,Z1356,Z1356⟩,⟨(R u108 Z2203 108),(R Z6018 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z2884 u40 40),Z6980,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u16 Z778 16),Z4136,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1511,(R Z5294 u120 120),Z1511,Z1511⟩,⟨Z2368,Z6274,Z2368,Z2368⟩,⟨(R u57 Z3112 57),Z7089,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3303,Z7282,(R u1 Z42 1)⟩,⟨(R Z1040 u68 68),Z4561,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1737,Z5487,Z1737,Z1737⟩,⟨Z2594,(R Z6767 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3604,Z7678,(R u65 Z450 65)⟩,⟨Z1202,Z5066,Z1202,Z1202⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5839 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨Z678,Z3821,Z678,Z678⟩,⟨(R u91 Z1389 91),Z5159,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),Z6060,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2942 121),Z7003,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4220,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1532,(R Z5323 u120 120),Z1532,Z1532⟩,⟨Z2406,Z6482,Z2406,Z2406⟩,⟨Z3174,Z7122,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,Z7384,(R u65 Z125 65)⟩,⟨Z1109,Z4628,Z1109,Z1109⟩,⟨Z1817,Z5550,Z1817,Z1817⟩,⟨Z2649,(R Z6802 u68 68),Z2649,Z2649⟩⟩,⟨⟨Z499,Z3658,Z7728,Z499⟩,⟨(R u8 Z1220 8),(R Z5084 u120 120),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2102 121),(R Z5865 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6908,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z704,Z3862,Z704,Z704⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),Z6100,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),Z7032,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z922,Z4312,Z922,Z922⟩,⟨Z1549,Z5372,Z1549,Z1549⟩,⟨Z2435,Z6658,Z2435,Z2435⟩,⟨Z3205,Z7142,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z272,Z3443,Z7529,Z272⟩,⟨(R u85 Z1131 85),Z4704,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1874 37),Z5716,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2665,(R Z6834 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z554 91),Z3742,Z7765,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5101,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2155 108),(R Z5976 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2854 u120 120),Z6931,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u16 Z728 16),Z3887,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u85 Z1482 85),Z5213,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2339,Z6154,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7052,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4416,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1592 91),Z5406,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R Z6725 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,Z7171,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3265,Z7187,(R u1 Z7 1)⟩,⟨(R u91 Z977 91),Z4444,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u16 Z1620 16),(R Z5414 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2544,(R Z6730 u68 68),Z2544,Z2544⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3489,Z7558,(R (R Z298 u69 69) u102 102)⟩,⟨Z1136,(R Z4717 u120 120),Z1136,Z1136⟩,⟨(R u37 Z1882 37),Z5737,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2675,(R Z6839 u68 68),Z2675,Z2675⟩⟩,⟨⟨(R Z589 u44 44),Z3749,Z7793,(R Z589 u44 44)⟩,⟨Z1331,Z5109,Z1331,Z1331⟩,⟨Z2160,(R Z5994 u68 68),Z2160,Z2160⟩,⟨Z2860,Z6954,Z2860,Z2860⟩⟩,⟨⟨Z763,Z4060,Z763,Z763⟩,⟨Z1500,Z5221,Z1500,Z1500⟩,⟨Z2350,Z6166,Z2350,Z2350⟩,⟨(R Z3075 u44 44),Z7059,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3281,Z7237,(R u65 Z31 65)⟩,⟨Z1016,Z4516,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5471,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2583,(R Z6752 u68 68),Z2583,Z2583⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3572,Z7650,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨(R u37 Z1915 37),Z5778,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u37 Z2703 37),(R Z6874 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z666 u69 69),Z3794,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),Z5136,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2251 108),(R Z6028 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2931 121),Z6987,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4156,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1517,Z5301,Z1517,Z1517⟩,⟨(R Z2379 u102 102),Z6366,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3138 121),Z7107,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3314 u120 120),Z7316,(R u65 Z67 65)⟩,⟨(R u85 Z1083 85),Z4584,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1763 u102 102),(R Z5495 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2619,(R Z6774 u68 68),Z2619,Z2619⟩⟩,⟨⟨Z475,Z3632,Z7683,Z475⟩,⟨(R u8 Z1209 8),Z5071,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1999 101),(R Z5848 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2768,Z6892,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z683 16),Z3829,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1394,Z5165,Z1394,Z1394⟩,⟨(R u108 Z2267 108),Z6078,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2947 57),Z7008,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z894,Z4248,Z894,Z894⟩,⟨Z1537,(R Z5336 u120 120),Z1537,Z1537⟩,⟨Z2415,Z6536,Z2415,Z2415⟩,⟨Z3186,Z7127,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3382,Z7507,(R Z139 u68 68)⟩,⟨Z1114,(R Z4660 u120 120),Z1114,Z1114⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨Z2654,(R Z6819 u68 68),Z2654,Z2654⟩⟩,⟨⟨Z508,Z3668,Z7740,Z508⟩,⟨Z1238,Z5089,Z1238,Z1238⟩,⟨Z2135,(R Z5953 u68 68),Z2135,Z2135⟩,⟨Z2807,Z6916,Z2807,Z2807⟩⟩,⟨⟨Z715,Z3874,Z715,Z715⟩,⟨(R u91 Z1426 91),Z5185,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z6122,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7037,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z929,(R Z4356 u120 120),Z929,Z929⟩,⟨(R u27 Z1558 27),Z5381,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),Z6694,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3210,Z7160,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3269,Z7210,(R u1 Z13 1)⟩,⟨Z985,Z4460,Z985,Z985⟩,⟨Z1628,Z5432,Z1628,Z1628⟩,⟨Z2560,(R Z6736 u68 68),Z2560,Z2560⟩⟩,⟨⟨Z343,Z3508,Z7634,Z343⟩,⟨Z1140,Z4732,Z1140,Z1140⟩,⟨(R u101 Z1894 101),(R Z5748 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2682,(R Z6845 u68 68),Z2682,Z2682⟩⟩,⟨⟨Z618,Z3755,Z7844,Z618⟩,⟨Z1349,Z5114,Z1349,Z1349⟩,⟨Z2170,(R Z6008 u68 68),Z2170,Z2170⟩,⟨Z2866,Z6971,Z2866,Z2866⟩⟩,⟨⟨Z768,Z4100,Z768,Z768⟩,⟨Z1504,Z5262,Z1504,Z1504⟩,⟨Z2354,Z6210,Z2354,Z2354⟩,⟨(R u108 Z3094 108),Z7065,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z35,Z3288,Z7251,Z35⟩,⟨Z1028,Z4532,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5477 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,(R Z6758 u68 68),Z2587,Z2587⟩⟩,⟨⟨(R u1 Z408 1),Z3578,Z7656,(R u1 Z408 1)⟩,⟨(R u85 Z1188 85),(R Z5052 u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1971 37),(R Z5783 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6878 u68 68),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z671,Z3811,Z671,Z671⟩,⟨(R u91 Z1381 91),Z5149,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),Z6036,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2935 121),Z6992,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4173 u120 120),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1524,(R Z5309 u120 120),Z1524,Z1524⟩,⟨Z2383,Z6456,Z2383,Z2383⟩,⟨(R u121 Z3149 121),Z7113,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,Z7342,(R u65 Z71 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4596,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨Z2641,(R Z6778 u68 68),Z2641,Z2641⟩⟩,⟨⟨Z482,Z3639,Z7688,Z482⟩,⟨(R u8 Z1213 8),Z5076,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),(R Z5853 u120 120),(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨Z2776,Z6898,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z687 16),Z3837,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1398 27),Z5172,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z6086,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z906,Z4280,Z906,Z906⟩,⟨Z1541,(R Z5359 u120 120),Z1541,Z1541⟩,⟨Z2424,Z6562,Z2424,Z2424⟩,⟨Z3198,Z7133,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z161,Z3412,Z7512,Z161⟩,⟨(R u85 Z1124 85),Z4676,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5641,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2658,(R Z6825 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z512,Z3713,Z7757,Z512⟩,⟨(R (R Z1252 u72 72) u120 120),Z5093,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2142,(R Z5958 u68 68),Z2142,Z2142⟩,⟨Z2824,Z6922,Z2824,Z2824⟩⟩,⟨⟨(R Z719 u80 80),Z3879,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1446,Z5190,Z1446,Z1446⟩,⟨(R u101 Z2320 101),Z6130,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,Z7043,Z2998,Z2998⟩⟩,⟨⟨Z933,Z4372,Z933,Z933⟩,⟨(R u27 Z1571 27),(R Z5399 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u104 Z2469 104),(R Z6714 u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3234,Z7164,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3273,Z7214,(R u1 Z18 1)⟩,⟨Z1004,Z4480,Z1004,Z1004⟩,⟨Z1647,(R Z5450 u120 120),Z1647,Z1647⟩,⟨Z2571,(R Z6742 u68 68),Z2571,Z2571⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3536,Z7640,(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1169 u21 21),Z4915,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2689,(R Z6851 u68 68),Z2689,Z2689⟩⟩,⟨⟨Z643,Z3775,Z643,Z643⟩,⟨Z1353,Z5120,Z1353,Z1353⟩,⟨(R u108 Z2198 108),(R Z6012 u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2874,Z6977,Z2874,Z2874⟩⟩,⟨⟨(R Z773 u80 80),Z4116,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1508,Z5276,Z1508,Z1508⟩,⟨Z2359,Z6230,Z2359,Z2359⟩,⟨Z3100,Z7084,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3297,Z7255,(R u1 Z39 1)⟩,⟨Z1037,Z4548,Z1037,Z1037⟩,⟨Z1733,Z5481,Z1733,Z1733⟩,⟨Z2591,(R Z6762 u68 68),Z2591,Z2591⟩⟩,⟨⟨(R u65 Z437 65),Z3594,Z7675,(R u65 Z437 65)⟩,⟨Z1194,Z5060,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5796,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6882 u68 68),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u16 Z675 16),Z3817,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1385 91),Z5154,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),Z6054,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2939 121),Z6998,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4188,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1529,Z5318,Z1529,Z1529⟩,⟨Z2401,Z6475,Z2401,Z2401⟩,⟨Z3161,Z7117,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z7357,(R u1 Z101 1)⟩,⟨Z1106,Z4616,Z1106,Z1106⟩,⟨Z1812,Z5506,Z1812,Z1812⟩,⟨Z2646,(R Z6797 u68 68),Z2646,Z2646⟩⟩,⟨⟨Z491,Z3645,Z7696,Z491⟩,⟨(R u8 Z1217 8),Z5081,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u57 Z2067 57),(R Z5859 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2784,Z6905,Z2784,Z2784⟩⟩,⟨⟨Z691,Z3859,Z691,Z691⟩,⟨(R u27 Z1402 27),Z5177,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6094,Z2276,Z2276⟩,⟨(R u57 Z2955 57),Z7029,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z914,(R Z4300 u120 120),Z914,Z914⟩,⟨Z1545,Z5368,Z1545,Z1545⟩,⟨Z2431,Z6586,Z2431,Z2431⟩,⟨Z3202,Z7139,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3432,Z7526,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1128 85),Z4692,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z1858 108),(R Z5698 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2662,(R Z6829 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z544 91),Z3719,Z7762,(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5098 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2148,(R Z5966 u68 68),Z2148,Z2148⟩,⟨Z2845,Z6928,Z2845,Z2845⟩⟩,⟨⟨(R Z723 u80 80),Z3883,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1473 u21 21),Z5202,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2330,Z6148,Z2330,Z2330⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7049,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4400,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),Z5403,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z6720 u68 68),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3246,Z7168,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3277,Z7232,(R u65 Z23 65)⟩,⟨Z1012,(R Z4500 u120 120),Z1012,Z1012⟩,⟨(R Z1655 u80 80),Z5457,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2578,(R Z6746 u68 68),Z2578,Z2578⟩⟩,⟨⟨(R u8 Z356 8),Z3564,Z7646,(R u8 Z356 8)⟩,⟨(R u85 Z1177 85),Z4946,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1911 37),Z5773,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2696 u120 120),(R Z6870 u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z654,Z3784,Z654,Z654⟩,⟨Z1357,Z5132,Z1357,Z1357⟩,⟨(R u108 Z2205 108),(R Z6020 u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z2885 u40 40),Z6981,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4140,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1512,Z5295,Z1512,Z1512⟩,⟨Z2371,Z6278,Z2371,Z2371⟩,⟨(R u57 Z3118 57),Z7090,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3306,Z7283,(R u1 Z43 1)⟩,⟨(R Z1041 u68 68),Z4569,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1759 u102 102),Z5488,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2597,(R Z6768 u68 68),Z2597,Z2597⟩⟩,⟨⟨Z455,Z3613,Z7679,Z455⟩,⟨(R u8 Z1204 8),Z5067,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1995 101),Z5841,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2760,Z6887,Z2760,Z2760⟩⟩,⟨⟨Z679,Z3822,Z679,Z679⟩,⟨(R u91 Z1390 91),(R Z5161 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2263 108),Z6062,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2943 121),Z7004,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4227,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5324,Z1533,Z1533⟩,⟨Z2409,Z6486,Z2409,Z2409⟩,⟨Z3178,Z7123,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7391,(R u65 Z126 65)⟩,⟨Z1110,(R Z4636 u120 120),Z1110,Z1110⟩,⟨Z1818,(R Z5568 u120 120),Z1818,Z1818⟩,⟨Z2650,(R Z6803 u68 68),Z2650,Z2650⟩⟩,⟨⟨Z501,Z3661,Z7735,Z501⟩,⟨(R u8 Z1221 8),Z5085,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2106 121),(R Z5869 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6911,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z705,Z3864,Z705,Z705⟩,⟨(R u91 Z1422 91),Z5181,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z6102,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),Z7033,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z924,Z4320,Z924,Z924⟩,⟨Z1551,Z5376,Z1551,Z1551⟩,⟨Z2438,Z6666,Z2438,Z2438⟩,⟨Z3206,Z7143,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3445,Z7530,(R (R Z294 u69 69) u72 72)⟩,⟨Z1132,Z4708,Z1132,Z1132⟩,⟨(R u37 Z1875 37),Z5732,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2666,(R Z6835 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u91 Z555 91),Z3743,Z7766,(R u91 Z555 91)⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨(R u108 Z2156 108),(R Z5982 u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2855 u120 120),Z6947,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u16 Z733 16),Z3888,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1483,Z5214,Z1483,Z1483⟩,⟨Z2341,Z6156,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7054,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z967 91),Z4420,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),(R Z5408 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),(R Z6726 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,Z7172,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35683 ok35683)
