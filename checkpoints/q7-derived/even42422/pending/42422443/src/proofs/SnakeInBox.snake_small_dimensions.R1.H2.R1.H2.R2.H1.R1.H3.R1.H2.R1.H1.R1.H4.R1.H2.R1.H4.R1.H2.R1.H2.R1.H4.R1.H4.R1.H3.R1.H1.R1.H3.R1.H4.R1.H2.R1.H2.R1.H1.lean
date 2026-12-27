import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s31684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 1144050653250650179) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401697964) (lf 9371954890327439704108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526599) (lf 6936642381429482881036) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7379454317793297612932) (lf 3162439) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068316686594672459788) (lf 756690506821730332) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8486430125394151096454) (lf 1026926275673751616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630988) (lf 130851414065166) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 1026906484464451612) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 1144037459111051360) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781650074967428808752) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 1026927929101942830) (lf 12819095707) (lf 12819095707)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 12839492371139302883356) (lf 1112519962461585468) (lf 12839492371139302883356) (lf 12839492371139302883356)) (lf 8389566573))) (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 8264916047727113371672) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575599) (lf 8265096203806836424750) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 6936768482219049484300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154370575) (lf 3178845) (lf 3154370575) (lf 3154370575)) (node (lf 130304812916909) (lf 7822203199355556839452) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 963880278936961096) (lf 745551) (lf 745551)) (node (lf 1135037413527748780) (lf 9932832788) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10330573028832560988168) (lf 878294296514854936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1482805) (lf 7379472335485979164702) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 9372081032898448162936) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 130855172161606) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100797081) (lf 1008913531800387648) (lf 15100797081) (lf 15100797081)) (node (lf 16845873339) (lf 1026913081534218280) (lf 16845873339) (lf 16845873339)) (node (lf 122610245099679) (lf 135804584968280) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711704186634747966))) (node (node (node (lf 11074117765) (lf 3391773) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 900803495874592792) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806492703664571351088) (lf 8412724202890844700724) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 128108608659657) (lf 129751768203276) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221927) (lf 9297996768450533867548) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 9372081006510169096264) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983758) (lf 127553684439066) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 837756402579759250) (lf 954870333855924252) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516153) (lf 9371909846634584522782) (lf 516153) (lf 516153)) (node (lf 53332287332425) (lf 135799081992204) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023639) (lf 140753461313646) (lf 2023639) (lf 2023639))) (node (node (lf 1859747) (lf 116561319690324) (lf 1859747) (lf 1859747)) (node (lf 35738221977645) (lf 9371756731943835041836) (lf 35738221977645) (lf 35738221977645)) (node (lf 2105569) (lf 6936669400828223897608) (lf 2105569) (lf 2105569)) (lf 70927023841345))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 102266259734690) (lf 7822131141761518780444) (lf 102266259734690) (lf 102266259734690)) (node (lf 680003) (lf 900825486107148352) (lf 680003) (lf 680003)) (node (lf 7315742819) (lf 6493992582353198022670) (lf 7315742819) (lf 7315742819))) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622121) (lf 7896161312436369653788) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695887) (lf 8486511197877514797142) (lf 1695887) (lf 1695887)) (node (lf 13577380161132188991536) (lf 129753378816036) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10478020865789331144716) (lf 1008913530189774888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564823) (lf 9297942731852075089960) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 12013748250) (lf 6376087579) (lf 6376087579)) (lf 8389615675)) (node (node (lf 99517413531813) (lf 1035953271707844708) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 9371846803936382615596) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307766132901) (lf 127552476479496) (lf 130307766132901) (lf 130307766132901)) (lf 70926084087873)))) (node (node (node (node (lf 548869) (lf 3178761) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 6346382606463792283672) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808193998979228) (lf 9371972904725949218860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076843046387410583718) (lf 9445399575458545303564) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 122891) (lf 3293511) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 6862963500321660567580) (lf 11879686285) (lf 11879686285)) (node (lf 57730333745223) (lf 1135012667536048192) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824868412175078228012) (lf 6493947549655459119124) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 1035913683719208988) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 1035953266137808996) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 122058407919676) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 878307492533633076) (lf 12819095695) (lf 12819095695)) (node (lf 12953526425) (lf 954855487496159272) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 2023512) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221))) (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826474012186542088) (lf 9371720692151699734552) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819325087) (lf 8265105211006091182126) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227497) (lf 8191147079233580695564) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113260302033030) (lf 3293533) (lf 113260302033030) (lf 113260302033030)) (node (lf 130303739076749) (lf 9150368772665060474908) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385855844362) (lf 8486529204579442917448) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 62129856897071) (lf 130851816718356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893321) (lf 954870333587488792) (lf 10268893321) (lf 10268893321)) (node (lf 93091568007182266614972436) (lf 8412490003615593103390) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 16577003528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 15838576728) (lf 16980549845) (lf 16980549845))) (node (node (lf 15101075613) (lf 1116999922857476160) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150620029082) (lf 1116985074618597416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194654) (lf 5460866824533992112136) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358756543))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 8412670144302153367576) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197744817) (lf 9150485882748046737466) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608430249) (lf 8560181039900245147660) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745419407) (lf 7896071240443822080028) (lf 11745419407) (lf 11745419407)) (node (lf 1941709) (lf 1008922872280514644) (lf 1941709) (lf 1941709)) (node (lf 1144045712428351662) (lf 999883785980543002) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983952621714) (lf 1035935127148740636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516119) (lf 1134993975838375966) (lf 516119) (lf 516119)) (node (lf 48933972287513) (lf 1153057303689166860) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445950943288) (lf 1153051255569743960) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 55528894308389) (lf 1008923970718318603) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311917) (lf 7822284272944942678060) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789603) (lf 9445426594857286320136) (lf 15369789603) (lf 15369789603)) (lf 70927023743073))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 128655344124066) (lf 711654510547943452) (lf 128655344124066) (lf 128655344124066)) (node (lf 1859779) (lf 8412670166292385923136) (lf 1859779) (lf 1859779)) (node (lf 16846266603) (lf 96766553096206) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 9150539909450900865052) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 9371954913417183887446) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 9445795905419894161444) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186389) (lf 1116999921246863400) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023575) (lf 837761897184313384) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 12013830180) (lf 14698569883) (lf 14698569883)) (lf 16980599003)) (node (node (lf 125906229469349) (lf 1135032463510175844) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021021) (lf 954857686519414828) (lf 139100906021021) (lf 139100906021021)) (node (lf 9003074085041039229092) (lf 999873890375893000) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002337)))) (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 6346436649659320827928) (lf 15503515811) (lf 15503515811)) (node (lf 4362592287) (lf 1135001672419770412) (lf 4362592287) (lf 4362592287)) (node (lf 62129454243941) (lf 8559982881516640485388) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5167620109) (lf 3195211) (lf 5167620109) (lf 5167620109)) (node (lf 15906218149) (lf 8264916049926136627228) (lf 15906218149) (lf 15906218149)) (node (lf 12101532535098123534344) (lf 9372081002112122585152) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 139104127590605) (lf 90169885884436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 105564995961000) (lf 1116978477548830748) (lf 105564995961000) (lf 105564995961000)) (node (lf 7852466261) (lf 1144039658134306916) (lf 7852466261) (lf 7852466261)) (node (lf 8121131061) (lf 140750105870396) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 1116999922052169780) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622809) (lf 963862686750916648) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 16577790056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153060609606975724))) (node (node (node (lf 2483101701) (lf 3326229) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 9297996766251510611992) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114325151) (lf 7084387492795500675124) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642313) (lf 103363488743436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739465) (lf 3244383) (lf 1006739465) (lf 1006739465)) (node (lf 61026184060943) (lf 7084360458003596869660) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925325) (lf 1035937872975020104) (lf 1925325) (lf 1925325)) (node (lf 110621361578709332567834702) (lf 6493992588950267789338) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 12416393353) (lf 12416393353)) (node (lf 134702591025317) (lf 9371720695450234617886) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 1112473779751305228) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443416757) (lf 129757271130206) (lf 16443416757) (lf 16443416757))) (node (node (lf 123158188507292) (lf 109964249923656) (lf 123158188507292) (lf 123158188507292)) (node (lf 35738222026781) (lf 9372080988917983051816) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338137) (lf 7305541231908302716936) (lf 6510338137) (lf 6510338137)) (lf 9445881521099734106302))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 963853890657894424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197728433) (lf 9298113878533520130106) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835670185) (lf 1152998479011446796) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452239) (lf 9298023790048298139676) (lf 16040452239) (lf 16040452239)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202601) (lf 96768029491236) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1946378261) (lf 1144021518205829148) (lf 1946378261) (lf 1946378261)) (node (lf 1564857) (lf 8486276985408123666472) (lf 1564857) (lf 1564857)) (node (lf 66526426767385) (lf 12013649934) (lf 66526426767385) (lf 66526426767385)) (lf 136905641238713)) (node (node (lf 88255274378863047984037892) (lf 117660831318102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 9298023798844391161900) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930430971941) (lf 8191147077034557440008) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590881))) (node (node (node (lf 110512261111943) (lf 3277117) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416805) (lf 6346436651858344083484) (lf 59926672416805) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 9371900858127027437632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925347) (lf 9445525677347623534606) (lf 1925347) (lf 1925347))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477613) (lf 9150548916650155622428) (lf 4362477613) (lf 4362477613)) (node (lf 15101173961) (lf 8486529217773582450784) (lf 15101173961) (lf 15101173961)) (node (lf 2007219) (lf 11811881008) (lf 2007219) (lf 2007219))) (node (node (lf 12684861581) (lf 1008913530458210348) (lf 12684861581) (lf 12684861581)) (node (lf 3825639449) (lf 8265006128515753967656) (lf 3825639449) (lf 3825639449)) (node (lf 6510256157) (lf 135801497911344) (lf 6510256157) (lf 6510256157)) (lf 17114816699)) (node (node (lf 125906229436549) (lf 1135033563021803622) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557073053) (lf 8265105209906579554348) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008067021611172) (lf 9445732839631948070920) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224751809)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 8264898033328603856920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642343) (lf 90169349013516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112161729912964) (lf 3342667) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915728511141) (lf 9297933718055750565916) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012041) (lf 9150539933640156676168) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598572) (lf 103364025614356) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1253401) (lf 3211649) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 9372062967922403770396) (lf 1482931) (lf 1482931)) (node (lf 134154714497172) (lf 1144040757645934694) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564565) (lf 13288276038) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671595673) (lf 1135014320964337722) (lf 10671595673) (lf 10671595673)) (node (lf 94905178124558541550665754) (lf 9150593959243499175976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 16577839214) (lf 140202833862871) (lf 140202833862871)) (lf 1139548161054703804))) (node (node (node (lf 9463472261) (lf 3162395) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 9150449835259330035736) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288241712) (lf 8265096207105371308084) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751488355205487820872) (lf 108861046964236) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 149536802701320) (lf 3342687) (lf 149536802701320) (lf 149536802701320)) (node (lf 12819243183) (lf 8412553052910864777244) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 1135017065582559304) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 103364428267546) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590831888008332066826) (lf 878304192388087836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 12013633548) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 130857453863016) (lf 974935) (lf 974935))) (node (node (lf 11208532131) (lf 1008922871206674499) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 6862999537914772619308) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088922200) (lf 9445363544462503018504) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 2105473))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 12550791341) (lf 9150611964845915668504) (lf 12550791341) (lf 12550791341)) (node (lf 17248559289) (lf 9150620990736868098106) (lf 17248559289) (lf 17248559289)) (node (lf 1117020816129196200) (lf 9445777877827245113356) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83418980840614172431630340) (lf 3342701) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 8486403079600620503068) (lf 1450033) (lf 1450033)) (node (lf 7449731087) (lf 1144030862041284692) (lf 7449731087) (lf 7449731087)) (node (lf 62129722695729) (lf 108862657576996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537050976269) (lf 878304193193394216) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564851) (lf 9371720700947792756776) (lf 1564851) (lf 1564851)) (node (lf 103972048137830297449857048) (lf 12013699092) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1153058410315284664)) (node (node (lf 99517145063587) (lf 123152819290179) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187757) (lf 8412616112101741101100) (lf 106115557187757) (lf 106115557187757)) (node (lf 13134604257418583777316) (lf 846751502642413576) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 70926889394241))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538124849165) (lf 7822176177757792567324) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007083520135) (lf 1008911877164236864) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930661) (lf 9530179598) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446953) (lf 9150593952646429409308) (lf 62126769446953) (lf 62126769446953)) (node (lf 15034073292) (lf 1035951067114553440) (lf 15034073292) (lf 15034073292)) (node (lf 2023603) (lf 130853695766576) (lf 2023603) (lf 2023603))) (node (node (lf 52228882915343) (lf 1144021519279570988) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 8412616109902717845544) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438240485452) (lf 16577429564) (lf 12839492374438240485452) (lf 12839492374438240485452)) (lf 8389615725)) (node (node (lf 8412526037914533249156) (lf 139646433361987) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 9371909854331165917228) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214755541699262988326) (lf 78074720927756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1157564759124213952))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401697948) (lf 8486529189186280128556) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143297191) (lf 81373255860236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900812294652502150) (lf 3211591) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11068532865974057410572) (lf 9150341751067296202780) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8486466154191170060422) (lf 9150611986836148224064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630630956) (lf 140747018862606) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 9150611967044938924060) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9298276029010826690656) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 9445732861622180626480) (lf 1859763) (lf 1859763))) (node (node (lf 14966579355) (lf 107214061568046) (lf 14966579355) (lf 14966579355)) (node (lf 12416622745) (lf 7896161319033439420456) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374437837766684) (lf 13289021510) (lf 12839492374437837766684) (lf 12839492374437837766684)) (lf 8389500989))) (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 774702706307989528) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575583) (lf 8412670156396781273134) (lf 12953575583) (lf 12953575583)) (node (lf 57731273269289) (lf 96766418878476) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81605370723245044522893318) (lf 3195229) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 8264925057125391384604) (lf 130304007577741) (lf 130304007577741)) (node (lf 745539) (lf 9150548940839411433544) (lf 745539) (lf 745539)) (node (lf 1957999) (lf 122055723565076) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560971784) (lf 878297595049787416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33538661720085) (lf 7822194193255813709854) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1112466082901360648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 140750776959046) (lf 16712114389) (lf 16712114389))) (node (node (lf 15101075615) (lf 1026927930309902400) (lf 15101075615) (lf 15101075615)) (node (lf 12819325083) (lf 9150611973642008690728) (lf 12819325083) (lf 12819325083)) (node (lf 140202699579551) (lf 135805256138840) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634616894))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222793) (lf 9371846792941266337816) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691421873) (lf 7379562422871689527354) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608659625) (lf 130851279847436) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 9371783744745506291740) (lf 105015240155279) (lf 105015240155279)) (node (lf 893005) (lf 8265105231896812109908) (lf 893005) (lf 893005)) (node (lf 1144045712696983726) (lf 129752707727386) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981871590655615122) (lf 963877533110681628) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 466983) (lf 8412724190796216795166) (lf 466983) (lf 466983)) (node (lf 66526963769429) (lf 1112511163147206668) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 1153043558988234840) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1117009268907638868) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 7084387488397454164012) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 84671522357256) (lf 6913040483) (lf 6913040483)) (lf 70927023808625))) (node (node (node (lf 2751668233) (lf 3522869) (lf 2751668233) (lf 2751668233)) (node (lf 128654538801314) (lf 7895918118056491204636) (lf 128654538801314) (lf 128654538801314)) (node (lf 811075) (lf 9150485886046581620800) (lf 811075) (lf 811075)) (node (lf 8255283307) (lf 6936714440123032567822) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516339626131) (lf 3309935) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719401) (lf 8265096193911231774748) (lf 3288719401) (lf 3288719401)) (node (lf 14966972615) (lf 1008923971792142422) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 130852890460196) (lf 1007733) (lf 1007733))) (node (node (lf 10537361557) (lf 1026927928699289640) (lf 10537361557) (lf 10537361557)) (node (lf 2023615) (lf 810740299420041256) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 16577151002) (lf 14967070931) (lf 14967070931)) (lf 8523833403)) (node (node (lf 95119098552453) (lf 125351842578499) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021045) (lf 7896161321232462676012) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 129751499767816) (lf 134705812644005) (lf 134705812644005)) (lf 116061638510497148659695712)))) (node (node (node (node (lf 155655) (lf 3211529) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 7084252369413516525592) (lf 11342766215) (lf 11342766215)) (node (lf 1564735) (lf 1035922479812231212) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 6493947545257412608012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 15906250925) (lf 7084324429206577840156) (lf 15906250925) (lf 15906250925)) (node (lf 48933166964745) (lf 1144019866925006912) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623227781164) (lf 6936669407425293664276) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 9150620974244193681436) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8043744303020015894674) (lf 9150621013826612281444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 127555966140476) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966579343) (lf 954870335466537012) (lf 14966579343) (lf 14966579343)) (node (lf 16711688377) (lf 9150539916047970631720) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 14899634270) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719037))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 9150395792063801491480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325179) (lf 1008901981559586862) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738633) (lf 8560081960708442816524) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113261375774854) (lf 3342685) (lf 113261375774854) (lf 113261375774854)) (node (lf 130304812884109) (lf 9297942725255005323292) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695949) (lf 1026930673720262728) (lf 1695949) (lf 1695949)) (node (lf 69826572574767) (lf 140747421515796) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876937) (lf 963877532842246168) (lf 10268876937) (lf 10268876937)) (node (lf 103916265447589) (lf 8486276979910565527582) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 1112511162878771208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 15972810840) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075609) (lf 1135014321366990912) (lf 15101075609) (lf 15101075609)) (node (lf 1548349) (lf 1134999473396514856) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161129118) (lf 5682227753418909384712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824415))) (node (node (node (lf 4764852231) (lf 3326245) (lf 4764852231) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 954846691403137048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 17248559295) (lf 9371846811632964010042) (lf 17248559295) (lf 17248559295)) (node (lf 136904835899593) (lf 9445624755439914237964) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 1679501) (lf 9150593983432754987092) (lf 1679501) (lf 1679501)) (node (lf 62129856946281) (lf 1044919782925336602) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 107212853608476) (lf 1286173) (lf 1286173)) (node (lf 319511) (lf 7084324435803647606824) (lf 319511) (lf 319511)) (node (lf 66526426865689) (lf 1112485874513608718) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950812216) (lf 9445777922907221852254) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 55528894341157) (lf 1008923977362178134) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311901) (lf 8265006130714777223212) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 90169080578056) (lf 15504007331) (lf 15504007331)) (lf 70927023743041))) (node (node (node (lf 79791760605869319544422404) (lf 3440955) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 9150296715071022415900) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 954868681635692608) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 792711605648752654) (lf 1941739) (lf 1941739))) (node (node (lf 99516071190661) (lf 3539313) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703087) (lf 9298113862040845713436) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 1026938370301657174) (lf 14966972559) (lf 14966972559)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 103914386186381) (lf 1135014319756378152) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361316282518) (lf 9150422822457658785832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 16577232932) (lf 16846119067) (lf 16846119067)) (lf 16980598971)) (node (node (lf 125905424130181) (lf 1144039662764933220) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557138605) (lf 9150539918246993887276) (lf 106115557138605) (lf 106115557138605)) (node (lf 1062977070778040484) (lf 1152996279988191240) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304359002305)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 7084306412609045069848) (lf 11745419399) (lf 11745419399)) (node (lf 8523358271) (lf 1144008871808729132) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 9445426597056309575692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017453136196747268) (lf 3244363) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12684992653) (lf 8412490002516081475612) (lf 12684992653) (lf 12684992653)) (node (lf 15638012103) (lf 8265096218100487585864) (lf 15638012103) (lf 15638012103)) (node (lf 139104127590573) (lf 96766955749396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3473791) (lf 10671546503) (lf 10671546503)) (node (lf 105564995944616) (lf 1134992876326748188) (lf 105564995944616) (lf 105564995944616)) (node (lf 5973385237) (lf 9298276031209849946212) (lf 5973385237) (lf 5973385237)) (node (lf 8389566565) (lf 891816086218522684) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 1135014320561684532) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150449853405299277976) (lf 9150548923247225389096) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 15839158380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131196))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289447) (lf 9371783742546483036184) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581121) (lf 8412553066105004310580) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 7305757406889440149516) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288457229) (lf 3277151) (lf 3288457229) (lf 3288457229)) (node (lf 11142328850567662002190) (lf 7084387479601361141788) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1695939) (lf 9150620998433449492552) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 90170288537626) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828746454143238280) (lf 878294296783290396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996881045) (lf 9371783745845017919518) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 1112485874379390988) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 130856782774366) (lf 991351) (lf 991351))) (node (node (lf 123158188507288) (lf 1135017070347386952) (lf 123158188507288) (lf 123158188507288)) (node (lf 68723839311931) (lf 7084333445201925619756) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 630578720528236552) (lf 8657838175) (lf 8657838175)) (lf 9445881521099733975230))) (node (node (node (lf 13355786375) (lf 3457325) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 9150548914451132366872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17248559293) (lf 9298167921729048674362) (lf 17248559293) (lf 17248559293)) (node (lf 1117020816129425608) (lf 8560289126291302236172) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 83417800140907063963435012) (lf 3195245) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 9371810766343270563868) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 9298185950421209350228) (lf 5302181903) (lf 5302181903)) (node (lf 62129856913457) (lf 8707655926492527198244) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537051025421) (lf 878307491057238046) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515687) (lf 774711502401011752) (lf 1515687) (lf 1515687)) (node (lf 103972048137830297584173128) (lf 9530433550) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 141303956185273)) (node (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95507501207548606221221916) (lf 9371810775139363586092) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604257418583777378) (lf 8781442887394336833544) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926889590849))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 6420223628153316507676) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 8265105220901695832128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056427) (lf 103363622961166) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283269) (lf 3375481) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446957) (lf 9371909845535072895004) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159128408264) (lf 1026943867859796064) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056439) (lf 122057602613296) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 107213927350316) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120639541) (lf 864783494948585512) (lf 8120639541) (lf 8120639541)) (node (lf 8389402653) (lf 999897535378866224) (lf 8389402653) (lf 8389402653)) (lf 16846119099)) (node (node (lf 6641602578041397330052) (lf 136352529055856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 963864885774172204) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 9445795890026731372552) (lf 1892455) (lf 1892455)) (lf 141303956119745)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 7379472332187444281368) (lf 1384489) (lf 1384489)) (node (lf 8523341871) (lf 864786793483468846) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243913) (lf 738667310608580620) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112161730035853) (lf 3359063) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318390243469) (lf 9371720694350722990108) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839325832) (lf 9371900862525073948744) (lf 127556839325832) (lf 127556839325832)) (node (lf 1067481769849749676) (lf 8560136008302017871892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48929945329673) (lf 3277185) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532083) (lf 9372080982320913285148) (lf 1532083) (lf 1532083)) (node (lf 134154714497172) (lf 1135043453861691504) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564533) (lf 122059079008326) (lf 7852564533) (lf 7852564533))) (node (node (lf 12953313437) (lf 900827140743299136) (lf 12953313437) (lf 12953313437)) (node (lf 12819341499) (lf 9298167911833444024360) (lf 12819341499) (lf 12819341499)) (node (lf 123710025162911) (lf 17181335680) (lf 123710025162911) (lf 123710025162911)) (lf 1153060609204256956))) (node (node (node (lf 10000343173) (lf 3195163) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 9298023787849274884120) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806492703664705601592) (lf 8412670159695316156468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807751488355205487591464) (lf 9395961868) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 11879702671) (lf 8486340029205837201436) (lf 11879702671) (lf 11879702671)) (node (lf 1925315) (lf 1144024264971518024) (lf 1925315) (lf 1925315)) (node (lf 140203773485231) (lf 108861986488346) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85232590957988797898440714) (lf 878307490923020316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857885867424759956) (lf 8265096195010743402526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 9396215820) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040055) (lf 140753058660456) (lf 2040055) (lf 2040055))) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 33539064438813) (lf 7084360466799689891884) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821471) (lf 6936615357632695353352) (lf 17248821471) (lf 17248821471)) (lf 70927023841401))) (node (node (node (lf 13355901063) (lf 3309873) (lf 13355901063) (lf 13355901063)) (node (lf 15772016813) (lf 9298185917435860516888) (lf 15772016813) (lf 15772016813)) (node (lf 17248559281) (lf 1116994970223247418) (lf 17248559281) (lf 17248559281)) (node (lf 1117020815994978472) (lf 81373390077966) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 83418980840616371454885892) (lf 3162479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189365801) (lf 900805694897848348) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695943) (lf 9298276022413756923988) (lf 1695943) (lf 1695943)) (node (lf 70926084186161) (lf 11006574628) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946329101) (lf 878307491728326696) (lf 1946329101) (lf 1946329101)) (node (lf 1466535) (lf 7084333443002902364200) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 16577101844) (lf 1794139) (lf 1794139)) (lf 1121531563521933496)) (node (node (lf 125905424130211) (lf 123158389456992) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187741) (lf 900814490990870572) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307766132963) (lf 108860778528776) (lf 130307766132963) (lf 130307766132963)) (lf 70926621089889))) (node (node (node (lf 756688309476966532) (lf 3473729) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723173) (lf 8264898035527627112476) (lf 59927477723173) (lf 59927477723173)) (node (lf 127008023044231) (lf 9150593972437638709312) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722662957) (lf 122055320911886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703081) (lf 9298167905236374257692) (lf 7583703081) (lf 7583703081)) (node (lf 15034073288) (lf 9298194964217533874272) (lf 15034073288) (lf 15034073288)) (node (lf 2056419) (lf 140749300564016) (lf 2056419) (lf 2056419))) (node (node (lf 10551960982613777399822) (lf 878300895061114926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8120639529) (lf 8486403086197690269736) (lf 8120639529) (lf 8120639529)) (node (lf 12839366270349736509468) (lf 1112497972228702268) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 8658067565)) (node (node (lf 8412526040113556504708) (lf 139651063988336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971869) (lf 1008900882047959084) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777123) (lf 8190993956846249820172) (lf 131407277777123) (lf 131407277777123)) (lf 1157564758855778496))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808194401632412) (lf 1026915280557473836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266394310) (lf 7305577262904345001996) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 900812294652502148) (lf 3227975) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686309) (lf 9297915703657241051164) (lf 11879686309) (lf 11879686309)) (node (lf 8486466157489704943750) (lf 9371972915721065496640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016382146554406048989228) (lf 1152999578523074574) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838725143) (lf 3375485) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 9298185919634883772444) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 9372063005305799114848) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 108864268189756) (lf 1728691) (lf 1728691))) (node (node (lf 10671546511) (lf 1116999921649516590) (lf 10671546511) (lf 10671546511)) (node (lf 16711622837) (lf 8265096200508301541416) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 16577511494) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419772))) (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 9150359763266782461976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114341567) (lf 954858786031042606) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642341) (lf 7305703363693911605260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911367) (lf 3244381) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915460010125) (lf 8412499009715336232988) (lf 103915460010125) (lf 103915460010125)) (node (lf 876611) (lf 9371909869724328706120) (lf 876611) (lf 876611)) (node (lf 69826572574827) (lf 127553281785876) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268893333) (lf 878307490654584856) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 7895981169550786134046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 1112492471180820488) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114357) (lf 14898937944) (lf 16712114357) (lf 16712114357))) (node (node (lf 12953297049) (lf 1035935129564659776) (lf 12953297049) (lf 12953297049)) (node (lf 16845889723) (lf 1035920280788975656) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161194702) (lf 129754385449048) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887647))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 128105521225897) (lf 7896161310237346398232) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953575613) (lf 864793390553235514) (lf 12953575613) (lf 12953575613)) (node (lf 136904835915977) (lf 140746884644876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 7379562406379015110684) (lf 131404458762415) (lf 131404458762415)) (node (lf 630797) (lf 9150548947436481200212) (lf 630797) (lf 630797)) (node (lf 1076488969238724782) (lf 130852219371546) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983952629915) (lf 1008913529384468508) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466967) (lf 9298167906335885885470) (lf 466967) (lf 466967)) (node (lf 53332287332377) (lf 1112516660705427468) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621024345) (lf 1153049056546455640) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 29140078370853) (lf 1135023667417153620) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 9297996777246626889772) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 693629115311538184) (lf 15504023779) (lf 15504023779)) (lf 70927023808609))) (node (node (node (lf 4899151881) (lf 3359031) (lf 4899151881) (lf 4899151881)) (node (lf 128655344124076) (lf 8264852999531353325596) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 8412670146501176623132) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 140748495257636) (lf 958563) (lf 958563))) (node (node (lf 10537361549) (lf 1035935127954047016) (lf 10537361549) (lf 10537361549)) (node (lf 1368215) (lf 9297969753449839362088) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 98416626171930) (lf 16846151899) (lf 16846151899)) (lf 17114833147)) (node (node (lf 125905692598437) (lf 125357412712548) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399599773) (lf 8265096202707324796972) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 130851011411976) (lf 134706081079461) (lf 134706081079461)) (lf 116061638510497148122693696)))) (node (node (node (node (lf 286739) (lf 3260681) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 7379400274593406222360) (lf 15503532199) (lf 15503532199)) (node (lf 4362592315) (lf 9150620983040286703660) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 6936669403027247153164) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3490121) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 7379472334386467536924) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 9298276011418640646208) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639781) (lf 84672327663636) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 97318457409704) (lf 9298194926834138529820) (lf 97318457409704) (lf 97318457409704)) (node (lf 1744981) (lf 1117018059967430756) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 129754989428796) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966841503) (lf 963877534721294388) (lf 14966841503) (lf 14966841503)) (node (lf 12416524441) (lf 9298113868637915480104) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 16577708126) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653501))) (node (node (node (lf 872488965) (lf 3227925) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 9297969744653746339864) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819226783) (lf 1116988373153480750) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 8707655913298387664908) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113261375897743) (lf 3162463) (lf 113261375897743) (lf 113261375897743)) (node (lf 8707709976289488437388) (lf 9371729701549977747484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679555) (lf 9150611991234194735176) (lf 1679555) (lf 1679555)) (node (lf 69826438324327) (lf 1153002877057957908) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416393365) (lf 107212585173016) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 774706004842872862) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1112467182681440268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 17180917848) (lf 16443547861) (lf 16443547861))) (node (node (lf 105563720745112) (lf 1144021520621748288) (lf 105563720745112) (lf 105563720745112)) (node (lf 35738222026805) (lf 1144006672785473576) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918370892693662) (lf 6936606350433440595976) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140203773386943))) (node (node (node (lf 9597689991) (lf 3375401) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 9150539907251877609496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12953559225) (lf 8265096210403906191418) (lf 12953559225) (lf 12953559225)) (node (lf 136904835899561) (lf 999876089399148556) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226767) (lf 864776897878818844) (lf 12819226767) (lf 12819226767)) (node (lf 15906480269) (lf 9298167936022699835476) (lf 15906480269) (lf 15906480269)) (node (lf 70926084202605) (lf 1153006175592841242) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 15944730714125) (lf 15944730714125)) (node (lf 93696104730989123072213014) (lf 7379472340983537303592) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526963769417) (lf 1112492471583473678) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643491687329514818043960) (lf 9445795942803289505896) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88253503491431971867082756) (lf 1035945575126450262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33538661785629) (lf 864785693971841068) (lf 33538661785629) (lf 33538661785629)) (node (lf 8634112179769926238370) (lf 9445471630853560107016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969))) (node (node (node (lf 92919001325703) (lf 3522875) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350181) (lf 9297870667660967264284) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 9150539929242110165056) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943843) (lf 8191147080333092323342) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108257235077) (lf 3424627) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288703017) (lf 9371900838335818137628) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 1117010363386036310) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 8707709976285125509168) (lf 2007267) (lf 2007267))) (node (node (lf 10537312397) (lf 1144021519011135528) (lf 10537312397) (lf 10537312397)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 12013928496) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17114816747)) (node (node (lf 99517413499013) (lf 126456924340326) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138589) (lf 9298113870836938735660) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099005867797004452) (lf 8560289124092278980616) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358969537)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 7822176175558769311768) (lf 15503581351) (lf 15503581351)) (node (lf 4228341807) (lf 9298276000423524368428) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498697) (lf 6493992581253686394892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 94568470126724) (lf 3260747) (lf 94568470126724) (lf 94568470126724)) (node (lf 15906349229) (lf 774704905331245084) (lf 15906349229) (lf 15906349229)) (node (lf 13490512009) (lf 8412670170690432434248) (lf 13490512009) (lf 13490512009)) (node (lf 139104127393965) (lf 8560081965106489327636) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429708439) (lf 3506559) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 1144000075715706908) (lf 434227) (lf 434227)) (node (lf 16376307922) (lf 9372063007504822370404) (lf 16376307922) (lf 16376307922)) (node (lf 8389566549) (lf 1044938474623008828) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 1144021519816441908) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 8412724196293774934056) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 16577822828) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609606975676))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7379562404179991855128) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862567473) (lf 7379562419573154644020) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129453998121) (lf 846753701665669132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288457225) (lf 3293535) (lf 3288457225) (lf 3288457225)) (node (lf 91277957943850287122137102) (lf 7822257242551085383708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794255) (lf 9371981927318366765128) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 96767358402586) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 878297595318222876) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 1112492471449255948) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040503) (lf 140752387571806) (lf 1040503) (lf 1040503))) (node (node (lf 123158188490904) (lf 1144024269602144328) (lf 123158188490904) (lf 123158188490904)) (node (lf 33539064504365) (lf 8264925065921484406828) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329689) (lf 8190984947447971807240) (lf 70925010329689) (lf 70925010329689)) (lf 9445881518900173848766))) (node (node (node (lf 10134610055) (lf 3440943) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 9150593950447406153752) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953526449) (lf 9150611983537613340730) (lf 12953526449) (lf 12953526449)) (node (lf 1117020816129425576) (lf 8707863078881247084556) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980732527781374738436) (lf 3260781) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 7896107269240841109532) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449862223) (lf 1117009263874408532) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202545) (lf 103365099356196) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1946378253) (lf 107212987826206) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 9150359772062875484200) (lf 1515671) (lf 1515671)) (node (lf 103971162662587912732344344) (lf 16577052686) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153058410315284712)) (node (node (lf 88255274414894044227608580) (lf 1135024766928781398) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 95509714830349899516968988) (lf 7822320301741961707564) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 107598678076773038304280612) (lf 103363220307976) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926889525345))) (node (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477755949) (lf 7084306414808068325404) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821735768159698950) (lf 963875880890449984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 846754801177296910) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703085) (lf 8412724189696705167388) (lf 7583703085) (lf 7583703085)) (node (lf 123159128408264) (lf 9150612004428334268512) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023651) (lf 127555160834096) (lf 2023651) (lf 2023651))) (node (node (lf 846763051944411276) (lf 1116999921515298860) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543145) (lf 9298023796645367906344) (lf 4362543145) (lf 4362543145)) (node (lf 5704884253) (lf 1112511165563125808) (lf 5704884253) (lf 5704884253)) (lf 9372081034554964132026)) (node (node (lf 8412526040113757855906) (lf 138546787516483) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472861) (lf 9150548925446248644652) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029942616135) (lf 5682236762817187397644) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124410560)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 7822194189957278826520) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341855) (lf 7822320302841473335342) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243881) (lf 8191093036038052151308) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918828892453707908) (lf 3227993) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 6862972507520915324956) (lf 130304007577765) (lf 130304007577765)) (node (lf 745549) (lf 8265105225299742343240) (lf 745549) (lf 745549)) (node (lf 1135037413930401964) (lf 8707709960891962720276) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330573011789929414664) (lf 3309953) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466531) (lf 756691606333358110) (lf 1466531) (lf 1466531)) (node (lf 16376307860) (lf 1144050653250650224) (lf 16376307860) (lf 16376307860)) (node (lf 7852433461) (lf 127556637229126) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100797085) (lf 954870336271843392) (lf 15100797085) (lf 15100797085)) (node (lf 105016045559963) (lf 9371954888128416448552) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 17181892736) (lf 140202833862815) (lf 140202833862815)) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3244315) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 9371810764144247308312) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806492703664705601584) (lf 9298113875234985246772) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 108807751488355205353373736) (lf 122055186694156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 837755300114546716) (lf 16040468655) (lf 16040468655)) (node (lf 1925339) (lf 9298276015816687157320) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 10335485978) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008792731) (lf 900827138327379996) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 9298113863140357341214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 16577036300) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089207) (lf 130857722298476) (lf 2089207) (lf 2089207))) (node (node (lf 15235063971) (lf 1035944475614822484) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860077) (lf 7822230229749414133804) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (lf 70927023841393))) (node (node (node (lf 13356032135) (lf 3375413) (lf 13356032135) (lf 13356032135)) (node (lf 15772115117) (lf 1116976278525575192) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933595545776) (lf 1135009369001164858) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 6936669404126758780942) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 3211631) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416622125) (lf 9150485866255372320796) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827023) (lf 9372062998708729348180) (lf 1827023) (lf 1827023)) (node (lf 70926084153393) (lf 122056797306916) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 4093878293) (lf 954870334661230632) (lf 4093878293) (lf 4093878293)) (node (lf 1466519) (lf 8264925063722461151272) (lf 1466519) (lf 1466519)) (node (lf 778331) (lf 98416223518740) (lf 778331) (lf 778331)) (lf 1153058410315186360)) (node (node (lf 99517413499043) (lf 1117015865977405536) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472891) (lf 9150485875051465343020) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 9127526408) (lf 130307497681061) (lf 130307497681061)) (lf 70926621089857))) (node (node (node (lf 900803497552822404) (lf 3522881) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 8412471988117571960860) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466157489772093634) (lf 9298167925027583557696) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583834161) (lf 9371954881531346681884) (lf 7583834161) (lf 7583834161)) (node (lf 15034056904) (lf 1117015860944175200) (lf 15034056904) (lf 15034056904)) (node (lf 2056403) (lf 1044931877553242160) (lf 2056403) (lf 2056403))) (node (node (lf 10671579287) (lf 878307492130979886) (lf 10671579287) (lf 10671579287)) (node (lf 8120639513) (lf 900812291967615016) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438240485404) (lf 135802303217724) (lf 12839492374438240485404) (lf 12839492374438240485404)) (lf 70926889492541)) (node (node (lf 8412526040113757855876) (lf 1135043453861691459) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905906333) (lf 9150593961442522431532) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095)) (lf 1157563659344150720))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 6198808653873847435288) (lf 11342766243) (lf 11342766243)) (node (lf 9298010295745849426076) (lf 9150611975841031946284) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394278) (lf 8191020978444014092300) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 3260743) (lf 106507) (lf 106507)) (node (lf 12685025453) (lf 6641602571436743295004) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 1116998268758130752) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630434348) (lf 8560289127390813863950) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 9371972895929856196636) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 12617187388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966579351) (lf 1144021519413788718) (lf 14966579351) (lf 14966579351)) (node (lf 12953526441) (lf 8412670153098246389800) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 1466456) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768237))) (node (node (node (lf 1597603) (lf 3522833) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 9297933715856727310360) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819325103) (lf 9150539919346505515054) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227529) (lf 792710506137124876) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95668115988614) (lf 3277149) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304812884133) (lf 783712104586002460) (lf 130304812884133) (lf 130304812884133)) (node (lf 876635) (lf 9371954905720602493000) (lf 876635) (lf 876635)) (node (lf 69826572574823) (lf 129752305074196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84122774184073) (lf 954846689523949592) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 12013600776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 15570108504) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100780697) (lf 107215269527616) (lf 15100780697) (lf 15100780697)) (node (lf 16845856923) (lf 9150620980841263448104) (lf 16845856923) (lf 16845856923)) (node (lf 8265145767599913156766) (lf 135805524607064) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358887615))) (node (node (node (lf 1006706695) (lf 3227941) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 8265096191712208519192) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953575601) (lf 9150449853951027707962) (lf 12953575601) (lf 12953575601)) (node (lf 136904835915945) (lf 8191246158425383026700) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 7822284264148849655836) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315496973) (lf 8412724220483030745172) (lf 7315496973) (lf 7315496973)) (node (lf 1144045712696787118) (lf 140747824168986) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981886983818403986) (lf 1026927927893983260) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516135) (lf 1026907583976079390) (lf 516135) (lf 516135)) (node (lf 66526426865737) (lf 1112519959240359948) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943320) (lf 1071986461069115480) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 55528357437477) (lf 1144030866671910996) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221912093) (lf 7379562415175108132908) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772459235) (lf 8707556831907562078216) (lf 15772459235) (lf 15772459235)) (lf 70927023808577))) (node (node (node (lf 4899282953) (lf 3359035) (lf 4899282953) (lf 4899282953)) (node (lf 128655344107682) (lf 8412426952121298173980) (lf 128655344107682) (lf 128655344107682)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 15906726115) (lf 738668410120208398) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477615) (lf 954848890426392604) (lf 4362477615) (lf 4362477615)) (node (lf 13893165199) (lf 9298167937122211463254) (lf 13893165199) (lf 13893165199)) (node (lf 111830139851395718072385586) (lf 1062939679261392932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684861595) (lf 107213658914856) (lf 12684861595) (lf 12684861595)) (node (lf 2023591) (lf 8486340035802906968104) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 1112516661644951578) (lf 14967070875) (lf 14967070875)) (lf 16980599019)) (node (node (lf 99517145063557) (lf 1117018065000661092) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100906021037) (lf 8412670155297269645356) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008067021611234) (lf 140746616209416) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002361)))) (node (node (node (node (lf 548883) (lf 3326217) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 8412417942723020161048) (lf 11745419427) (lf 11745419427)) (node (lf 4362592303) (lf 1116987273641852972) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 84671790792716) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 3162443) (lf 3020136461) (lf 3020136461)) (node (lf 11611185293) (lf 7822194192156302082076) (lf 11611185293) (lf 11611185293)) (node (lf 57730333745161) (lf 9372062987713613070400) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639725) (lf 9445426601454356086804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 105564995961004) (lf 9371981903129110954012) (lf 105564995961004) (lf 105564995961004)) (node (lf 5973385299) (lf 1135032458745348196) (lf 5973385299) (lf 5973385299)) (node (lf 8121131093) (lf 130854501072956) (lf 8121131093) (lf 8121131093))) (node (node (lf 87421577519247) (lf 107214464221236) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622825) (lf 8265105207707556298792) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 15570722920) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664527037))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 9150422813661565763608) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 1135002771931398190) (lf 17114325167) (lf 17114325167)) (node (lf 57731139051561) (lf 9445525676248111906828) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 927837191354310790) (lf 3211615) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 9371972920119112007752) (lf 1794253) (lf 1794253)) (node (lf 61030076833839) (lf 9445777882225291624468) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715094446217) (lf 1116999920173121560) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 9150359766565317345310) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 806229005090111500) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 127558247841886) (lf 16443547829) (lf 16443547829))) (node (node (lf 123155906789528) (lf 1008916280780783688) (lf 123155906789528) (lf 123155906789528)) (node (lf 35738222026797) (lf 9298275998224501112872) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334))) (node (node (node (lf 10134560903) (lf 3424553) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 8265105198911463276568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953559217) (lf 9150539925943575281722) (lf 12953559217) (lf 12953559217)) (node (lf 128108474212521) (lf 1062926485121859596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 3309929) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1026937270790029396) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946225) (lf 6936768495413189017636) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537051025429) (lf 1135014318951071772) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515699) (lf 8264916056523206393896) (lf 1515699) (lf 1515699)) (node (lf 66526963769369) (lf 9529876494) (lf 66526963769369) (lf 66526963769369)) (lf 113643749955258445145505848)) (node (node (lf 88255274414894044227608610) (lf 117655261069323) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570810909) (lf 9150449846254446313516) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (lf 70926889590897))) (node (node (node (lf 110511187370119) (lf 3178813) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 9371657643955939688476) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848834) (lf 9298113881832055013440) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1958123) (lf 8781442890692871716878) (lf 1958123) (lf 1958123))) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 8265105201110486532124) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101190345) (lf 1144031961552912470) (lf 15101190345) (lf 15101190345)) (node (lf 2007251) (lf 108863462883376) (lf 2007251) (lf 2007251))) (node (node (lf 12684861589) (lf 878307491996762156) (lf 12684861589) (lf 12684861589)) (node (lf 4362543157) (lf 7822284270745919422504) (lf 4362543157) (lf 4362543157)) (node (lf 8389402709) (lf 16577331248) (lf 8389402709) (lf 8389402709)) (lf 17114816731)) (node (node (lf 125906229502117) (lf 1117019164512288870) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 9371900847131911159852) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820260004) (lf 8707863076682223829000) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751841)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 7895963151853741735960) (lf 15503515783) (lf 15503515783)) (node (lf 4228341791) (lf 9372062976718496792620) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 6936714439023520940044) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112160656171140) (lf 3293515) (lf 112160656171140) (lf 112160656171140)) (node (lf 15906218125) (lf 9150359765465805717532) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147913) (lf 954873079682203720) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598604) (lf 9445525680646158417940) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 9298275991627431346204) (lf 483379) (lf 483379)) (node (lf 14295908500) (lf 1117019159479058534) (lf 14295908500) (lf 14295908500)) (node (lf 8389566517) (lf 1071960072789884988) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140077751713934) (lf 1116999922454822970) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11585104751533025091634) (lf 1008898683024703528) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862875) (lf 15973376110) (lf 140202833862875) (lf 140202833862875)) (lf 1153060609606910140))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 7822284261949826400280) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806208975238779568176) (lf 9371846808334429126708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500509225) (lf 8560136003903971360780) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288440841) (lf 3318163) (lf 3288440841) (lf 3288440841)) (node (lf 11879702695) (lf 8264979100320919928860) (lf 11879702695) (lf 11879702695)) (node (lf 1925327) (lf 1117002666804641864) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332299202606) (lf 9445525683944693301274) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 32437673631771) (lf 878300893853155356) (lf 32437673631771) (lf 32437673631771)) (node (lf 6936804533563976614036) (lf 7822320294045380313118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 9395658764) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 129757942218856) (lf 974951) (lf 974951))) (node (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 783720900679024684) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838169) (lf 8559919828922833928200) (lf 8657838169) (lf 8657838169)) (lf 9408965512754617893054))) (node (node (node (lf 11208351879) (lf 3522863) (lf 11208351879) (lf 11208351879)) (node (lf 11745468579) (lf 9298167903037351002136) (lf 11745468579) (lf 11745468579)) (node (lf 141300197695665) (lf 1035930176393625658) (lf 141300197695665) (lf 141300197695665)) (node (lf 1049465172316979368) (lf 9445732841830971326476) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371656237074) (lf 3309933) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 8412616103305648078876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989263) (lf 1135023662652325972) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186217) (lf 8707709969688055742500) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4093878299) (lf 878300894658461736) (lf 4093878299) (lf 4093878299)) (node (lf 2023609) (lf 9297933724652820332584) (lf 2023609) (lf 2023609)) (node (lf 103972048137830297584074776) (lf 1112511163281424398) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9445854497302812360888)) (node (node (lf 95119098552483) (lf 1144031961552699403) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187765) (lf 7896107278036934131756) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134568226422340206628) (lf 7305757404690416893960) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 70926889525313))) (node (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416781) (lf 7379454319987958022172) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023060679) (lf 8412724209487914467392) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712109) (lf 108861181181966) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362477609) (lf 1008892085954936860) (lf 4362477609) (lf 4362477609)) (node (lf 13826097352) (lf 9298185957018279116896) (lf 13826097352) (lf 13826097352)) (node (lf 2023635) (lf 129754184122416) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 9371810772940340330536) (lf 4362543129) (lf 4362543129)) (node (lf 8389304349) (lf 12617932860) (lf 8389304349) (lf 8389304349)) (lf 2072701)) (node (node (lf 8412490009117514285188) (lf 138551552344176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 9298122878036193493036) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563847118798886) (lf 6936615359831718608908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 7895981166252251250712) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575611) (lf 9371846805035894243374) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755017) (lf 8707601870102859120652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171471) (lf 3277145) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 7084333436405832597532) (lf 103915728511117) (lf 103915728511117)) (node (lf 876621) (lf 8412679177889687191624) (lf 876621) (lf 876621)) (node (lf 9298226494919463764140) (lf 108861583835156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028832560988180) (lf 878287699444989976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466515) (lf 7084324430306089467934) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 1144052852273938544) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 129755660517446) (lf 16980582645) (lf 16980582645))) (node (node (lf 12953313433) (lf 963877535526600768) (lf 12953313433) (lf 12953313433)) (node (lf 12685107355) (lf 8486529186987256873000) (lf 12685107355) (lf 12685107355)) (node (lf 140202699612375) (lf 122057803939928) (lf 140202699612375) (lf 140202699612375)) (lf 70927023726687))) (node (node (node (lf 10000375941) (lf 3326235) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 8412616101106624823320) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806492703664705568816) (lf 8265105214304626065460) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835916005) (lf 127552744914956) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 9150422815860589019164) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398220994) (lf 9372062992111659581512) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203773255855) (lf 122056126218266) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073901723) (lf 954848888547205148) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 1112497969007476748) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023655) (lf 140753327095916) (lf 2023655) (lf 2023655))) (node (node (lf 1368227) (lf 116555749425219) (lf 1368227) (lf 1368227)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821471) (lf 81372987424776) (lf 17248821471) (lf 17248821471)) (lf 70927023841377))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115119) (lf 9372080980121890029592) (lf 15772115119) (lf 15772115119)) (node (lf 581699) (lf 7822320312737077985344) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 84671925010446) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3260783) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719405) (lf 9371846795140289593372) (lf 3288719405) (lf 3288719405)) (node (lf 1958095) (lf 9372081013107238862932) (lf 1958095) (lf 1958095)) (node (lf 13577380161132323209264) (lf 127554355527716) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 4093878285) (lf 1008898681950724136) (lf 4093878285) (lf 4093878285)) (node (lf 1564839) (lf 783718701655769128) (lf 1564839) (lf 1564839)) (node (lf 745499) (lf 1112492472388780058) (lf 745499) (lf 745499)) (lf 8523849851)) (node (node (lf 125906229436579) (lf 1135030264486920288) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 9298059827641410191404) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081112293) (lf 122054918258696) (lf 134706081112293) (lf 134706081112293)) (lf 70926620958785))) (node (node (node (lf 900812293645844612) (lf 3547567) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723149) (lf 8486258964412544385052) (lf 59927477723149) (lf 59927477723149)) (node (lf 7896134315035445444742) (lf 9371954901322555981888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 129751902421006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309060) (lf 3539321) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494649641645491191848) (lf 8486529180390187106332) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839167571) (lf 1135030259722092640) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 8560289146082511536176) (lf 2056371) (lf 2056371))) (node (node (lf 10671579279) (lf 954870335063883822) (lf 10671579279) (lf 10671579279)) (node (lf 12953526453) (lf 9150485872852442087464) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438240419868) (lf 1112516663926652988) (lf 12839492374438240419868) (lf 12839492374438240419868)) (lf 8658067517)) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 7084401006900703232156) (lf 9298167914032467279916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777063) (lf 6493920523659648335884) (lf 131407277777063) (lf 131407277777063)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p31684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a853c5a9214b158c294c7410a51232e47c88caa14706c40d7838908b9427e00a909ea14319bc363509f803e07ca84ec14921370074054509985a202b2564c53f159121be41c886ea0c30b4483050978f4a12bc258904d210a1b040c3821520814256405882b920620aa849c119036520b6478882ca12306ec0fc490b8e82242a847c18b209941660c19058a11b16dc666508b9f660932844c567028941362df904c8f5b1eb42d55087807a04c411e8084a10b1e9436350838e3e1e62840c041051e027283fc4690e0d41f633784bea0f70a3c7eb5079837607ca83bc4cb012d41be0b2906f012d41d62d9857ea0e709640a45071803e416a837c4af028541b62e084f8a0d704b41b587050a5141a600a8096a0cf0a3c7e050658b7613e2438c8e110e1206e439881aa0c70b44055485990b2228e48188a2a0c319bc1348027097d417e00a80a8a0bb0134054505b8cde09a282cc5670285415e25784ab16571d0439e85a496432c8423b8b2aa0ab0d6c3818606a0a70b1c055505183760ab2827c1bb04d141363d285aaa097174476d5049896212ac2fe86c0a08f0a340dd81f6a08b0a6418450438b5a22a2820c44b08b20daa81fc4ad207b0c7c18e802890b73da434344e3916e216a241c4651ec60dac2408483040e138c01485070a4d40ee0c2818906d540e61018f4e91af131c01980931ed21a122d6c8b711ad16a62d684b50b5140de0888526900f1cf421588068f671cf43d950358ebe1cd43de86ab0f4140ce18c80e707060cea818c35506a2065a44cc89909514026212845c8eb31cec3ac4fb58e763ed23aec73b0eb92436804890c91a7240c4694f8d8e763e32817c3911f190e6618b8137073140b618b8398a057243c48650298e760e3c3ab50278ac205e409c502591022342811c139107220427dac6511f69242e280852890fb21f443f890a90c323e44305021819e0c9a433c90f10cd407e0aa8e8ca03b0834304501b9d463a340bc8e5aa033176c3835017819e3a927fecffd064d3fae39d838f1fd520ce4198326a02b1cec3268756a0271cec7f550118dfa1e52807c42f0d89226e399870f09fe1d34804889a9d371cac19e486382be3a6a402c80510c50c9e18a8326a01b1cf43b287aea0170c641f7837f0e560cea804c90f11e508ae1bd8733045521464748850a00f21e447bc8f911ed40163938794a007200c47e433f86320cfa115c22b0e9a400642888e911f53ffe18c837f06753ff642f88f49d1705547454ffb8e561e527fcc80510f93fde2e285e69feb3fb4090483591f220d27f9c06302413fc639d872110ca0d4c3ab4fef8e761c941c287569067047c42f883290cb1714304485f9212217a403c7710f650d3640388650699213e43c88f9109d231e48788c69fdb20d447c88789fd71c7c3ab48e791d2239a7f4c6ff06d53f9e397833c9fcb1cf421787b30f6a1bfc160836a906f1d943c882a10f29200e40188369fc70c6c39e87710e0d0ce618c8338867b0c6419e4fe18ef63bda7efc761072f0c5c1cb4fdd921e226a7edc7650f613f663358fd78376098a7eaca250a862872417c1b904311e6e470882e866f0c6419b47978f361bac3cb4fd38e761c845274fcf8e763f3a7e8c7290f312e4e39d8b928be31cfc10885cb0c0d17ae2f586ed0be13f3e1c787230eb53f3663f8d010fba34127e5c35106be09427e4cc871a361f0468e4fc78182050a7e2c72d0bcd3f0e1c682529f8301047b34fbf82da233e01f809688af115c224836a900320044674fbd8552133402080989f770d7c22e4fb987161d72240c46509013ede39d8fb5871e1d72529ca5306c21ed27d9c387071a06ca28ec63d11a6240c46645178a2e1bbc28e4fb18dd61bf428a4faf8536026252ac38d063e041c7b14a538e7a149c37e87ae84ab0834305424f849e0d4c12a4a4f871e1d6a526ca4f149a294c2978a5497330e443ae4b9387221d6a5c5cfaf17262e642978b8a9f5f3ebc5c7853317093ebe29b85431705293e5228a4f0a66291a522c5370a8629127d6c2150b8a181a7d5c7210ea9168e08a85a30862149c37e87b29f53204c48188589f4f0af43624fa58afe3e8e40b88a791c2229a7d0c665097d3e7e26484f8909322dc4244f9d8ac61c1a1cec39d030205027cdc15f0afd3e66332869a9f2f0a8c7b34f9589b613da7c9c4e109ed3e460d384fa9f1f00647c24f8d8e3e1d627c5c019052e3d9a7c4c4e11f053e1e095807c9f0b0a247b34f83857602aa7c0c01f00323dfe123807e9efb0e3c1254f7b82fe02a27bcc38d04993dde26584f6910324044404f75803e006403f4f73847201fa7b8c24100fd3dbe2648f6d89be13da7b2c4310eca3d9240ec90110393dae094836a9073240441c4f6991ae22dc40c4f6789960262423c81511e2211a27ec4e1015513ee27d84ab09f922ee1a283490875148e45e88ba89ff13fc2914f658e7a16743f487b29ec71cfc106836a9ec310ac3b883a8815f13b405741db83b607ac0144f5f8e7a1af47aec2150c193d6e7ad8d170c522e9a7adc6110c2e2ea230ac6110c2a32da7acc20d0c0d3d5e30885c30ba93d561b7831503960f041924cf19eaa33c430c8cf29eab18943098cf89ea704342934233848a08cc1b54f5186de0eb421c4f4f8b8617da0ebc1d703c600a23a3c7330e8d28ae1b783771455) (ReplayFast.packedGroup 6 0x1e6c40b518d905a20f28b0c72522c1462e0bc8906a31314848bd5187870e09328c2c2b704c5460e07a873101ed46060c584eb20b945fe290813b22e245ea8bec4ed05a640ec82e517b89a217d423751798cd2199c38350ed8e8a43b28bbc1c10bd945d60f981f70bca0cea06cc023017607cc19080d8a2e70abc2f986c4a2e32214452516f8a4211c28b6c28b0d3545ae3158a82a2d30b441345167912222ba8b2c7450fc5458e2b583a7028d45861c28758a1b7008c0fb40ffa1b60cea07cc0ff002e03e28afc66b0516098a8aec5690e0d232681c82c705a606240c2903b0466115418845d5919223042ea515b82fe445a895c14d225545662668039052e02628abc8af0b21455627380aaa0c713b48315055853a41522cfc5050b3e149a8a9c17f015945463fe87fb229f1d943db514d88561dc43db50198bbe40628a5c5c50c0d452625584b70d35451e054805506d545162808526a28713ac2d551418ac244fe44c883f0271415601e8239061a436418982c120aa3dae0988f6a8277157409d513d8b6e1d14665513b8bc21a6a89cc427216544de2c888b3110d18e631d81c70c7144d639487949013220440450498f4a412214dc04105360252899c05300f944c63d285a4a25f02f40a88138a25b1dcc1d44113821e044c014512b817a04e2894c4c30ef61b6c34551278e0217ba892c28921a106de2fe847c827716c42bd401384c609940db8395002620f409d512180824482891d0d700f544861478094a23f0a2404a511d88b606b288dc2bd0d8d446622d81b2a22f058c7e351158dfa14a2889c2b906d544461238310a21f06e4014510d857a442e22d8310a21321b448b510782b600cc049502782c6409a882c01904c5440e2b388eca20317142f450ff8f4a1fe287ec129046143ee2f98474a1ef0a140fb50dd9072157c86e8138a1d720e42af813b21bb003c3ff50cb8bea11ca85cc8e31111425e01e9096a13708e41895097847201ea847c44721b9421609590b8a0d71584483506585760c4282ad0dd00f54146092812d06d541361608310a0730b1c81bc4ed015940d625b8262a04f030407b50238bfe08627a8c66f20b641441324f4f8cbe0ac435a4a538bfa1202118c23104860daa522c4e700b202a248ec23b0625246e029846521d5243e26e90969213043483548d7810e235a483c0332045226e299889a92070a1487b490189be41b247cc4e9211d23c6274906491df13a484248ed89d241323d6c4e90f5923a604590268e6f1cdc81c47a38e7a294a3d0c54f14891ce639b8f4e8bf31cdc2fc45f78e6e17da27fc73909fd1d2e399874a8e9f1ccc3a747498e661d223a6c7330e991cd639a87a28c2b1cd43d0447588be11d209dc08b027511be22f846e88e7117c23943258c26185209cc08b02710c5618a832486530c5419440a38112028a238c45f08e1230e2068f508127021c04948bd89da432a43fc4eb213521b643f886c90af21fc42b482790fe209a44ac8f9112921ce47c88c2909721cc425483f90e620fa418c8731061209643988249123240c448488d917a2232429c8e910a523864848906918324244604869921221a2420c9091081210e4878842916f22dc48e48db91c2246a44fc8e1113d004e4788012913b23c444e488591e222123ffc9010ffd22b648088da912f240445646e791de1b9a44ac8ed0dcd12a644a84a89127224c2544891912212a2447c89709511ffe44784a880271ffc009502f8e7640ba20dc41b2069407639f901ca02b141c81b4fdb8e7a3f6a7f8c38f202918fe31f8ff090cb1cfc43245a38e7a168a7d5c73b1f553ee639d8fb8949f1cec5274fad8e7e3eb212ac73f04a91216232848488fb119423e47af8e7a1eba515c37914551ede39e87b68f631cf43d8450b88ce142a3adc73b0eb51d5e39d87568eab1cec3aa47b58e7a1ed2064c31f01910cee18c833a8c131cfc3044f5d8e7e3d72306c73f0c19181639f86049eab1c6c7aa4f598e7e3d62303c73f0c0d182e39f860a88ff119423f45cd88d217327a9c7411ea514963a085248a5b1d0429645278e82149a295c7410a550b4e27682d28df31be482a50f989c241727ecc2911fb13f4e3268fd2a1ef0aec0bf80ad096e3f5a87ac05909ce3e0a879c6b50b26237e46f88b391c222ca811c087029a02f48118092a1e30a147eb50ef89ca12fa876c79f1a3943ae01e90e9837600a2873c243046206040be836aa1cb148425484711122240c44150e3857e0daa471c8b711c5438614282bb037609847eb84b70ce60ea405650df8f3e1ad2829c4ed20a5437622a90d6a1b7010c0fb50d7809e435a86cc447058a0c4286bc05106d54356144809aa1a700e404b480f90e6203a042c2470107020c00a8084a1a319bc15e826283fb1e0c2bf41f583fa00640fa42d380ae0b4c05550cf8e4e1e62866c24906d5420e3fc90830ff520ee481883aa1970b4485050c98cb619642e2860ca13305fc84c509b8ace064484d48139206204a863c77b1e213d8618d8f60a18b15142c0509ba136050a861c76f0f6543063c18686975f2ebc5cd87c5176142fe2db85131999423e84784af20c942f6166836aa177013485cc03b00f50ea618d8429075142de00f84fc97331cec5cc50b5899613e2859c31b075142c616890af8cde098a856c5290b4942ae14790a98376)) (q (ReplayFast.packedGroup 6 0x15a4967d1830a2a03da966c01f0be21202965c03d21ed3e1601c8f84a593136c24a805309014b1e2e28604a12b01ac84a80d29013202403552c580723d9a961c0c502fa050a960c381066d4afe0b88094a57b0ccc0f952bb8bca177438350f3815202ac0bb82af21e54ae60ce8a44a3b712bc8ed52b789b6126a95ac7830cbe216a959c38301de04ca2fcc5c30bf14ac61f98796a55f0e7c13251b9899213da882c291215140d615d91050132005400c90350155441615d84ab096244148dc52ad899a0aac04d52ab89164aaa7d7c4cb1f5d4aae0248521226e11c2954c039254f0a4c7b352a582ee472292bc51f24ad4a8e0dd839f04cd4a860dd8260a53f02a40d9805500ae410294ec5012537045429344ff895e13d21a2c18b1489048e08284fe823b048c1a2811ca5330dcc3a551918996434a02dc05b23214a5e011801901f54a561139001a0021d32949c1bb03f54a4684882aca51f0164273847e836f13940db528d821a14a28c9c01523254a2e02180fb2513008c0fc5287a32601ea8ddc03b237601ea942c4e109f148e62699238a50713840545269860213f2713c54b0e1e1d2a618c7290f212eee2ce8bb988621ed2076ce651cfe174473e40e181da03840144b7f8a4e1e82545c1b9097200f40288028879b0f1c1e683bb18612a1e5dc83b7150e0eb454543b797720ec41db8bba96f749a45bf861916f52f6614e91e897872f6c5ec862517b92ee65448bb907862f0a712ced31c592ef67128bed0e2e2ef2712c71d0e2a2efa5e2ce271c490ee61dc8bd1177e0eb45e243b9a5062f0c1dc8bbaa5070ecc1e28bb8a5033d84363527f820a226a93ece93029e3ad276bc0ef1dad1a2e0bb81b08d07122c78e410b88a606c2083c10b020e00a224fc683093e1a2a93dd0d7005149e616582cf06d549de10f8ba0a4eb179c14885eca4e7174471f527186e2033c0809002a4df011c0258db0a4db04440144eed875247f40d94ed78e620cf270ace151c413b3e13f827d1d9d3b4e76b8eed04f23b4a76bc27304de3b5a70fc26d1c3d078e0f1824ca4b7012c26980a296f3496c5bc4e1784ee09c413a8e16a35f1c448d7526b8c422c22934c6330c3a32ca5d3c61b0c6218d45d35267897a12d4932c73f0e7a1b0270ac27b1c29498e02d8480a4c3010c07a4ce5817e03d2526c5d11ad11e8652687a119ca14e429a8cca99cb33142a28ce48f43152c3d0853f1985497e2638d92a4bb010c07c80f7063246fa92dd25b24ba18d43138ba2a4bb496c5d4862f1a19496e31886370c562e825bccb7924b632ac3168cb6a4b718a43198cac96f32df45bf862516f1389e71485211c4d13ce26f84f2a4b3059c90e525782ee169a92ac1550abe04e2929c04b08e50e9e1d183a70f6149463b583a89ef301f403f82091ef1493e29085b11985493601c8f96a497138427a52498f3e164a923c4dd09f1491600b8096a4870e34128485b898e216c0495241889e0c3a91fc18d030e08c291ec4c90d3548ee2909239809611c291bc1a109f548d62b381830b4d44be2af912ea46719ac13352318a2604ea917c4cb1f7d48b641f88aaa45716f427d522989c23dea913c293013548961a98132a44705fc87c5221850e0c2290fc12f065a03d290ec4b1095e0e7c90dc1472433008c1335217809211c28d2c4e1234948560609213873e051a350c651149d1a6634c84b10d41484610a8606a41f00a481e820f06d5213e427843ea41b1d9c3b484bea417005400f81faa4130b54903c1890159481624b805314a5480e3fd87f90e3e293a900c66f21e11fa63b287e90f2147fe388874ca3fb107c859515580b245523afc75f0c2947ee38a8377078a4082801c70f0a96047c801874aa3f31cac3b590b306a2109c7ec8338a3ef1bac37785990a4e0d843d951f5882210ea8f9c3fb2065475e387854b0f8e475c3a551f18a861d2a1d4c13d075147be20891ed8fa60de43a591eba00e10ea8f4c6650d39479e3b287b2a0eb157483a51e589d212fa8e3c45f238d438648190e0a3c71dac13351e18cba1ddc34e51798a1645e28efc7ff11a21a1a7d7c0411f5d47760c581b2a3b712f434d51d98e92475e8038438a26313a489851d582aa157c2bd44a98952474e4538578a3a3058c0c18fc6a39f1cec32a51cd88e2150429c80d4a39713ac0c580a8a35704ec2ae91aaa3930abc05648d988b60c4a425c84b11b1471e865865f112547162af8890a28302f48a051438316450a8e1c6650d8d46c639791b0a2d319bc8b451c1847a08bc0eb91bf817e0daa8dec76b216546e614491b88327064c05451bb803a03ea8dcc2bb013202ac25891b7803e098a8dac5650ce612fa8d9c5ad111d224e4428892a36307bc19c51af86e61d22215c77108561ec28d6c831113146ae45384a8a2af20ec8ab45418a8214bc23851a9910a20f28d3c1150a5546960268f82a19b08d486651a389aa1ffa871c0a921c602aa8d0c3830675467e06a919d906222aa8cdc1bb052207da85ec2c92179438e21690e2a333141c294519782ee02a2436c1df00511b9e43686e6a19713448655195825e435a8c9c01f03f143be23290eea32301741b550f7837643da2e6c1c10b99463e13182670412109c16b4a5389ca294a32bc5b30af10aa62fe8656813b13341548041013943be33290ee85471334151809a8f37) (ReplayFast.packedGroup 6 0x4cf252bcb9b00c6295a9f5c0a9003a03d41bf81aca7d30cbc07c52bf85a24e22152c2a5257d4f9e3a0873d0b514f9613a8783093d4f8e3c181570afd4f861348263055a4f7e1ec83e503694f76204825908054e3601e813127194f6e104824ca7b3108422e53d7809245ba9eac65f23454f4e0119260a7a3197c26887fea79f197c2688890a79b09d43c191de82e700fc0b9829301294f2e3018484a793197c34345d58b8617542fb53c383760a3419581faa77704bc9dd400180024f0a8a0c08b22814f1e0628028a78b07841c083f7066d4f0e440916ea7830c6418e86f10e06179c0fc53bf847a08bc1b553bd82120daa9ddc32f24c14ed60dd93b4a77310a420153b7805202fc85e53b5851a4af29d7c03d047a4eba9d9c02303e54a4e1469292a737139c9cd50c184ea430284ec4eb032242728efc65f0d9e477a9d8c00d01b54ebe19781f282d70a4c0b553ad873e10129d5d01512354ea61689154a74f013402c849a90db07c443650db802e436a9d2cfa30125064e02a8192a747157c0aa857ea7430ccc0b7844f08114e7e25784bd0d39438e02b90e2a73b0164522818521c54e6e39f874100b212129ccc17f02894e5e2808514a72b3d4c3828f6aa72711541228312a72304ac85d516d8cd645b29c7c3190636101a438c31f0636051a1e9c09310e20f4a9c6c23d00f545762b5915ca273099c89c8262a6af19ac9ab529380860ccc949538b8e8a15629c4c4eb031602b29c3c72f06714e1637586fb0bd9451e81d9146a7071d0408a836aa39f1cfc8e753818cd6099c8829176a6ff0f7413350df89aa437a9bec5f50da21e7c68c532b8e4e17b297ac4e1093246e2968c4d126554ad60b192d0a55709fc95a51d786f2475a875c08b21d5437604590dc8d7f403435f437585f20dd243ec7d310f90f3626792aa876f0f341db518b8ac2462a801c37d200547be38591ee9e9f1b3c7a749098e8224227bfc4991efd41b6265906ca47716fc97a4ecf89a648ea341c48f0d052e9e13b8ece96f72e9c5bd521f8076487a8f8c70f23e144ee14e913aa0c313b4830534585224d129bdc4991f014d1e14a9346a34314bc8d042058c22081218ac3730629494e26992528e6b106439a52a3851a4a8a9bcc4cb013547e61f191f8a3ff0dcc8ff520989da4822883c4c5220d440e0c191028e6f185c39b531587de4c52882c66b220919c63f7902e8b9b19c42e64ed787063b5a8f9c72b23e5242e086890aa02b1d0480a4ff18e423fc235ac8dd0d694dde227831281ff03fc0fa537588ca12fa9b9c48709f54dc602984951ee54d9e2499366a6df13747cf536d89ba16f47cf536b89b64da624a84f6a6cf136c8dc536588420b5a9b1c6cf0d654d8624c84faa6bf19ac34e535d8482020a9adc55d0b214d6626d849523714d5e1cf921902814d56060839d089e058c0b4839f050e12f4991826707fe09940be801f00320cb490753538b6649229a6c04326994d4639785e6a04f00ec0959026a01f403c360530d807a4c32984c499010a091c98484faa69f17143218f58a57b010c95e534d8666443c82892608f371e6c069439d82ce0e7287ed34d00fa43f403f534d80a2013c7b5823101054d260c19348a6970a1c1cd82b904c14d262b3816702854d1e335839b04c93e1e01d8f86a12f04ac84b4f73807a3dca7b8c03d1ee14d1601e824103764d0e2f081f6a6830e443ac533f89b611fa99ec143096a02a299dc17f0576442299cc0df005141fe233907ea32f01148cb53378e461d5299ac66f1f4d4cce22f855d099e1ffa998c59d0f654cbe24691c6a3a3159c8e8532d8f3a1b02896c66b04c504fe09f912ca1ab132c86a532b8112012c24491c6a34715748d15329891a432a993c65f264b1b2c34252eb89ba4baa884c4e101591b2620c8763072e442430a46c38d9212dc361505fa0ee138482f532381820502887c46500ba443a8b7c4cf22dd1afe3da8807084a101235dc6bb0d7e12fa900c2bd24011e1638987610cf21e12990c71b064d4c6e389931aa343162409147398e6203bc8d04205840a1aa439c531f8e1a18b498ec37b0e914c6e33f8761077a1e12713c37d1c4d4c661bd86330e9d4c0e20c9302a62f1c2c3a551d9822a065a7fac10106ee3fd48fa41038206047a744ce8902aa37fa1bac3750c661c443ee91d890fb0de438583b30ec210ec43e8784862b1c4418a531586fe4c4e3958338a6231fc41c58f8ca61f153c94cc71125314c3611c81f6a6171c7c3aa530983560c4a91fc42f0f6947b620991ec908f48fc03d41d3908e074a8f6c70b23d94c1e21791e68e6b1d8c39a530587021cbc0f4833ca6071d8c2c58734a5ff1c9497f484f86ea213c1135301870a0cea97fc3850eb54bf61c28725067121c64388816a5f71e3434e52f9898e024a804c46508ce4a323f6c38b0fda402297bc17f02ca41bc04b801d095602a297ac7a9031a16aa46fc6b711be163a979cb991f6e020a978c82511711f9621a877f0fc94bbe01c92bea5db3c341398e40a43b0dac85e839b04c148567b085a882d305a490a416b82d6487404d52eb8b7a13d2974cea7225e3b0a973c383066d4b96029807ea5c70e8c13052e18a263ca296fc04b21954b762898554a5b712c413352d9897600a296bc2c722a94b563cf8f3ea5a709e40495035851240d2968c0c1222e))) (q (q (ReplayFast.packedGroup 6 0x5447064b5d976a2d3c16f8b5c976b0b8c1768bb4a44b0d9491254ff815610b405454fd8ec60e5a9e3c03d03ee0e049df90d7278d4b869708ea6a73b139c9ce54fb8996491a283c50702220322a7cc7230eb153de24d942e96b753dc17e82eb16b553de5af82e716e553d60d981af089e05d2a32c28528c953ce18e831b050a0982a78c791080153be25980aaa9db01642738480a9d70c6c18f817f02c60502a74c6f10e0a0c6418f851501f9538e2b3831b063e538aa73c88124a54ab60b892aca7f304ac9fc54e586360c6414f94e4a1a7059486954e5889e0ffaa71c1830291538618d831f02fe059c0a054df863a0c6c8b454dd80e601b401454db852a48ce18e831b246553661ad8359063a0c6c13082670cde0b5aa6bc4a70b01516618e831b28b1535614e9464a9a70c7418d828b2465519611c9464a13b159c84e54d181ee0e0c07e54cfa34620423bec4c704fe1df2198c3310bc607d2333c23b0bc2199aa66c8db11a94ff636693fc923b0a6448e532980924ca2a65c2bb293d5326722879f1c79531e268852127ae1e7ca62c8871166163aa61c6cd0ef61e7c65c900d19754cbe02484d1265d5306a238f34a97f117c2ae889327ad511e26194469013123402482211012432a812d0cb204a1a12a5ec37b044d52ee2ae83cca97340d46d754b789c23ddaa5ac46b0d0612246f0463b900218eaa59c84b0d09455e2b09157225552c60ad91071f4648c2a57d0f51b0552b6268879f0b6a14842ca52d3806a4b4a358c5870d6152ae0bb906a907f20fc45c54a9822a08c28c4c4892311235e2e888d6821b043429554a784fe09f476a54a59a62380c01b8e189a6300d40198e9083a7056419181d30125064e27581929a5f34c4697836aa2bf0aec8af4cef8f3e33ba995c469095a12ec34e932b0d35519601e94648aab04642aa52218576488274ec15b1d39293e0bf8a4ea0231bbc8084e8b82be3a2aa51c52108dd52867f38400a52f17b4397872d252d235e13e865f0d96235aa4fc28704c53fa63798fe8a93b05bc19983fea9370e3481881ac96fb2dec65b8cb10c422df2a4cc72d0a2a1c042f653ad87ee03ea9c5c45b28aa506418982b9045942363bf908ca67f16dc9c5422d846e08b41b552e385724b8a7aed25928fa1a6a32dc167275919660298495267d176e12384c909323e548dc8f6f09f6020c25b865b0bb6177ca0b813103561d6432c91108cb7132434b86710cb519667ae8658a92f483c109836a9d3b057c74e547d8cd651f2a4ac053092a3e1aa49d1e322714dd695b9375093552462a5854517f9199e34c869b1f320c4c186866726223d7432a548f8e3e1e52a46c28b0d39522e95b84faa913057c9d29484a90f05bc22781b4a90b1dfc83a5483899245b2a40c499284d51fe0df8268a8fb0e7c34e878f270151ee060816301e94d1e15c9346a8f3049c891547780f6423c1895475a3b615a480c54738dee1452a38c66b01f247e4133802328e1492626c856102f24922a38c01901ed4b2e3cf858ea4f7458c3d990a08b8f0a142e34fff847200f496581bb03e61cbc7ff83128b8f08e401e9465259606ec0f993af0e5e179c37a84690df6171c89c826301820ae493d5195807601fc8ca8082a8df45843ac872103f151b61b59463062251ae21286c6a8d312647b654638582518a9fcc31f27f1519e39f873b0cb111462288312a8cb0c6418e81f2923b114448e44438572110c18452e5892a4b92a05c6712815518e162836aa8c3137c363545f89be12faa2ec4af09f13e562498f94a8b716bc27d533d86324cf2a2cc2bd20b5428615e90a0a8af22044084a4f82ce06b23dbd1512406293c37587b6941b29dc0318a0ca8ab116c187545389363db2a28c26b21a14f265e68c130f8e303a3bec77d27914a561bd9294a89f0aec878544da81a4382822c44f2089512e15d9388a87f0a1ca1f54498bfa06dc93186c1201e149c37e87b29d37101474d83fea88f1dec9e4534d803e511a8dfc16f269a08dc11691bea88f006403e5445914e1602a21c6fd0f214b2e11c92ca8d031dec3405441845a50fe15b8308a87b152c3a646818cbe1b34340543b8cbe1b2c34054398e7a1b0a9aac16909724d52a1bc77b0f063c42a1ac32d06d54f4e19993d2a867008c00c80fca8630c6418d83fea85f12d425784f68553124c15453d3a7a64af2a16c6cd255550ae1428266a84b1b3432f9424a83316f4a0c5429892648aaa0ec44f2839509e0958084a84b1df40ac885aa7931b349e45409889e5022a11c15901255036227940ca8431cec39e87faa83f060c0b3839f2111506ea0d81b4a83b0af4a04541b821206c2a0cc4dd030e13e40d984af021a169a9d0c2992741505e24c9410a82b14849ad5413a2ba0522a08c5c109f51a2e0a5868a892f125c972540f9ed6448aa06c29906254aae0af92aaa817501c393865aa8130a1c18754078cb619642e285eea09b4144119904ca80b084c9075403896612b427c540188a61fe29ffc15b27fb1dec42d53fb809a3dc20dec469037a00a29fcc31901f53bfe3168b0088e70854305400b801611ca6b9ceff1ae643329fbc6a50b1d4fd63398262a7df05fc9f7533d86fe0daa152c04105494bde99e92f6a7e7046c0a880d4a7e3030c28a53efa5460e7c0b384bd02894fb6821849ea67b005400b817f02ca) (ReplayFast.packedGroup 6 0x10247e4436180a6125403e803d03ae09ac1b08351085a109c24881ac83c740541358131034e06ac0d093951ea6050c21784270dde1bf43ac8791080a0cec1da8f1103b60e9420481e315a5102650d8874874b09ac58a81e3811e38020edc1db1f92286c52f41db8f861f2c3de8c8c83af4b2439f84950956014c23f84c9095a078c7b8803d210e01f403f903f0252120c210842f084e13ec2e081a70b7a4bcc80a8f5303ae076c01486ef0dfa07643c88409076a21c47888a8d11190c763808f5283c7125427d831d0996132424a8b2101060c04156951325920854255805308fe525425784c10b8216f40f1844503520e5e0d18a5283c70e940418301055a0eac12c805300fa005c28b821500c22c8c1fe816707ee06742098351081610bc16781e3269e183c32386c914561b8c1cb8fc9165a21d63eb8d20872f10ec43a8867145253f41cb87611a4128a628b8a2e8dc7286c371843b10f221d447b8867235e1d24a7e870d1865286e3ee87c714351b263648a2914be322c3e78c909453145c519951518de28a46354a33986a2cd451a927118bd28a628b9515146e31a42a886791e911b2628b8c8718da323c6468a3918c61ef45e044138106145c10a873f05ae288c35186bd0bd64bcc126835506da104c5148c87191e311c64687bd0d9128a65148a3314bf1f0c3dd8c8894671b245978c430c623112514cc8b1922319463887cf1451104e28b80611652104c37187dd14371f4c68f46e39436103421d887910ea23dc43383970dc61d843a58a5f0a96337a50dca3318962ccc2a88ff48827104c3e3843b14361b2443a902b0ebe0bf462e4b29a5e6020c28b8b29177a2cb43648a2f989e28bc6248bc18a923cb25decd1d197e189c68a4b2996522cbc17e8fc8965f3abc72c8f4b29623d12596c7cb1f912ca66b98efd1c5652c474a4b23835a051ca4d842d27052c8618e92c9042a1cfc24a84ab00a611fca4a84c9099604c47c884fb0b8216f40d593951ea6109c37786fd067a1e4420182b90559286e7178eb71d2e39c48c58f02866f1eec3e28c7c863b125418e833706c20d44210842d084e3e44248c4950956014c23f94950992132c257807d0366005c2e085bd0292149c0ba86ef0dfa0cf4a784337863a544ca4a8517092a12ac029847f259211ac2648061066e020c27d85c1035216f451185eb25e6286c24887a38d7a1e8a511c215048e17f416b4a1b94362f3c6078bdd180e1f2c3138f3a9437286c5118bdb180a1544559c62b1e4d286e5468a1b143a2f542a886311e89286e5148a1b1786152c7a24a298c62151c7a2449197de304c5f08a291812305c1bec37d0e321242438cc1317c230646048c170c4a2aca1d2c35d0e0a149a19bc4951f210c76a8992c9042a1cfc24a84ab00a611fca4a846b0962018443883a502ee0cdc5298f6b06360c741334a5380a6020c0d68305070e0b5c529824c963f0c141c393d8866f145c2648351084210bc2138b23066e06c40d683b50b8216f47a98f110f2e1bbc5de8759111a2a345e08bef182e2f841b98490951b1f0c3e58bce911b2f3460887c1182521c62578871085a109c0a24871895e21c49619513292a145c96482150e7e125423584c900c20dac7b5836d01060e1c1c78243070206d416b85c10d7a49643cb8bbd151a223454a857718212a365478a1d17aa2f245f58bed17de15441e591ec911b223454b8577182922362488bc7151a2f7c50d8be105fa0f2c20991d6892318c42a384910e9a223447e43a5aa26525428b92c9092a12ac029847f099212c41d28b21163e294c35e85eb282213ec97985bd164647645988b29165e2cb43e186251e752c8e1a88445084e3a6a58fd2c9042a0b5c1ac844507362c7c1334b21a592085439f849500a611fc984844f28622c84966934b1ed6020ca5481ac96430b1427d8f6b0b7a47640d643a5aa26525428b92c9092a12ac029847f09620e949848215096212ac15e92cd0c0e1bec89c43a5a592085439f849500a653641d2842105ae3dac529918701050e96964849529b2085439f8053163e44e413383a505ae3dac5298083035a06d412685bd20612c7e96482150e7e17cc24a805300324d347bc807f1ed6191c2168b2f28222c8c5968b21163e1f74a8ac5471e59544e96482150e7e1254255805308fe460487c94ff030a149c38087051ed6020c86682d10c0d544671c804b1bf1543e13e82771da154360598e7caa1700ec95a53eb815202b400a821320a24fac8a35509817a4952a83c65f09861b3c86055058132006489c50ff8b7e43fa9dbc78d23d14e8e26293a28b9708442e58608a26f06ec9db4b5989ae148489b923895671ddca828c17266e3fbc7db8b991f562fbc5e08b59145230242a48ab2aa0b1f3c7a2854d0a76151c2a88c0117f22fbc51485010b7a3d4aa81c633235d51ce1c5872127771fcc3ac4ab38b9e072433c81f50d323b9a558cab104e609bc76a4ab19dd609e476841278a2e03049dd8aaf150e3ec401e90d7156203bc093836b277e06e40fc80290e5a41fa558c51701822abc5438fb1230641fc8744aaf8dd251ca543c7050de214521dbcb1516221f1457b43b5950e0edc1da8aaf075e2ac21dac3c1076a2acaa80d5012a0631ec3e58d04aa071f243f08c8eaa031f743ed87c318fd3836021833303f538061db8bb59c02)) (q (ReplayFast.packedGroup 6 0x121c0eb84c9099612c425784ad098212ac1578821145e28e408c8129026201bc03c8075207a0364529910710ea3a946ad946316463aa2529c26b26ee543a06cc8291022503443a826b04ee3a4c511803301b243a243ad10710e928e651782af147206cc0da81770296059c92d881f1076294c569910701263a34002925495a709ac13b909b1d2644bc75a4a539a62024c13e8eb32a123a4251cca2f089e11340598d6d1d262964a879106945f04ac01d816f03c628f4a4381b529d2113452c93db2245208624384b1095e130425582af104204ac01d8a3d018a529c5298a2f150e4fe2517c03b025628bc51c4a53836606d40bb814b02c6496c049881f000a00d441d92551d6528e609582af055a28e4104824d1f660e1c0bb81b524b6052c0b1881f012620ec0598005006a49547584a398256078c01d912300f60d541a9801d003e099c51c933d01f603d47d8816323f928e60d981b5027a0ea47b081970dfa42b2062c12b03c612c425684ab00e2171c0628355047a28da410c821055e3c2c74c8b23220e3c3c13b82bd1dd52086157827f220e3a940598b231d260af475442c18596043c27d8499090e075c26484cb096212b426084ab055e3c7c1608f0d104239fc51c8ea715a63b845298811220e09ac1398fff1ded294e40e88811d9e294a569c15f09824b4c13c8811296220744408a5395663cc251ccf0d025600ec0f18a3902c6030481381b5230603d4093837f067128e609581e31cfe36546c98ec3147e3cc45298a3911d9294e01d812b1cfe057c6ca8d93055e05dc0c3925b103e204c41d92d324aa3b8400293bf012628dc135947690433c340af8d951b263c7c8c0922321f201348d294ff030a3cc42958ec302ee3bdc2d884cf0a4209cc671915715de2fc417d82fd1d4e066c15691c116e10b0626481d71e3e0b2c08784fb093212bc25582c11cfe460491190f9030a3cc42958ec302ee16c4267852102aa455c577816f1d4d0b0679b8487055e23b422782c124b605dc0d98079050e0c4a160cd951b26207c410883b110a4b7c76792391e7a3cc428f82c1058a169c7b581770306521c97448ed81663bda411c5290e021822165c10f09f6126424381d70992132c7208e3f1c720b2c8c090f9234a38f48d38e230ff316c429086d919c50b2e71f8e41096212bc25684ab055e37e42698ad31646390c5948e230db2208c443888b1166209492d817705961ddc3bd87831c8a38c447684531c7a1fe42d8855d0a421e742c742cb9c7e390471186d9007a34e469e82cf0596294c7b58355047a06cc51b844d2082145c1cb879719ad208e5918e43096212bc2558ecf24a648e471e85f30a3e2acc360913110461e7472288b70ef61d142db87e296530abc59182bd1c852c8e96f90b90d652b4e69c8e3f1a7a390415785eb1c321744594925b02ee2b4c591812b025204c428b839728c6333c3658e4296531744157881f1046208446988e3110a1acc76792391c8638f428f82bd2262388c722827122512c8e71f81b315a6446422a8e450eba2c863a285b70dae33f2569ce3f1c321744711821f0db22e84104908a956712bc255925b24ae48e252fc6d9199d296651e80c480e300f481f8071278103160f1803d2246435c10480c5277d18f62a7863c94a70b3c1658f6b24f2435c06291228d671b2c2fa865f09a21aca51fc55f0b6205e45ac4a3d86d21bdc39d8aaf16562dfa51cd4f5036600ec517d08f060a01ea087c4fb0932121c0eb84c90996043c71d91a5095e13042558f291cf23c9c78c8a2f0aba157c7928ebd23a2060c75085a70a3e48e44418813220e09ac13f92591e0d28be8d28e790096134c04391c7057a3caa087cef10992132c2608a2f021e4604911939121f205dc71d8f2904ee0d8251bc03d00f6014416b926524f20cbc8dd90911f8a1cb43808514945f132c517810f946638ea062c355049a06ec014810f018a02fc0d981af02ea0fc41edc3db04cd28ce0598e78945f13ec03c81e300ee01c481f82090932132426584c1244643e40c281771e5228bc8c08d891e4e0d849df836b0db217ac76d83870ba206d4602816f055928be5178d411c9e4efc1388e1a945f09dc1378da7277e3b9a515c48922fd28a673d94b11bf1288e2898e92911b3ad477981791cd121d60598e9290e349cc70c47a3802e007403f46c9974e3b4a248c5b12962331c33f8ccc8907056c46b441384ee41aa205ce3b1cf210160598ef0872f144c701437d8e0a14a21b0ce3b1d423c948358ebc83c7108421681b283af125427d81d72a264b2410a873f092a12ac029847f292a132426584af0b8216f40f1807d007a0d840d48421072d0d8696484950956014c23f85c10b7a1e8c25784cb0992525439f821503ae078c03e803d0106544c28b846b00c20d8451185eb25e60df42098483080a102ca8a862b199d102e28b840a880b145c3128631192a101451f44838a2e21c42418cad092232621bec5eb0a2e0df436488710f9631b451c8c631906152433d8f2890e3297466a8cb70a9238ec371cf2904fa3b6a364c5171a2a347466e84918cf64b821bec37d0f8e1f746888cd9092232ea1bec37d0f8631ac6308c810923151c559437d990a322c51e8c6506fa31c2241c5170c4e33445e08a5888273b7c72c827d1e99102e64b8a41080b152c79643a59436) (ReplayFast.packedGroup 6 0x132c0628f291c760364778807104d609f413f8edb10423c1a038c0c501b23bc403885c11e5a1324794877b0b7a3c942ae810f1e4e1b5c6c384cb1c76362427892f30b5e13040eb8ea102563e1c041804f211e0c041218fe52791075e0ad8fa5220d036603885bd018a132c71d84c91e5213c426082771466488c87c804d1f0e05dc1b040c580e213c42e0810f25e603642de81d70992132c25781e3234a031416085210a7612241dc851702563e1c041804f047214ac2f58ca30c4a327a29dcf3b1e6e1b3415e8f3887730abc24483b91d063cfc59182bd1e810ee624485210dae1d1473f8ca3193228fc8d392e1222e3b0a160cf311e5e1b5c79a40c58b824bcc2de80c50a2e14f428983b90a423a8a062c12b0582031429d853f148114f62e092f30b7a325c66a853d091214ec71f815b0771078e2e092f30b7a078c06585170596144c64b85510ff3122471f455182b614f2165c2cb1e6e3cfc36e8ef68a7b2b9c64b8cd5034e154452541e3a5e6078c16583b90a423cbc79a8ea30e8a0312165c2cb1dea1b5c77d43b9a5e60b047528eab0e8a122465b42cb8db61b6479d42c19f0e013c295812b018a29442a88ca083c74bcc79b8f3f1dee3a9c3a286dd0189043e03884f10b7a132426584c1021e39047948f3103c63bdc1608ea71f0e01340598e7e858352c4059826f1cfe4fec77041e380e216f4264810f1e623ca42658e4101b213c42e081d7095e130498482c104d652c2087c0d900e213c42de85c1099612bc260810f1e5a3c9471d855d099e078c7789427010a469412393091d42069c0d08e790f4609ac0a1918b1d79078e043877b1b0e362422f827723be3cac16580830262078a165cd871b1209240f1d17d1465043e06c807109e216f42e085af03ae132c25884c10956043c28981e302b60b2c79a877b0b0622ac40d910704d609dc9848ef28597056c28984cf0a4252c409d826b04ee09f413f88a126123b44775889727f64a8c446935a83c7391471e877b0aba133c29085791142220444b935b0b1e05dc3ce94c921f2390ca8890fb0d81043e06c807109e216f42e081d70992132c25782c103c6391471e8e031c461b6c290812b0106090470c8271021d0b06a138085234a091c7518d591ab63aac0948131034e068408687a30a423f94a3181431d52406c3cf8b4083c7036403884f10b7a075c26484cb095e078c7498d6d1ade3bcc0958f870a42020c0268051009e0904124836b0a56543c210842d035a445c0b7888d055a2c920f1c07109e216f40f18ea31f0e01340598e7a83c709dc04380d908be01c427885bd0b82075c260855d099e14840f18eab0ef61b6c8ef8ea90582020c0d5810d18ea0bdc5c842c19ab63564124917d0166396a0f1c27700e213c42de85c103ae1324265812b1f0e020c0268241021e1b6c0598e82821f3e1c027852b003a00ec0958bf314a23284156855102de03148b080f481b301c427885bd0b82075c26484cb09823c6471c8f1f1e36036408794b11d3e3e1ca13804d03c63bba087c26b04ee4c2477740d99e463c649798f1d0e8a1b5c06285171d3e144c66a40c5996e04ac7c38a5d009e14f42958cec80e3075c26484cb096212bc25684c1095613ec24c810f05960b0406c8f1d1b0a01c40f18eef077228bc0628f051db21e0c0af85d125a620642d6943b0ff10ee60eb80d9099213ec24c810f05960b0403881e31dde360c6c28f1d095e130425585171d3e144c1dc8f05089e207466485b10b6e3c6c7919419247608c4a0685eb1db21744667481d8d961fe615e8f208773056c289827f0f0652c48838f1b1032205c2d688a70b0616042db84a70abe3c8c3438ebb0d96440c79041e3816639da062c4b1095e12b42558a2f018901c60eb80d909f6126478e82c10596043c26484cb096212bc25684c10956460491190f9234a3c6c75d81771dde16c42ae815504ee1b6457b890717f6066474f8071145e0ab206cc2c10596043c27d849903ae132426580d92302488c87c81850a56078c255804d29fe46948c084b1095e12b4095803b217628bc51e8071207a082415694a7228e0e1c1c78381036a1e847d88fd11dda0ee43fe8f09218e14845fb41e3a34a460428b81e31d4a3a4c3fc8ea283c705dc8d291810982144c0ad81e300e2543c88394b110223afc41c950880e3469402684b1095e12b42558071271a29620f1c07903322b8453c8ae70a420bec77940d985820b2c08784fb0932132426580d903c6204440e8e5b220e09ac13b827d04fe39a473288211ce520766aa84b1095e12b426084ab145e03147398e650d67057c96941e381b213ec24c8e7d1aaa354416082cb021e132426584b1095e12b426084ab055e20e445686b31d02207473482770db2078c43a8a39018a39cc28b8e5b0f06144c5148cd7121e1e5a51cce7d145e114c28b8e5b1d063ee42898a378e8a335243ac5eb01da33cc60285b7055a114c74141e39cd221d40da81e30bd603b46798c050b6216dc1568e7b1d060ff487f4875825601e428b8e5b0a262e2417b8c6a83c735440f18a5903660d5411e8177146e396c514912f0306397a40ec2af1cfa22b435982bd1d01036616082cb021e13ec24c848709560abc06c881d110202cc7679253156617cc7798f2f16464cd47994821889e426a06cc81105820b2c08784fb0932)))) (q (q (q (ReplayFast.packedGroup 6 0x33a467089c919861ab42ba8a288b9b0afc0cf82190256037c07581a5070606ec18c8367221e0e548fe91210ee24fd485e82b70b991dc6890828504b239642e6c77102ae173478447719b56382c05a8df48b9b055c71a8df71b5a38cc2c4c48b147d0e561b3833506323f1c25c87730ad2240c688870703de085c2e642bf8356067c10c812b01be03ac1c182bf0b121dc488783d302be0e521e9d1d107a644548fe43d3a3a248521cac4c5043204ac15f8589072a10cc190890907a600b46ef4909870606ac0cf81a5043204ac15f85890ee20d9c0dd831904d609cc4818fc723fa4fd485e82b71cda02c46e84903897212f468882131fad1dc620f839508660c8499e8fe927ce34ac8fe802d098a057c1e98273016235d44818d568b130afc0d5819f04320cd40d281bb0b0a161c12e815f0921097620f83190e7a3d843b88d15267a41fc12c825d1ce234422c3c219034a067c20f87411ae64cf2248c4910b0e2bbc2c68afc8b0f162c2c48af289232994531858714dd0afe0d5819f043204ac06f80eb034a107c0dd89091e120afc6928dd9267a16c4887852d1ae6375c6dd8521167e272c0508d11042630a215fc1ab033e08644848f09057e16c4248490989ba47448fe8f610ee616aa248c19f083e124215fc19f083e0afc248cd7d267a14b40588e74857f067c10c80eb01be0afc0dd84910a5a02c4739452d80ae4a0a248c4c5010e04ac0d2819f0356107c1c1933d1fd2242439f873d1af64f9c8fe848b1e123f1c29084cf097233a467094bf1a2202dc356805f1dd640e46c042bf883e2914887933d01623532053c057057e029a10cc1a5033e06ac1c1841f03760e5419d86e90dd64cf48fe9121151609ac0f0829103da0a1412c90a31c9e12bc10c814288170574575421989820e0c19d872f0e4a1bb437786e920161ce42198321063208647208e1b1d4d086600e8219185a007410c84c1033e39640d5890f0c0614b4248840a9d5f388c74ecdf91d3702d46d74e979b9e30960588e6889232e2c6128ef31c463a4c51184909c3700cc70d4e71803a085c0a184b50ace1b148a64e5980ae029a616c13325ca30b2727c38306761ba418c841f0356067c0d28a8b050a428c12c81ed03c24cf437681bb0266435c10c92e5120230b6a0b8604984b0bec1718c251856150c6164e2188ee14a270dcf0d1d3a0f4a545c41f07060cec37586e923fa1cbc0dd8319151600949e381329c034bb413a82771c61175635485d49517067c0d283830676107c374933d0dd647f40a18a8b0265369e5488a990ade2a3a6b9c0eb01be443c29686fd0a0a3f1c8fe4d15883e0dfc18c873d229a4cf40df9279215d082e4369386840f0e0c18c836b0462489410582071a2303ac99c4c69841631a2198c867066133b6017851327e5337e908848497e3134c0bc85b117e13376095950a99471a3c3cb4c9f8abe131486293a2993b16dc64ac77b274532163bd90749907149464e4c818cd60a4488281bb0d361a742f285dd29261dac83f87070ad212fa63ac7551f561c7c34b4c7189c23e7a636c1e117a9040e29f810298d3081c0144c5d8e1a18943a4428f851e42ac2588098989f1db43d74c4984120b5a623c4ed1f411ea63d4842d0b55075652280a900aa14aa0e7c66b04c9001e0ea8007039d3116232849a9887412c7934c358e021bec2b64c33a88a2352617d48b09f130662678a28969330bc0508b4898131c0437685149747480c1884ba18c3a2e8a489c46512252e7e5cf8c091742184c5d24c098c5a18846844b9f8c6618643128b9e980f138405480212419244e26d84be8dbf1aac30ac6150dbe239c48948e58d521b7c47288cb11ee17dc3728748980b1b1c36082150c112fe6211845c97ef05e48ab4bf18a422fc25f9d17124612fc6897883f26b52fbe05e814f01a92f7e26592ea97bb132429e4bdb8b7a491a16ac023029102be16a80ae97af201c82d4bd587024c4a5e7c31907020daa220c42f229d10f61fc81e125f90d06220834108792f263e58d0696631c447fe91ae964f1f1c3e58ba8964b2c945f88b270b1a3002592cbc9164a161c5984bc98b12162c5fc4a1b83b63f2450d8c8a978f3c3470b86c91c412f0e14b9504978319ac34b463b8c7622225dec21d04463b7a0edc79d03b50cde3e3833686ef0ddc8fa468189861a025d3c4c52961110e143844297230a14a204b41852a4d5a59ad39b273921f6206887c966713647a74b2d82e2539220cc4cb1ed90cc620c94fc847f08fc1984b29837650aa1b0c11506c10446088919895a7135487940138116004a46fc4d511bd2976017909494b31db425f4a53977648fc0564a51985648fc6804a4b82ca41da40ec48b27ad202626d84cb103905b60188808807f05b401f911e9483221c44f85b125b928f625785a69473124c27d4a338b7a53ea517c4ed05a648248a34a29891652fa456c45f27a121d68e88eb8892f090424b482184e2074240ec49909ed166e360900f218515467d891348a7b137c27c453b8e021bb428c413f89c2418c33782d1003e008425f80ad027e416a279c49309e50ee60d781b1071204ca1b0c59b22890b06160836118e21f5c66f43618f7a1f2c63742c199ae31ac3e08cd884870a3485441e38356020a087cbd517ba14cc5eb40d986320e0481d40c5825605bc0d640718992) (ReplayFast.packedGroup 6 0x4a541018948876f24d44998b09128107760a983350706077422d875883bb054c06f81a5014e08641c1894d0356111c0cf845b15f229ac115820b1516089499e8b1927ce162c0ee422b863207b40a98447045603ac87b429b8caa126a115c23b1b4608b20eecf430f920eda0a9c383026603fc1c1833b0dde032439787250dd22b6c0d2900b25ce029c0f682d90e720c64030807900ea01bc2238b9f1ed60c0c0ee81ff105e3884115802881ff086407f80e702a503fe1c1833b0e4a1bac377900b014e08640d58447033e069422d90890f663d4c24886351e69029e10c83830632052c05380ff05364b9c19d819f0dd21cbc223822d08ad0a6e07f814b0432054e0cf932281ff029c0a5829b01fe029c56d81ed088e2d1c07580df025631141038d7f1ace054c6a2420787064cf410394050619115e991814121b64b9a14dc29b012a03ac97343d1837207da07fc3d1029608641c180ff0e5e4e1c19d8457033e4c8c14d88cf919e057c6bc48cf86ce0d8c69781571a69115e1c183d101fe1cbc19d938703be029c1868421267a084c0d594031a210f461c1831904760ce43748447046503fe05383830632473c1e886550e4a4bf407f91610372115a1e8ca6f014f052c05384cb119d029e1c191b1043207b40d58447033e116c1e88307168e45840538b5502ae0e0c7088b511a5d2d560f68d351c6e4cf45a8c65528060e52053c2190356111c0cf83d1168e04ac0af81551abe370499e80a7016239725a3cb4702b63a2a5a3cba117690f460a583d10289233e14d88cf25cd2c2610094bd06f61c3c8004b019bda02c47434add82b63a62547ca8f156a0ef45754adb835613ea56cca6701422a92545c21314ef0a149504a6f96d60c322c6c37b020a163444d486d8efe431c786484d96262c5c3e18b1a8c6b0edc31a87d50f7a2bf231acb170fb62bea23dc47b09d907b630792ff03d9186e30d8adb14ee24f430e839515b1186e30d894b15020e543118b088c3718d430d8933072a29fa3bacadd16fa2dec30f863717491dc6301866509ca089436345cd8b9a1dc453f861915011dc6319926a8b9b2a0c588861d161515d634e939f22f1142e285861f0c6e29fa285ca770c422b62276c50b0eea1c1a112c73d084a4cf20f6c19f034a07b42e684ed0ee221b418681ef070615d40ee8a6f042e21346888225067521364b1863313c908963b88383066a04cc3b886ef03da1734276886d061a07bc5458b790aea29bc0ff81c305b21ce403081ab1c422c041bd8633044a333c6758b4719e621347ee91a096032e1c2b88b9495172c043198a7c94df1cfc545447981be06f468884650c11017e037847900be40dc305486d89da17343b8821907060c0c2108b6b0aea1cbc19d903301be0a6c4368213267a2d44319862118ae302c5378b0896a32d5430c8a7f16a229bc5b34b5595022da45378b5290db2d545c5861912ce21b25c5c96504152d56319862113da082a276c5cd09da2dac2ba872f20662d525b5c4210e7e085499e4b558ee20a6c27684210606173430782190e720e0c18c872f0676037c6148c2d04264cf40d58b6b181a2d5430e8c0e96d71d045b58b8b0c3a2c2c5378c5897172c445378c5a96d72a0c5b58b8b0776023c71a4c2d985a315430e896910d931564f9886c985b27bc4364c298e7e518c7d64add96fa2dec68b8623175113b63b88219034a13b4950466d95ba2a0c3118b0a89db17340f687710c1e0e0c18c81dd03de0a744f38b0316f215d4686873f18520e54688806f08f21824305805f0cda13b4a364c2983da086462a900b1a260efc78686d708b63c422e6c77104321732537c08f077634d20f6c771043207b42e6c305060e07641304325864a29bc65986251961161e2e785cd0b0d2e865d0815d02ae37f25d0c1591d1507b610c877103da12c45944b9f87060c6419d81330dd23dac0dc930c967f29dc3168adc83db06940cf84470b9e1dc410c83830aea1cfc99e82150372085c18681ed158612cc25a839500520514579c33b0dde0322561c1ab09f11dc61c183390dd21dc4545c447267918c65458ac31a1218c46854ac38c3e186c6864a8b995a32a430c8caa94df189c3158d168ee30e0c97380df01d64bf49c382190ee231a41ca857494c72c2c30b8a8294532adc55f87c51585243e5828ab9077a2a4a1cac21107291dc601384bb0ee224261828268920706aca0147718aea085425d802704d11736316862512cd161e4b489f30c52279a2bacb9f1eb634345d08d0a87a70e0c18c846500b6344210cc38304320ce437591fd25ce039c0d5819f1f8e0f4625a945c872b085c68842bf9bc209760588e7c8457250c4998941129e253438a85330455086620f81bb0356067c0d2821901d6037c19a82bf07a6161c12e83d109220e5499e91211a850e5678481ab033e04ac0d2839523fa1dac8908db51c9a15d42db8e570a5a116c6fd80b51c5115d64a28afb1a221e0c1098fd91ca90f4e20f93e707a6443c99e43d1857e1ce40d5819f04320cd409580df01d606941c1841f0376161c12e85cd267a3fa48fe8fc720de12d425c84af097a350c6918d411a2216c42ba8a451a5a0f4487880b51a650f4669a841f04b22c941e8877124ca0b5a3b8c45b057a35243ca8d470d5b1e7c68345758b62348c39f805f1a7e04fc29084cf1a8e)) (q (ReplayFast.packedGroup 6 0x82c43285c508f501b63078383049a3f0c039806d00f207a40ec84790b5218ac4a680288b53251c0144479927a00a2225c62d160a15bc572432595d215bc58b422b8456298c581422b845629f43098a7e845718843168afe839f1cbc0e79386813b215c04e81a502a6173430782b5014e08641c1822b06721bb430386090ee23d42115c857034a054c2e6860f070608ac19d86ed0c1204cc01e92e48457054c30781ab025630ba101c0a710ae06940a983832626402c15a872b039e080c075860f03b23f0c036807908f20c92101c2b50536215c0d281530e560e0c989900b039e2de42e680eb0c1e108c02f81bb08f1073e30781e90b9a21942e286070ee23fda0a9c383039e1cac0a987f10eb1054e14d8363063241040e781ab20160e0c989809d034a215c14d8423044a04ac3cb8ffb09921bf437d87690ece301c489853d251a183424885a902a6178434d8c6d0ca9073e39c8219044a0a6c2118857034a0e0c0e791b1035624541018ab914ce2c1c5728b0315ea162c31b8734840724540d581a510ae0a6c211822504321ce42dc82031452112c486822b15f116e6386871915d1080e48a81ab122e04ac101444b963619b45754203922a18c404e81a50e7206ac0e7826b10ae0a6c21182b5044a029c10c838302320c8419d870908961e6c10185b90e8e2c6c336c66d15f61cd458b479b9d9a394475680bd00661e6c8834917813a0a6c053844b1df6245c6f580b71ca1245e14d844b034a1ce442b82b5044a029c48b85b90e8e2c5a48bc1a50e72215c14d82b5044a029c22585b90a861d1c57d44918b0a0434248491587060a6c1b183190e4a41043ac490f95422aac2b78aa2920b0ab433584c90d2d073e04e81a510ae0a6c21182b5044a029c10c890f039e06ac39c8a8f0e320acc2b78ac1163619b439a8917162d1cd62a187c50e69073e48b81cf15322a6c5448a970f760cc448287851529073e0e792a1178d243e0d28857056a029c10c890f1229245e95092fc922b3bac1c18915154a0b7c549490f834a215c15a82190706243c48ad2a1270d1c5632592fe8c6f1c3c38a8b168a4718cc98e409d8a460ad41c193130e5647cc04e87990ece41ea291c8570536108c15a8225014e086439c86370356069429191610b721d1c58b854315f51d1e8b0856f15fa2a8c57c87bb1df60bac57b45b995c62a845758aed0f7e3bec1758ae68a4706940d587390e8e2ad45308ae315d62bb43df858b2606245429185b88e8f06940d5874722c2245c58b8b1b15562bec33687c501423d0c9c48e84922f45842b78afd15462be405087bb20be3a12486c7d10f7e2c623a3ca6d0ade299230ac6ab05ca1852336cafb14da162c58d42b3956e0acc57d463786320a6c1b190408a17142c336462f8c6e18bc8b54637960618dc53e46318536108c10c8631097a06940a24631834a18c239ac747121a1cd2484cb3f15ad233e57c8af50c5a29ea318c2b504320a6c2119323209e4b9a192c3250c6113b627685710ae6334a276ccc70aee33da0dec33501be03ac18c8d11037a12e425d900909d9215e14d8423056a086442b814b25ce44840a58b470282051401184bd04d1215e14d814b08460ad4053821910ab4c8c2c6c12b245e163442a885702aa02dc6e048579b5a02d48848df690ab057c0ab8dab016a44246fa458d9dd6057c0ab8e0a88af33dc5a28d07199a340c673862d0b19106e5c2857717350ef625584af0b550a6e11280a704320e0c99e81ab033e06943748339067603ac991812b05350ad605382190706108499e81ab033e0694374833b01d604ac210933d0dd20cec9918339044a0a6e14788cf03db4f9c3a084911a8634ac05b8d7482a72c0472940ff8842084c99e40a7814e12c410c80ff003e242456d80a701fe0e0c037845b22c2111c258821916520c649c383390dd24cf402d8217053503fe05384b104320e0c15a81530dd203fc1db80eb043207b21dbc38301be2bca15acb29067107b622381ed26790ace1de8a9084571eec57e40a788b6029a0f6c2b7037e4b6413441dd80ba13949e540a7888e029c0d281dd25fa4c540f68adb0456081c0cf838306721bbc3748153270e037c075933d035604ac15990091c4230bc6348654856712442d48f3484570e0c0ee83390dd610943d887b309d22b0a103c84d0f9e1eec58a41ed833e0e0c0ee83390dd24c5497e938702a6069405382d90432253455f8a6b16222c0c58b8207082e2aa405081ed045607fc1ca82b50d522c2a115c0a7034a054c0ee92fd07064e1c5819315162e07b40cf8a6b0142086455f841705b2089458c86ab056507b64a6885510ae232c48b820508362c2c58c8395044907760ee845b22c208ac1db81a5014e06ac57c852f15e21d0439c82190706054c19a81ed08ad08ae0ee8739014e069422d916103560e0c0a9833503da2ba4571853715c21d04115445794ee081e06f80eb0606108410343b7814e06940ee81ab0a66150c577874107061ce405381a502a60cd40ee81ed0457037c0758219088e4cf40dc8a8b0051080e55a8abf0a862ada0f6c9412012250c299852f129a4eec4a241dd83ba070c0a980df01d6069405381ed05b2086439c83830456077c8d881e9040600a40d5819f088e29dc06f80eb0426081c112874127ce12446d04203926625041db870f16d6) (ReplayFast.packedGroup 6 0x37c199809d04960d9c105409d80be0fbc1f683eb035601bc95980a7013a0bb40f6406f8256145c18c838300be0f5c1f6819f088a04ac0368fe703be07c403781ab089e114c1f592ef045e0fbc13082291de23bec05385b70536023c6ff851302f633343a281bd0bc238aa14dcae315de14cc57c426180be0fb4095806d03564c141f7809c845f1d0480490d70052405484485068453017c1f581ab07da0fbc17680a6844b12642f542198f7a2c62105cc692012082a107c4250f65082e23484ad0aea17ba101c76f1f3907fe2758072828b383c0a88e0280db01b40a292b2837b38bc3bd8e2c828b017c1f5806d1dae0514077873103fe06f499e41ff888a017a0dec6f70a31051601e81bc80f30544705406d835601b427d406f8e4a017c1c1806e80db017c1c1806d0e4a01be229875880db01b402f83eb07da0fbc0d580a680db01bc0d5805f07d60fb41c1807925de01b404a4079833e017c1f583ed07ae07b403c8075208e07fc0a28141097a48620ffc12b00be11141f583d707060c6419e86e90dde3dac06481fe83db017c222819f089e0fac1f683d7070604cc07580df03fe089499e81ed011e34ca0ffc219037e084c130406f80be0fac1f683ef07060b640d5806f026603ac06f8333014e0bd416f82ed013a092c104898318d1029e6d380a704062ffa053c5770ae62f92037c05f00f201d4823805f07d64bbc0958079088a067c0d5822907da0f5c1f78383067a1ba4377820b16d601bc176809d814e083c2b9809c814f2e345cd8571150901be095806f00ea01e416c81ff1b4e03240a29089096a3d4c8618b25090a3cd4053822b0405082e10582df05da2d74539857316c108ae3e887bf182d082e6d3820b16b908a6229805e843306fc96c8266841f106c53d41ff9b4e07fc105c573040715c45f641ff96ba25c490741bd845e0f420dcc36721c505ee665857319b504360aa81511c1103fe2db85b11cad029e20d84570aee2f9466182ed011e2f12039c057015101b6075813280bf0e0c10c80a700be06ac0cf81a500da01cc07f92e7045e04ca07fc739041203ac06f93230b1a31a44a0894f0ade2512039c05f00da0e0c989900b03ce037c4818c6880db0e0c053805f043201b4039900b01d6037c0cf81a5264606ac1af83670b1a084ca01920e80e701b41c180a700e61c9497e87ed0676029c02f81b9034a1ce40cf8367043206f407f885480e706ac036821900e604340bd857118a505ee2bb806c821b01cc03685770219054e20b8398821b0c5c039806d0706029c02f835f08ba1ee40cf81ab03fe054c6818b9b13be2d14399870f06f6105c09b820301d6037c1ca8cfb0c424c7447988fb118e210c1a68851020a339c10583390386443c11494bd021a02d42c2817a84171bbc397852919ee11ac2fc420386f60e0c973833b03861cbc67b862d263e23ec4288229039f0184099415380da15c4039c06d0706029c02f835f08ba1ee40ff82190e72054c66d8c51171a0dec0e783bb17da46c4669862d263e23ec42888e719ae0bec11386e1038619d403992e6839f3bac17d8cd682a70e0c053805f06be06ac39c806d08ba1ee40cf821902a62e146658b3b189a105c09b83bf0ec240b4775886b05da23dc5f2931f236213b20a9c57300d901ce91782ac80db0e0c053805f06be11743dc81a504321ce4036807302a61ddc0e78ae914f21c2c98e88fb11ce2b9c17d8eeb0dc22a3c33c91b115c9073e1c180a700be0d7c0d281ab02a61ddc039806d08ba1ee410c86370ade1ddc1c18af915ee29ec29182fb11f63bac47382b323622bd433c86e082a701cc0368383014e017c1af81a5033e06ac22e82190e72054c58987eb15ce2c4455e8a6915ee2c54387858b0e69054e039806d0706029c02f835f034a067c0d5845d06ce086439c815304064c4c80587eb037203ac06f910f0922082c68880ff15422a745518aa9039e2ab2105c939128225444a281cf1299080e0ff8739129e2aac5758b17150a2bec109820f0c6e34442a182fb25ce070c94a415387060d7c0d2819f0356117439c82af1cb2054c1018a6d15d62c5c5428afb0142150c1718e6a840708440d2819f03560d7c1b3900b0fd60e541e98939128225444a2894d0922073e387873482a70e0c1af819f055e11743dc81a5035607fc1b3831902a64c4c3f5882f0d86016c248820305d6073a101c6ab0d522c3a0e7cf01077a491a0a9cb17150a2c341bd82e311c901ce0368383014e017c1af845d0f7206940cf81ab03fe0d9c10c87390e4a4bf43f687f10676070c0dc8073037a03fc02b94110e2a243c0a98ac116362a145898763082a18520a9c6c302a62b9c2b78af682a70bac0a98b0715b21aac73741538cf21c4c17585d515762c3c3b084150dbd01ce0dc8367042e06f2036c60f25fe01cc02f81a503561ce40a9806d2015054e467832508962a1404ec56f14f101ce1c1805f034a1cbc19d806d8256183c97f861b0b9a31141ca405f82a6183c97f81530c1e18c40d283b710ae0ad411280a7070601b404e84ab095a12c402f820b04561b1c1c186070be21bb4688833a80bf0e0c39c8219044a0a6c1b188570c620edc0d281530406029c036809d095a12bc25880730c1e108c15a81cf0456017c48441cf8706215c0d28153056a073a039c60f0632121c317850b0e5e))) (q (q (ReplayFast.packedGroup 6 0x34663282b5197e0de41028be111320c04214887910c223dc2e78c370e220c9c06580d1034e290c8108c9b0e5a14643f8874a81a3319415a8cbf113208145f08301085221e447b85cf186e19e4388837910c20c9c065843d10f6214c56f808f01a2326c39682830a7617a2141c675050519e630787f1235d181e1c6810729ba04ca2e7c2b5197e31941028be106022264214887910c210f443b8841106a23dc1c09387260a032c0b78adf011e05840818c9b0aee33041f18c4b026e2ce40d08a430fe2389a081cc6506f23b5c52181ad02060d84652443d838607a418a8c3688531fc41a04301879210f466042b5840a226463282b506022f842148cc107920e3c33f85cf193653e47e787b90c1e0d0465d887b11ce1b822e7cbe10852330433f85cf079232ec34c87d71e1a0d0443c887710c2238433c931b186e312c2bb83e115bd10a61c787ef1f190ad6a2d8ca6827b0ebc1e38c4b15be04f421482b4887b0eac1e08c3703d22f52180cfd3195d081644c8c651976181c65f84fb071e08143dc87d71f1a3302102c301198210f41a0887910c2081497f8c3710aa19e638b836f23f6239221ec38f07560f143928c36840b193465786790e26191c65a88cb10e608147ab8c1f038610f41a083ab078a4bf461b443d90ee238412c8c4b07661e12180c43d0ce21fbc61b8a431df63fac7f883710602191c6578869183e32d443c88cb0409181e65d889918ca0de43ee84fb0c0e21ac4348c3710f21c4447b8c5d0e9232bc307861903ca1c9c34991011969181e6328cbb0fba0de43a18cc10fea1c2c77d8301183e103c42b87ed10f232bc43088f703ca1d243078619196a1714106860710ca13948e185e90e5a1cbc64d8c37078a2422434c85710d21dc2484ce2711cb1b0c52188cf834e2b7a44ccc6505fa32ea435c3f918d921a6206843b07560eb41d98c3718da330242bc2e7081e10fa42acfcf1935210e0f092c0905f0e1c183845c8a3314fc280c5190a0232922b9c57315bd1fce20784388fe31f7465d434786860d1c21f9007263d1c9639281e106711fb61bc843f200e31723cdc2010ee3312c3b3c259183d016e02d84848ec30dfc1f5845c8e8f1cfc10a836a8e6b1b0410a86c68dcb199436045d98092046c03545d78bae1b942ec473381663bd227fc4b509fd1c662af815704f64fb42bf439584120e5238accfd19fe1f4c63c470381663ad237cc7410e7e11f236fcd051a0e1f4c63f46c381a20c9a084c10908623d8a355c68d0d2212fa354c21f16b519b69d680f68ccf11ac2fa92c71a2d195e1bf838703f118de25d8027083e108413442ab897612b4155862e8c6312b400d80988c5f186c34e462b8e521452311c7bd134d187e25d84ad0d39186e3c4878f20fd18562ae877b0cad17e60df82c922591756395833a8b43168494d422781ce4b9a100c20105c2089a2e6c167168116e62ae84d5095116a633284c918e91636451889123c215fa2c5c0bd19d915d6261877b27da32121f7cf9507dd150e1388eea8a4702d4775450ba9261a72125c2090495090e33983a1048513b626e8563097d12ae28292ba892f1d1465b449189923e62240c81d22e204ea02ec05d0c06120223dc03d092d11e62ae84c322521dec2d98457a3a6235220cc4990831112e32f86cb0912409220dcf8f224910568af82bb216d100624391b887df0a7433343d387a60bec17b8acc87a72a0417e8a7487a329c40318a08877f010c89b43bb86e61c44435886910c223dc43b8315263a087c21c43b787161d5a1d2c38b0fe653e21ccc42521850e5621693bc86f71c8c9a0434d88661fd41d28f10864b1c9498043178e4a0e1419e4117822e49b202fc10700bd0ad61f491bc8567313c806869c8537183c35187b90da21e7c8068cbb1a32187c3118d1d20522eb2147c5b5053506f622d90fe807f0acc6c98d6d0dfe1bc43828319037a34e401f8faf165a35646b48d770646146c3cc8783187a144c6c341bd80de349c01682b324be021c6b68d930dfe1bc40de8d770f3209fc0af80931022205c453828f1b16538c6b0855f1b0e32746cd80b108b643fc6a88d97068a22b46c1428f837a35dc0af806f1a4e00b4159925f1b2609fc0498817114e1e0c2ae857f0b62361a0dec2b324be021c6c9806f1a4e06f426e84db09be362c6c18d970cbe30646c341bd9ada113c0378d27051e362c2de82b502de06c40c581bc856b01bc693834f06ba04cc8ee81bc851f35b4227831b063e161414784f9056a12bc6b08167028d0ad66c3806f1a4e35b42d882b50eee4e8c45080b11102354440e94ae856b35b4227831b06321004201826b02de2e9c6ac428f8566364c37f86f106b20d3c2e087591b361ecc3c8828e81bf197c26c889880df35b4a328d6d00de534c6c9406f856a1a8c38186f10cea17bc06f806f1b1e1be436592c91a1217d46c140df8de235b424c8247280e13ec2e080de856b35b4a2c8d968567534c6b6429b8916531a147c77b0451098615d94f2845f1264915422983b60e94648420b89be4da20f6c041051d06f60588d5082f7131c83540eb82e2489a06fc6f1069e1d62053c3fd0369027622f91de812b21dc1a0406f949a363a036c6c50f61017e036805f07d60fb41c1806f054a02540758fe680df017c227806f00da1cbc1f583ef07060c64959813301d6) (ReplayFast.packedGroup 6 0x40e7ea85450a9e2faa079c5030a2903be2118421015903a61b880cd0e2e0f3c41940e787161d62072d1670b25034665f8c6506f203940748c3701a21fc465d91af11fe3fe417e88c30fe61dc2068ccbf01d230dc06880e518ca039c1f283fd1896330420687d303b20eec7ef40e781ca31940738cbe81d303440728c65197e0fdc07480e79976039c1a640e981a20fdc0728cbf18ca0de465d834d0fba21ac8f98b8114860be4074887911ee1d3c713813701e2326a074c37708722ce42069251189503460728cbf18ca0de40748cc10e161f4c0688c3719760d341ef8c4b081a03bc8f5874881df183c31986250c322e046578cb5070207a4397820d0b8a093415085e881a332fc0748cc115be03940688cbb18ca03bc59c841106ea0762077c1610fa61c2c1b08ca501e64a6429f80ee81e70de447a885f064e0334077c1a1148503a656f80e501a232fc632837919761f7407380e9193603bc61b8b31235e033447f8a431ff206848fa8b3881df1f741bc886b07f21ce45c08f1114860be42df834110f23c1c47b853f18ba3294657914506aa46c2074c0e70fba0de4387874911ea23fc42f8ff90d8630dc4358b8105f20d02073c62501ce1c9c65740e78c1e18cc3128619170232bc65a81e50d264402072c0d118ca32fc0728adf01ce33041d88c4b04b2307c1e18c3710d62e04170840f0ed60eac3f880e919761fb465740e5997e319406880e719820eac3f880e523e630dc1d68c4b04b21dac60f840f01d232bc65d82e90fd903a634990ce81cb32fc63283ab01a2039c66087f114860394625840d075a30dc395886b1702067459c810101d2032c0789003193503a619f81c303de32bc17b862d068e213a072c0e719821fc412c8c1f01d230dc43580e5170103a60738cc101d2389c94c8c9b0a7e1ca49cb8ca481d3103c1bc88ff1ff210fc1748cba81cf0eac1bc87d307960f141d98adf186e312c0d38a4301ca2e041c0884303c203c419c8c9b0dd6389c1d488fd1672200c07440e587560de40738caf0e5e07bc19f80f11936389c47f8ff901c903a6080811e81cf4c7c47f8ff906f2039612c8c1f081e0b8421f40d1997e31941bc80e9186e034447d885101ca0e0c0778be101e60eac8d88caf020633041e583b315be312c07393c5044e2e040e1862d04021d9a081c383075646c4657837923e621ac9898adf1702070c1d8862d0f3503ce0778be101d230dc0728ca701e647cc1fc8adf0e7215c464d40f381de2f8465f80e9186e319465387df19821fdc78883f70ae503be0728cbf01d230dc06888ff1ff2319465387df01e60f241e38cc123e62b7a072c0e51702329c6328a43197e153c0748c3701a223fc7fc88fd10061f7c1bc82f7087e0d247f940e5994e31945218cbf01d230dc06888ff1ff223f440187df070203940f08be101de03ce178834081df0de41d583c9078e040c6608adf16721cac080811f067503960748c370702329c6328a43197e153c06888ff1ff223f440187df06f203941d5833926261cc4660856f1935039621d83411176103c16c8121183e018412540d198ca329c3ef8379136a47c464d80d11486153c3a5874f0e161c343078cc1195e04f45c09305070207a406580e501e64c4c63483ab04a2093403082d9023a3fb41a040d198ca0de465387df23e2326c4da83831dae03bc0688b81263e32bc0ef81f1020e04cc09ed319197503a665f8ca718ca1f7c074813d03b303445c04095864e217c04a413d827a32fa074cc65194e23fc7fc8cbf01d21f7c1a08cbf06f203a447f8ff90fbe10ec207840d183e312c12c8be105e632ea074c7df06f20f041e183c5075a2f8456f8cc11896096460f80e911fe3fe442b40e9a61e47c494c8a43193614dc07487290a0104f6a818cba826714dc0998ca500fe014c48540d1913231944da820517c20ad465f837901a2329c3ef8281186e04f456f81b503620f1c1a0887911ee47c464d8ed701de07a40ec81e7195e1c343a587490a6e184c3038ca5196a29540c6901485031f7c1bc871107820d0443c886111ee3d5419391f10e9632bc0658c9b0a6e1cb4280413d856a32fc63280d1194e1f7c1028be1027a47cc0738cc10fee4c141e48caf1e2219fc1f0887d189504f615a8cbf18ca034465387df06f208145f08899148606cc2a787fb02060d04788887907f623dc98b8cc082070f2409e8cc081a30ad465f820517c2226463280d1195e040c0d3819d14862ce414083ab07820ebc1e48c37189633041c0876b0e561e6419d816323f10a06080841106f210dc43c8861106a3d5461b8381023e04dc8f78cc107f6175209bc54b19361cc428c411f819603c408f854b1935040e0818c65056a32fc1028be111322b7c1e3808f08520f1c0e1887b10a60a02081c2b5197e08145f0889918ca0a0c61b81030e621cac64d8cc10fa60f241a0887911ee389c5218577119d040e1418c3707020ad465f889918ca0ce419e83ab019605bc56f813718960f8c66087d3068221e441a810302c315dc64d4137840a2f841418c3707020ce419e816f15be023c06583ab056a32fc0688caf0e1a31941bc8899081a10dc43c887711ee20d4420810302c2326c09b8b390342290c2a5943d023a183c3098061196a0834128428381a232bc63282b5197e08145f0889907823d5442f88770851)) (q (ReplayFast.packedGroup 6 0x4cac1b880f1096632021b8c46508d218146c28d9106e236621e4c02700363fbc7f881f2878318844b343b581e20c5425d84ad096611941da8205076652321ddc4bb095a404c3ab87210d2d0ed6256916c87671d9480240f1862a024425d84b301e20ec66c883b124ca36621d8c4651b0a1cfc1b8c5f50da227b2078c2d901e10c5616c8091062a0dc4078c03f01e10dc625d84ad05421a7439d873d06e20d244fd89f30f8e269a1b8c3dd06e10ebe0488ffb25fa1d941a44375897612b4233869b06ea1d9480c433f867e27dc4f987d3134d0ea601084b3060602aa1cac39513ba277c3e789da8733253c4a587cf12990e561ca89f70fb627fa1cac7d50fa227ca1c0c9af13661f544d84377867a252a1b0c34913f61f1c4f9431581220d84a69831486c3006c7cb80211efe12ec256913b0e761cf469e8d291ad635e413c837506c21a4c05891cf24d235521bac97912e61f0c4ba43718976009c145826686930d243e587dd14050c56145831486c312ec25684b30d2e0dc44fd89f70f760d844f94371897612b434b84b306e21f3c3de836114050dc625d84ad0d2e12cc50287c313fe0d8632591b8869b0d343e587d714090d364fd87c113ed0d264d687c313510d1e0348930867f0cfc4d587cf13510cfe3ee87d713fd0cf619e87cf0fae25340d489a8867b253c4ff81a90fba26aa19dd1e721b219248074327898a4e942bf431f82aa3ae218ac4bb095a009c233869b0d3a478c80c430ba6561d9495d430184f23c42176c4bb095a18ba16ec07b18890b5630c861d12d10ad63198964850701ec050819f12a90a064f289630c66279a0e6c4ad003602641f88096801b00340e640f1897612b4150862e8123500c04885bd050211942d7802109663c8c6f38e451e5a3cd42ae83cd02ee02a407842818b7a024400d80210966119483b8a4b033a02a47918de71e5a3cd476385891d0503c60588e828123119c2328091280616f42928f2d056a0a0428b85151c96395c14180f10e5214840b781a9131a275478883c5133d0ad62338465280616f429280911e46391479a922f0a423aac28989b6821b26ec08689c2850348bc28b410d88ce11942a7853712524a344db4091895a12cc27c8f2d08ca3c8c04884690036119c01081a70b7a01f403d85251e6a12647da901d0a423cec4e889d30c322732048c281011a12e425684b3004a500c5ed84f709320a0c0868517012206840a1815b1d1d024623384650a4a11a400d802100f63ed480e80911e5a0ad44e98535125d0ad6299854b1255024604689c1138626f404780910c322cba141c01b08ce009414142818036119c0128281050704ac96742818a2e250479685131d5509760588de68497056496942278cd60e7c14a82d504cd080e0b3887e83d30e7c14a921a83b31994a30413d89920a7434e413781f24fc407a40c789920102057c31f018e4aea015c0af0d261a34919802b0f1a005434884db122604dc242873f190102be2f081d9007a126a020c5c1250900ae02085e1005638fc057802b007a17846f040af8056010c00d80150bc21a343488777015e3a9479d813d0bc200f415f413d898a138405491cb097e05dc0bf8f2f0ab63b0483a922d225502be02181eb0bc2056c431940d016e3a52015c02b027a080c11380af007a178434884f909c2137c26d92c70496097405881e884bb07c473b424b9bbe37949be8dda844f1a44923420380821a4c91982271a7a080a113c5e1027a02bc0208e3d044e137c26d92c71c864df471c422780561a4427c413d808204f4722420380361a343488202827b00ac01e86911bce02c427c84e11d0500ae39386930d221a340ec9233044e1cfc02181eb003613bc25f920d0f2a4aec2b49377005604f40f3c15b203d00ae0f587270d22006c0ec84ef241a1e543499377027a07ac393869100360764277920d0f2a1a4c34685e12466089c9bb8fab097e1cfc95d85690ab616bc021803d00561ddc0f384c50afe2294455882d1036024c1258de71b9e1d1436e82ed1751092e05b8e930b163ad2113c1d9007a006c00a85e10d1a1a4427784bf026e121424d41d989f617040f581d90bba178434686911ede50bc489860518ea1dd2102c73510ca1b02101c4ed09ba483495d41d9807a01042f086911c7e13dc27082be82c305840ec8c010f862ff20f8c0b11bb507a673d8e8326fa3a020ecc7c90fb6305a0b0cc0f18261f145fd40af8d2648cc3b2873d03e2010c01e81eb0082006c00a85e10d1a1a4434992bb09da0584a2f856903b2430c1cc8431085e02bc1858eaf03d236f4100c0b31b9d07a612e8c2504462d6a09ec03d008217847228e3f1b5e04f471141e7807a17847968ddd1e4e3bc409ec6dd027907663c687eb02ea2d1c7b083b506260f4c775416188823f620a9c35f0c12403a09ec7890d1a1a4c0f5822316a607c42ee85e103861a44393923302a60fd45b982dd027a2d7c21781d882a70eac5b1801b150205845b983dd076e2da45d4831510ba219c0a98bad084a07660ec91e682a71d8c3e28153172e068c58e41d980361cf43d8820323c905865a9843305ba0ffc5af8427027a1ec435d91e70ac63f8a09ecbad0eaa2c9a09bc7410ed212aa099c0fb0cda4bf2090c5ed053a179a08fc053042e182208ec38d0729041e3b2871f0fce1e4a03cc15b00f1) (q (ReplayFast.packedGroup 6 0x192c4d94373896610021b0c33f0c9626c21a4c12309760d1e256869686870d1c4d9430b85ee0412091c06d01e202440918d911b1e3bd430d84351e15048e078809102460c2c18c872b06860d2483f876508660d821a4cd6f086a35e21a1c4bb004e0cf61fc83e304cd0c2e08280f106160cf4a6d861a867b0bdc6b7430b820a03c4185810504360aac09180f1012210d4086ced108ce3bc42db833d0c56006c233802508ca03ec07e928d034e2774086853313950cf67788517067a3a4a091c105043603c4048801b08ce009439d871f1f1a4584817834f0556186c28a80fb024610d47788e931da20cf628983231315048e38f84670a2a1cec78381231dd6144c17c89c086170bdc77542ab804e006c2f081f882473a646ac861a820b0e9c082871f0e760cf400d8467004a3e348b0902f069e0e3c490861b12ae0dcc28a895912ba03ec1d680cf1d31041619e83a702460aac0368675012212ec256846908ce11941a1830b1ebe10bc34d865523ce0964435858506920de43ef87dd13b63d942cc895513a2041444d862b13810d2623389e713e627bc4cb89910fc2170c1b783ad0e3627742e988c5100a4c84065834913860d2e394851a8693033c361892f034e2532185c091067a0c2c1b04343867a0c2c0488361074e1a4c15585df097611a401384671fc6099a19ec3a706160aac04884bb095a119c4ad8343067a104439e87650d3648cc80c43438616256c1d38091134e0d0c1fd834886870c2c1d3895b10d6262434989a30e36269c091806d0cea024423484651ebe10bc4d28fdb23ce170c35185d3117e231c2fb834306960ec41fd89a88763161423387db134216644cf889b0c5626721d3c3a705560244185840d067d0e9e18583c10121048e185812312b6024425d802704d20ec41d3837312ce1f744b443a7812225ac3eb896682470aac25d802704d20ec4091840d06e71daca474123876212ec01382691fb20c2c155806d012211a42338123135210447b088071fc60e9c2c283e5134e2f5439487db131226744d083731eca16644a9927f133d10461a489a682470aac185841101220d841d884bb004e09a47ec806d01e20244234846709663d844038fe3074e161436283e50c922f543948423131e27cc4d889c10fbe151c4ed91ff1eca1664479895513a23f74091442389721f743f082e9132227747758ed11eca0c8c88b8e9288230ec425d802704d20244259897d0822261c7b083a713061b143ee8647130910463e58982881b12ec256864d0d2d0fee1c78f8c87773a5c71143718162373a185c0f10976009c185838706e20eec14a861e87cb12ec25684b30d8a190c34b43bb86160e1c07884bb004e18dc22e83dd07e6099a19ec4bb095a193434d430b867a25b4185809112ce1f0c9888968867b0cf418580f10e7a109422e861b07e648ca19ec30b01220d441c5896912ce1f0c3ed896d12c216f48f3430b812225ac25d84ad12ce1a5c3e787d512d251cc4b042ab81220aac18583e508660e2c1c383bb067a25aa1f2c091067e0fec1e0c96712b61f5c4b5430b85560c2c03680f11dea363c6c880910976006c25980250c363c2c21a83bb0daa3ce436087651ff644d41f2895b131226741c683c112490f9600d8025070e0e244ab895d12420f0607d90168777259c1c389a685570aac048806d01e23bd46c78d910c363c2c21a90130776269c4d486d506921f6c79c876513420bb43d991350b3226747938533133d0eee07883b38976009c1b8d3d906e21172155c09107760e5419f863700da03c477a8d8f1b220084259845d03460aac054950d1c7d0ec625d8027052a098a1b8c41f04d10c2e2348465203a18241a9830b12d602444b383bb067b1f3c4b4430b8be601b40788ef51b1e3644048861b06163c2c21a82b4861711a4232873f0c12186c171c3531f750ad62348465134a40744ad41e58b321492036c60f097612b463a80f10122079436e8d6d0c1e0ec4036846908ca0ad419f83490c360ecc171901d0b0e0c2c4d142e393de18944f042b58c1e03c404881e50dba1b4477c82ed076201b4234846505c60d4c1c38609056a27ba176c4bb08d212cc232815285c703c46b680910972006c012845d254e186c1768e23072a1d841ec83f1067a06ac0a380f503cd0796048860f076201b407884690036008423289ed203a18244b3835b06a60d7c10a83bb1306161c18589a708ba186c1ca81ab00f624b417180631b9d01b6206841107ca024430783b1081a104416a85f301e212ec259806d0dba18646b683711352279c80786c5070e117410482ed03ca0932036c0910c1e0ec4206841105aa17cc07889e513e6269c3a2838700da361c1e0406d812212ec25684b30d3a27dc0f287bb270a09344fd835f041201b21d8c4bb09660ec21e0c693265612b4259861b19010b5616a83c113e5104630783bb07f60e2c4d3861d12b5103630784bb095a31d4206440f8c22185c4b3440d86160f96309861113e50c2e21980f101220f9418543fb871e0eea185c60f08ce27cc19f89e70dba0d243498d6d1ade0c2a1f2c4330c1e024423387430fba1d143e3833f13ca27ec349873d0eca4cac6c392ba87bf033c74843cf81320ed65588e311c4609b470c437188ca3be42fa8eee862b119478285f51e1d03c616c803f095a024418a83b50516) (ReplayFast.packedGroup 6 0x404048410581d2253404c893b012219c44a781018fae252a074c099127602443ee894a813303a4a0181a9013201a4048879710da253a074c0992806068c0d480250972050c0748425095a006c04b81ab020211741bf80f500d90406a0181a9004a12e40d18143013203a47b084bb004e09a4a0181a9004a12e40d18143013203a47b084bb004e0c0c13340e9813201a43cb94030352009425c81a3028612b400d809703560264034809110da27dc4a78a05168e1f0c07b83a513fd0266034809109720094227810501320fac1f883d907e6051c08081cd01d206ac074806d129e0e6449b891f1fc20e9436d8941019e3a9a074c06d129e1f544a24099895a12cc08680e90036119c012809901fa18ac08040998976009c9bf80e90c620414227809900d20244203810712ee1f543de897112f216f44034107a71e101c1d081070db619f47118e9302b6253a083c0270036365477b8e4120fe09bc77085e303f503a625d802701d1041625d8027020e048c0748104824712b4259810d835213e2082c9030036009407a84bb004e4dfc3188407073e0412083c4b9004a0fac1f883d907e6051c08081cd020b01b44a541018122006c01280f501fa06ac1bd839481cf1084a354099813212ec013810126fe12ec080802701320f6c0488fb9072a12e401280e70346050a078c59d100d039e0488fb907320e5404c801b004a039c08283d701e1041608084bb004e099a080cfb90132024425c801b004a0fac1f883d907e6051c1ca839901ce03c60d580f481cf073403640998976009c0788099163e0c1c1314099812201a404c940302023cdc36680e71e71040604880690132500c36b86d11e7a039e256801b004211940d5807b28a50266078806901320c1c1818107020204140738f0d218e27da083c0f105120262082c0f101320c0c183806901220404073877f13ed04060828e3e81cf12ec23484b308ca04044f686050d8e1d9408387930e4e039a082c0f101320c0c4c183a9060e006c0108e7d05060afa04cc0f100d212ec2568469004e006c232809912e643441318605060a27b40808f371e1609fc71f40f180d20b2c082810d01e225ca086c06905960244086877f0f2e27da086c069059611a423282e30c1227b47858101062a0bb4417410580d20244256801b01324ac443689f68203103c16a89e50e420eda078ce011c463bdc13f8eea81cf161c140406d83ce0512034c06d01ce01a4082821b095a006c010853d1ede06ac16e406d81ce01a40868105043601b400d802101e239f405980b51c7e37848c881a500f503c601094ef01ce01a40868105043601b4078801b0042048c080910527b22ef41c4807b1bc1048e091806d01ce363c6c884bb004e00842598259038a186c7bd9492838b096430f412380d2108403680e71b1e364407884bb095a0b5c171861b052a1a72080c4bb004e0a5413340e987ae099a073c069097612b409186970bbe039c25d84ad02461a5c2ef85e100d2043408282ab01220e54074833903560712074c4bb095a1a741f883eb01220e5400d8467004a06ac0d180f50a360bec4f989f7131e24b44a589551382152c08080e8855701a41c4837f089a07160488395097212b400d80250352068c0a180f5012e2d1c1bb4123820a086c0788091095a006c091834705de07141ab834f0c360f3c1ba41c580d24c54086810501e20bec4b9898f05b607144c18d691ad60aaa177c123020a086c1a3810d05f601a41c5873b262a043408280f112e6263c16d81c5130635a4155c61b27b1048e034931101e201a41f982e3020a086c349806d0cea024423484b308ca1954091860d238610849ec876106da0e241a482ab13d627943e189e68557119c0e4871b0bae2314460880511ea0ca406582ab06960bba1a4c98f13221f0c4ca42ef938627043e189c68557033c289874d125d048e082821b0d2601a41f9810d01e211a400d802508ca10943b28f5f0ec211741558389226a03ec17782e513ca263c496812313810bbe00d802501f626044bd892312fe048e0e483de80d301a414a810d02460bbc0824347804e006c9a1406982460414086806905df25bc17789a680d301a41a4834725fa0dce19f8090868f01a40f784bb068e0d26034810d024604140368675012211a423286931346269c17286d5069225f40e185d7117e231c39b89a51ebe0de2034c297021a048c082821b012212e42568027003626240348693134607e44d381c905ca1b5470c897d1dc6096483080b31cc901a625d84ad0d2e048c082821b012211a400d802108ca0cfc390927526820c2c325892506c202040348dda8693024497e83af067d043625d84ad06921a5c1a480f11ade35b4091810504360244013801b0c3604344d189a706e63b440fc8ffb0eca0de68b0841086e7070c0e483af131104360788d6d1ade186c775834901220ecc013801b07160dfc32b810c869303c46b78d6d00da3bd425d802708ce40641a4869323c50d261b9834886c326ac048846708ca0cfc4d3863f0faa1ef44d289a1135a11b40f2899e86930244091806d01e23bd4185836106920e021b0c0f100da3bd4048864b072a0d26082821b01e212b400d80210966068c0d581a9015201ec04b83ba8617266c325833e824701b407880910866048c1858ef506920dcc1b0833f0fae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55478488751d310f962af93e287c3005c944439b8cd20e6a1efc66b052a4aba1edc77b22c90f5e22780c487ab480c46c43cf9d223acc8e88edc8797487c86b43c982ee4372177c2a124810b1e16382ef11910f160bb85cc878705fc2e643c1a8fe0daa1dfc15f29090eee0ae8e3083ef014416b41e983d207da1dbcdcb0ba2378a1d9c64f11b10ec633782bd11dd0ebe0dd830487530a5c3358f8b0a150e9e0b2905884db09c41368f0c874b4fa492e43a18be64cb21cdc56506290e6611c93b50b8d0e56405882b01ad0e0629089c886f704440a443799cca4694768437789d2499c595437585a2098a1b9c26d06461dfc1ea436d811647121b0c29908a10d36194856c8037006c355434b8036181a089c01b02250d2600d949680bf006c02f41178036045a1a3c01b18d10d0e00d8c46867f006c1df40e18036038219cc01b20f90cc600d903c8653006c9064321803646d218ac01b097d00a600d802884cb0e6c16682648617435c81141d180221294a5981d0860f0f142bf413f852604fa182c66b0a150bce3bf8a5685df1cfca1c42ed884a1fac8f342e38ef61f8a0fec15f03f90b76377856c85b7058c99142d5905a4ec215fc7830e3103765118ef081af037400280d6842f006c108821700510ad600d90c314b21eca155c45f0aba4392141c48916b10a068b9925284d317cca73421b898e4c9a0fdc2631fae45da0fcc1e91da207de13a8ed483d309ec2a141e586ae0d8c22e41d79e1a1b2470f8e2483a7018424d41cd884e44120e5c72f0bd9006e00d85c1280507263c18e30820300dc08041c78cd607a2084c38d021107162618614828f119c276414585424bea099c4c31909048e3e58408813300cc04c410d8a0a168202ec4e500b9041e14a947c820b1394a24410184f2074a078c03327fd03a6a3390c8819f13140eb40cd8b924a5a04cc27f2849024626190c080d3117c9e74027a9aa4152012c41f06fe0f5c22e402188624cc200dc0910036009c1a680270036026404889ad0c4626aa00dc0f10132009400d89ab01d200840a58069012211a4233886d08063f8c39185771339009607480690209006e0748021012203341bd801b0fae15dc4e0401b8042052c00d80f1004a03a4066837b01fa27142b889df019e0402066c10d0042052c078801b004a03d403480910fae041c753898f019a24b2083c0210796041c863410d8042052c078801b004a03d404c8931132603341e18e990806201c9a4810081e34584074c0990122009c19f40cf897200940a380f10285009e067806901d2009c3cb40cf819e00840a5801b004a03f439484670a29041e010814b0972009408081472692201a067c021029612b400d80cf00d21e5c010814b097200949094101829612b400d80ce81d31cac3b583e30f25009e25d802707f2099a067c09700d902061918f06804303a401084bb0132020406789aa810302640348091020202042f589a30ef63cdc4d386110c520ad2040c09100d204040e2812310da02640838081134604344ad81c9038e04ca086c6470ca2269c4d2899b0faa1ef423689a1135a04344cf413392de0fdc4c4410181221ddc04c833f012201a4091886d0eee02644d387d50f7a26844d6810d133e458404c89a700d2009c00d810105960a641e481fa82030244013801b02020c2c4cd865103f10406013801b06c211b40fc864713490086074809100d20084436810107ee041c146809100d2071409187d90fae1ddc234846501020d344ed89e5131e04344e881c912ce3ed40a289b1203a04ca0e2c77b1dc105167da8647136204ce23689ec824711943bd8f1e821b119c23281e4820302443eb8069021a041c040897313ca051433f8101131d043604887770132043419f80270036072a086c09100d221b425d80270036041c7f8812303f5041e048877701320cfa010c4bb004203a4067c0690f2e0ff401383e904cd0086010809906e500860748107021a008406783f725f9033e010899306de07341c7875900d202044f4801b004a1c8c4e281f71262071409980cf1d4e174475286511d4215244d941f78e4627141c7846708ca1d749468fb50c8e27544d989f10a6211b478c41cd932601a404089e90e360244233846512d6072477081cd07220dec4e2875d251a3b6c4ea85310a2626cc194864510ba27dc4f888c70d9a1cda0e6c467038a1c8c28a41c59262006c01289c502660f7a040c46903890086034809108d2006c2338021039a07bc7f88721132625ac2f3864b069a27dc7f182f913320eb49a083430102375414c8dce839b009c00d802522c2264c0fc838f039a277ca7c8fb5138a26cc0d3893101f6033c2a48ea0839b02443f089f6821b041c0348027003625dc08681cd13d207ec0fb8fef047627dc179867b1ded0736013801b1fe2072e8b081f2821b03a40348469028a04340e2c7210bdd051625d802725fa048e1f08266821b041c4f4897700d2264c0e58ee10cf627da083c0e900d212ec01387970e3e1e443b583fd04cd040677081cb12e503a604c8069012224ec074894d02021f643e6894f12a2041638f87650f210406074894d0202458449b4101928a03a44a68099127601a400d8467004a0c841b78105123e03d4080894f0f2e1c7c1d5851b0f221fa44a0876b12a21c74810893906622172080c0991276) (ReplayFast.packedGroup 6 0x5641918279006a040400680db0c2e002a32dc44f050e196a2f8c5f1230a452a3a4c567062911de23b91308c7f18fc8ba44e58bfa13940db92630a4d13a627487488ee305fc16d915b02c60e8c25a93ea8ecf17cc46f474b912e1d2a3b1c23311b11d5e044865f22ce49223a7c299237e4af23a6d3f514ee47f4184474b8aba4fdc8d147498f4a1b023a1c64906250b0e16192068ac7116c2bb40238046158a39fd2011b95103e20790e08cf309fc33c4739817a05e409c883f2491034e05e80370646053c474883d105a036c2a480d2805f00c40178e908e6f088433946198c321ef43e18c148e6343dc9a890788e37394c7038e1d1c9a046c0b64673817a053c1918a5c80f301e474443ff889e1aaa1cfc167089e0a1c1cf865b07fe1cac3c886730e351ade05086b68e5f19aca4646e78f3a428234fd4331c1910b614c93d287bf397c0a88e5a86c73f7c3c087790dcd089e9008e64838339f448e8e828047536c14a866b07be0e7c1338023037e070416b936506c60d442168227282612bc3c794a10d3d1c9628986de894b1dfc2524723817a3b3c8d488e881231e0c40c88170b5a229ca6b80908a0f246c1d185068e3b00f49df807a8e3748648b144578f06115c0484719a30603cc07b400784ea0c8c10f85d1000d1c5e3358295231d1c5615886ba8e272e648b08fb71f564a1a388c7450ba23432387c5d122511c363cb8cfe8e17148467746df82b61dec88380f1102e129ca2246dd82de1e5a361c6db191111fe226844506d50be623f92cd05f115063c1845f0abe0db43ff88831142150235dc48916451aae0c18167036119ee095867a8d4f157c45646998cde4a047a84693806a09bc049446f88de1a9c2c7469182ee3372346c15f15b90c7e0af831e8cff209492d467d84fa2e9a33dc16f036919e601994228ce31b2c955466d85a222f47b08f508ccf4e6c6c2464f84e209dc70c464d899e224c40e43a18742163a323c1bb0225000600088a08c5f1b6431741af82c606ba321c3f5028118fe1a982d68c6f087c2e888208c63469c0ea443f887e162a15fc5d1057d18be2e892768c5b197ca67462980d2220c8c446258a263322311c55d098616c43c185788c43162c8ce923082030564080461f9e5e174476e4007a7ca212c003454187ca15042c0461d81b6186e8ce85808ba713142e9461998221eec60745a18b422f2463e4615989e1ebc3b783148c27228c48c461190224b4a306c76b2009071e14a866b038e3d72303c15d1c05174e01a8279291113b626c817924924bc405141c782ce13b40e341038206174a2fbcc0f0f8e2f32114d501045217dc3ef87cd1a3917de114950119161f1464345e998c232dc3e38cba8a2b2c4428a8acc8bcf19ac148869c8bc732dc65d87bb197117860e68c488b3712d42cd41e985b207a21d7c291075d07f626181fc8a130c6c28445d79f56175a2d0c7d70b410efe26283be87cb130c1f245d9891617620dcc35b03710dbe35186668537161414d42bf89860afa04ac36f0129177e3dc886c8bb300bc2ec40df8112037a0dcc3650371081e3a18206864b069c04141978226065a071c3e101c60c922eec6ed0df61e52284c7730a121c1a2ebcfef1f6e07d22eac4d717ed174e510949117c90b963ea82e48b9f02c46f045cd9a0233fc3e08c788b930ca48024017802e4eca2e3ca9b152e1f1454842f98a0e00a2174ca0b15922b3a172c7db0fc23232170c2e5159a2a041708aa685cb0be417482e514e90be653982f9153d170e38a85c31a061f7463e45c38fae1f543e78c7a8b431ef43ea8c7e886306bc5fc81b4866f2ffc5fe87d317950bd621882b485d71b7c19b8d030f8231ea16fc2eb05ea0bc416f8c1a85d70bac5db82e717990bae17e82eb17651676218842d0d8d10f63d285bf0ff508a6a808fcd19fa1f1c63c41db887a076c3198efe83b72c443148b028247076c1148a1b02461f3c64744cd899a2f0a2c3c58716e1164e785815d1d49162621891e68b0f2e6c3e08b9c8aef05dc8494573806a144c08045018a020daa139c5631cc609cc7304571830e0ef2006c32302b200322b1c2790ac515be86b84508ac709bc7754449858a1e9c2248ba28a8f010c199816f024a3392223c2c5088e0c3a2a1c15f02aa397229dd38508461ecc1024511a06206ca287c15d09550b56288850f11290406191824b02020b5440a4537a39a15ea28dc15711d114661948ffa8a2b1f1c58a450b86ea140e16888bd20c63d84838400d801a036a093c03d0256409c0b192b50302049a25fd2ad097d140601d947889db15aca3a44bf899a0a5c1d4816501350ea626683a88617091c7c0808521b2519c09481311ed6518c18544bb9ed602121bac66520c60a5400f83748973055464f4117822e14aa259c17f05b512b60c687ac89572fcc76744a58b6e4e8a236c17708d3133c29085b126b5119e26794a288cb4e1461a856d0dde17b2061c0c3018215b2228c0c100510b7616e8794887f4634897443d950229f43128a8288771ca421cc3290f2910de28480c8885300740a04425872e38ea211c35f10ca403a20fc27f04ee3baa208c1551b85103e22781bb05764d2ca268b91293e08dc25b9146881b06c408e81b4881306c40da811d061d101e11c904488030ccc0b7926087f7085c30643f7a3a23b021f5c15f02b6)) (q (ReplayFast.packedGroup 6 0x38f46d786a31c8a38fc36887450f3e088414582b31a3a3edc5d6406b806209ec035816d0aa615741a043b3851e39120b6c5c128223e7c14583b3229101ae13d879309924db424d8e3f29ee50448dc8e3d00d605b425b86d10e8a31d465b427ba6da52040959495061a38fc71e855d0b6209ec722879f1c720f0626c87c10a42531213dc5b10aba170488c817716b238e20b6c5b10aba392c1e68a3f02ee445c70941698e8a18ea035d36d09b236c46da87c10aba16c42908a3f16b2221c6d581771166445c2c784b50f3e3e7c2e08db8806338640b683c1006201ac720803109b21a8c261865f0aaa121ca088e3f147250bc2d78e3d1c8a1b343cf877b0a621a1c135827b1c6205bc0b486bf1c1e27e430b45318aba234446a8897114e163c29881c48aab38fc249941107af1a8c71e94c31c8901ae30785eb1c821e1430792730d9636bc11080df1c7a39142d885c119e500c68e885bd147238fc2f58e410f0a130c93986cb1b5e011c018822113c633cc2aa880b119a18f403540df8d961d1406f43c1878236bc71c8e410112130c32f87ea87831e4c8e885bd09ba0f5c71f8bdb1c72415c25884af0982117c2ac88830a3a48e4157851f0b4e16940c3818d04660c4422784551ec20f022acce410aab136432f836d1c1d147640f888315650f5e30783d5893648aa0b6ce192902525418683d51c7e38f471c85b10aba2d640b6817707ad0f56a4a812b290238642de94871c7238fc0b6c7c11106390446985d10d960f5206fc51d0d0102e670c80df0ac60e5c28b816d01724d9c71f40b98aa6157405c83419c8a36bc1478e38817316c4264867505b21ee42e0845b1f3e319c66484b70dc205144758ff9104e0d0405c8e0302360c8c52392e71871154e9b68e3c82db145c1cb84c926da38643c2816d09b63e7c2d785c11c7a154c02380310442155408d8e028aab01ac406889f0ab21d1472245538d4636e41cac6d10f3e185466c416da6da183c2d5855d0b6205b41ca85131c0a38241478da8872b183c3e3926f072a36c47028e4b0062088408d874500d6156444f880c872b1f0429088871116227c40785530e8a36e470482210bb105b62d8855d0c1e1f1c26485c108b63e7c25b8145072a144c7028da916b215dc0b643958b62157430787c724de15546d88e051c6600c4110811b02ba0c8c1ca806a8aab1f042908b59110e05dc44f8555036516ae6da871b1c8d158e06f84c926da0e5c28b85630bb638fa2b1d36b0d46183c1868e3d0b62158c72286d10f3e332464b8cd909de18522b1c5c10b621574307830d1c0638e4344856316b1037e16c803f0d661f9c71f80df092628e47ca94112456130472085af0a2e0e5c044865f1c7a3914366877b137e16e206fce410a2e0e5c04484c30cbe037c6d787ef0b561b342db877b137e16e471e47ef8b7a39143f6c6cd0b6e332206fc65f24de02246d780df1c72130c3f5cc191c79037e22d85c1284213745ed9419095e48ec11987630622044471c80df1c0504460c19235022241ca06fcd371a76197c26184d9011201b4707854101bd16ae7258c191cad15f622f857c86f748d41bd85aa8fcf38fc24c8247045e13eca1780850f460c940d581a12222050c038936b1c7238f47018bf11c1d1ace70c83970a2e390430785eb0ba21b2c66746898f82160e2908a408afb1dec2dc449da6aa1042231c4c50d65074632f803109b202242e886cb04421a240e891b288c33e8c1b144178cd60a2c896918522250d8e2c1849d0af9037e32f84c30a2613642c5855f105220b441880df21d64374452846308c2105c1b185808fc3441c31cc6d10e8a18e2398cef50e623bda3eec6d10e211f6e7f7933701f11f5e0588dbe8fa702c46e54679898e19e2398c27d0ba2086c4688eef11021f02225c44b04fa3a9a225ce9f1d4e131c2e8804b08951c8e13f92f881a73ad43918ed11d26034c77946f5847600f49b8937b09323dfc9ae84fb00a216ec074946f0ea24d02210cdb51b6e1a8c15985d70ef236e2186c7f91c71017e16c806f047200f414281bb0e6241e4189830d0dea0dfc02f842122451f263c28e3e86f710ac1bd47c78f8e36c42478e488f8f122c2448db6863b0c747ac47c189124b7a280c1bb050a4ebc3a682b9056e14023a6c1bb050a1d323ddc16521a91eb68c88499048e0c9427d47a789b6124c7bb479b9c761e4e6d7848b1c711c8e7788ef31d263ad493e87231ddd1e2e05a8e22829f02f40a78bef231a23a23c0ce450f02388a3c4c11b0e6d1e1671d848f1b5d1e0621a8e308ef31b44876461789b216d430b42f98996136c01c8053092a434c17c477589964daa35bc4890096432c44388b31112238c2fa84d90da21e7c35b94ac8e2b390471d87151bf11dce24d84fa8eaf02cc779440988b62364a1084088cff3bac3bf8efa8c2f15843ab4159889e091c0ac44bb8a2e331a24fc179228108c61188310888704cc78843d5839238c413d849e8797057476f8ec1006e0b56191855f017a187206dc2d900de00ec06d424b9c2e38520decf2100963a020acc443287e12ea080c2d51221036e22780c502de04ac0c68101108d002e289800a814f113c0de843d014e1e2c5c940a781b6113c0de85bf014d040600e83ca81b7116c3d285bf07a9003615781770cfd002e1258815105a204444088191092) (ReplayFast.packedGroup 6 0x1964a4a851f1d2617545d380231d6905b62d884d90a4205b43e043419de63b443988ef7292a09f45d38e9285df0bbc1a0822f07810d06177800b045e0c920c3d41f1d6901e628b8c2101422cec0c3818d0306433403c808303322b8a177c2ef06820f060598e9a868302cc1a0949526da0f020b4c30d1c7e38e4722821f0f8217d40b443c19c720dbe38a8e3e86834db428b8397056238642f58e3f0e2a390471c9273092a308c03892ea85df002c177832586e2388a177ce2326da3b443988279892a48aa0b6c55d1106221c40988b308c6163c775879d0f3e3bec2e0878d280103360e2858f0a661f8a018c51f0ecd00362af858b233a15e2005c2d9007e00c4005800d019903c6038936a819b0b6401f80cd0bb603c43e98553016216c42ae93670992131426c80891a52376c22f852102da379c3cf85d30b1e375445782a1093a1632088c5c1223103c62ed93670fa6154c0588dbf1a52376c5d38bf104f2370c0e38dd4819b03c408887d30aa602c42d884c509b21a8c6f1827d0466376c7ca8a39092612bc2e080cd1bce445c3cf86cd288e2eec2988cba8467197c2ae84d90112012c45682ab11a2121ca2394111bcd044607887d30aa602c46f1867d1b7d03c6262948109324c24a0b8247010a1e8c69884fb285e09ac19281a10b5e050c0f380931032205c2d688a701e215745d3857f1d4e1dec75540f1a9823cc205cce91174e3b72006c00b0b7a08bc51c80b923a21f4c0f8822f26da003405880cd806a378c6f384110cbe09f49fe40b98b7a08bc51c8d310fa607c411785bd26da00340588de301e2379a006d22b090e16f45ed9057095e130451c822f09ba4db4044845b24765064119876306220abc08880b10a3a370c6f1855f00d1002e005836f01720f141a08f2f0b9e16c42ae84d9292a033478e8f3b0a421e7c2e9858f1e1622e422782ef001a03121a0c3c509060f041ca8341016213246948de70ba63754a41866b26aa1194489434189060f141e0839503e2132426284d90112012c24483410556197463a43c1899204aca4a80cd0782361479185d3079e3c121e0c5b10aba122451f83c116b21e7c182c17719ba3b1a066c12b0992170422d867b036a058ca41828b019a0c12241c4830aa702c46ef44839b1a0f14264812b292a3c6c3e088831026118c78483cf82de0a84a41872f26aa5264a3843c59dbe3b7417187d2872b1704a0892b71f3d0b8e2d8855d292a3b642448a3f16b21a4475940b9817213141718f371e5e09f41e2855d0cbe1364044804b115a0aac4688487288e504479d42e3898a0e542d883cf09060b8c254c0b11bc50b8e2d884c504fa17443659327016223546f388db0e8a1e7c17144838bd617040588de3076e1b2c67943cf8b62157401a84c5292a0f3c2418f1f1e46174436587450f3e1dec34094cd0fc5120e96892d507810f3ea4a812b0b6215742e094112232521c243817716b2120a1cacf310cbe09f42e886cb0d0a02c44688ddf110252543e08f1a8173131476f8edd1dc2157405c436f801616149b685eb06de00d4262936d23a202241ca8f371d8209f42af81550126204445683c59e3a52542e743958b7a4db42c283c517b648ac82b8487072a036ca438b990162378c3ee8de6872b00d41f58395292a0f3c241cf1f0ce23c121e7c035098a1f042fa88831112204c4008463012618e478843c589ba16f49b6845b284250645ed84af247608c41ca816f050e10221cac0350162378c3388dd486df13140658edf1dc20f3c2af80b9a5a23b64a4a87d28017145c1e280b906de002c26483951d4a3cbc79d815b0aba16c42e987391e163b040839482872b132435183951d563a8c36887450ba61e7c74c82a105664ddca418fd31a390e5626486a30a2602c424184a909b64dac6f383951bbd12a679186d10e8a520c7d58cd48907144c0ad84c50f8217d42448a2b1106222479a881310021f82005c4c90b8250447cf8487096e136c0a2800a8897056c918400b898a1a340058ea51e5e12ac78e400b89b2002c74f8e990f82515c231400b898a144c0058ba7145609e4782400b898a3c6c0058f0886df13241b78edf1dca3b743e9936b0d6e3b621b7c4c90b8250447cf8487096e136c0a284c51dba3a4476c868d095502e628b85eb0aa612a41b7844b090616dc28b86d10e8a15549708ea719aa02c497980b88aab1dec38885d12616343a254c4c509b202247728edd1dc23a442db877b0132157432f815b0a2612a476a8739127e059c75945538b8250442a9836f86de112e7528f370cfa3cba1b7c44b092a0dba225c4c50896056c28988d71e6228ac78f45539dba3b7c7708e910b621b2c31243c59a62145c9b685bd078a154c24185b701e23cdc97086d1199103c636680f08907120c79f45539dca3b8474885130fd903c632f877b04fa4aac42d80f11d320ffc03644839e76120c75543c589ba16f49b6845b284250645ed84af247608c43e9836f816236fc6f084831bc508c60388230868302c41a087450da20dbca4143418f82221c45988831026122426c8dcd1be2118c2d88a3f282a3c441e28dc884f71fec22087fc8173056c28980b90aba2e9c13e82791be63c341cf87391b8d02e62628def1be209f436686de80d7056c255403185b200fc70c80b900624db4264827b00d6136c9b38f9f0b82))) (q (q (ReplayFast.packedGroup 6 0x48bc03c808904660ac42ae8c19008e05949bc826b01be136c83681471daa3c2c788877b03a1051e01784c30cbe1364044878301aa3a440e88ea481bf130c7828f1d1db21e0c0e84047811201e49178faf0466197c2618c19008e037c26d906d028e123c76080ff1d49037e24d86831e3a3b64a0880de8563145c76e8f091d46187c289811b064629249738c3a8467130c32f8ddf1baa36fc6e587830a61023e02f808f09523902047c233011e0ac2119c08f013e017c757408f811e027c005805f0476503417c80b104650f1e784942d1e6908ce26380791bbe37541b8827f0b8208cc51c8dda85f3027c005808f0476503432f805f00f2022471e8daf1c62130c60c87831c72124ca0883d71c8a1e5c36680671755023e02f808f0393034c3c58dae811f027c005805f00f21a8c0e482f9078e154c058808e89eb1dac3c887290e4e1a7a1cfc39f1d19023e2d884c31bc2379c365877b0f3e1d143f189191146234c83a808f288d0f1e14c844f0b825154a0682b90f6d0be60e4805f00f2154c2d882f901620dc66f38dd5077e410c3be42f9811202c46f08dd50d961e0c17c41c98986197c04f800b00f2136404486a31c7a38fc2ae85b10d96072414c83711c8a175c3bd879f0e8a1f8c48c889113fa403450043718b620b6401f85c102da27640a5816f072e46aa0e4c6cb00f238f42d8855d0986197c26c8089039238c417c8e450f2e1e7c3a287e3123227d444842f98aba130c32f85c108b631e44ec91a311a2228434383c70afd0ac602f80d381660dc202fc07900be132c91790d301a60be440482b085f3034c02f84cb21a648bc03c86a305f20ac67988ea71d862fc478f40d380be46440a58039254e132c869922f00f21364044865f01a6505c40487ad01d215742d8855905623c1474f851307810ac62ae84c30cbe1364044845f26660dcc450844281d3022478d8ebf09ea3c22069c05f2322052c01c92a70996434c91780790d460be47c290670562034c775405f80be03a44768e40848312649ae40e9813e002c01e86a30a820904a0b849908f63dc47ba80e88ab3130c32f8eef01ba15f477d4541813e002c01e80790d46150418ec49500a6196496492e5063a01f22a0c4c300be027c03c85590eae15742a045599c7238fc38a8e2280bf027c00586a300be153611c9371007a505c24c8f7f26f603a6843805128de03a22a0c0b31dea4b4477745318b621574289815d006e0c8c2dc800f0c39133633584cc8783130ca83878318650ee691785bd0306159c0b292c30771051e261814701be3c2c75287830a260f2a06fc5d10442037c7888ec70f123aaa0a3c4c31daa3b947598e910f0616dc289800c80f328cc04f8147016601e20c3c65f26c501e603c809f0016051c01f818706e2027c2de800b0d460f02158c4d90112197c1588f0b1e3a3b0427ac04b09e90ac615886bb1db23c140038e9e80f3027c519807889eb130c2a044578986115a048c4c3012113b622f864c882f534c20b44bda9d61dc224ec03d0e25001e36c80068907133ca0a436f82b60dba1a0c4350681103e5cc87da84c309842074473897a166a0dfc1bf2309102626493b687ab137c37241b986a606e21e7c4c917b10f1626491e886f71324877434389920d0a155c4cf05550dce26193cc86df13142b9434182ba0dca0c3c3710b9e061c058828523a24db42de8d291bc610441e785d71bce16dc3bd87451a061b7457c41878b9e02c414285170b7a34a46df83cf0a26175c89e8de680f3051c059800b007e061c35185bd09ba1bd424c94171ade13d49ae8efb00e204ac2db80dd00f1061e0058147098a061c8e8949506823bd475a8eef0abe4b449b68ef6830f0d0474982791dea1364777845f0f82220c409910726da3bdc262865f083e0db40c341478016051c1bd432189920eba0a3ce9d056200f42de84dd028e090424c941726ba3dd484384f528de04ac03883970a2e3074610854d184d051e13c8d39007a137416c86a31a7a38e41b784c90cd63f6419081470bc24aec8cd437b801600fc1bd83c52852388c142936d0b7a38fc69e8e410d960f3c72285d70b6e1d1467e43cf850a4e2a1e2c3d51c461a8c2de83c197b6415c258823b050a06ec87882b9230a2ca446c9393085615c41b5437b80161a8c1bd86f51c450dee7118341a6da017a192c61526f90bbe11b907884f7170422d827b28a9071e2038299038d0ade262844a838f08e415b82b9281e115484d416d8b82102206ac513023603520b4c1830ace0dea07fc179087d0356261878302ba160445088a50ffe20b400780d4806319aca41828b0be1008e2ad83148017002c17781690166008c757941701fe0ac471e8e450aba1b543cf80310f3e1b542ae8d391a7a0ac426c8e392a221484276858f1c1e22d447188b716661f9472081c71c6100c632c8031259105a600582ef007e388c1b880231c463b44a0b8efb0b6e1314779855d0f3e174c77581691dde52549b38e930cfa3bda0b4cef31ade1364044845f009614842c788af116222e40348891110a209477b84750d5e071c44680a28047008c1e0802301660ac470c8e3f1c7a1b4c2ae85b102d2196496484950a3e17cca0888df0f3e39120b4ce3f0da60ac43518e3902d217d42e08cf908e630aa011c3251c461a8c77a8ed11de616c41a0816d1dde) (ReplayFast.packedGroup 6 0x3eac7db8b9925fe0a149458dca872b1dec69486d70e8a0b6401f8d1b0f2e0ca43c884570e4e1c446e5430d895209743a286d70162145c6df877b0a260ac666b930b19a909a6a4a84950cb2405428f851709be50447b684fb285e4bcc25880710b5e1b1c40385a30292017411080a10e8a4b8464c42219e5e3a942ea8ec080bb017479a40a18dae125a02eceab0baa3b1a006ce41001a0174050809f04423904006805d0142388c04f8eaf1c8238fc36c85bd036e38fc72287450b6e3904158849d19f908861178eae814338e4269809f2a22137c71e852101421e4c186941728d2391425880710b6e1b14363855d02f317cc3ce94c508e9028671c8e3d013e388c7678887116616c451f84831c1e05dc050817926c23aba0bcce3d0b6238e42908e3f0db205e466e9117093615a464141798b62145c1cb8cc8814338f42d88e391d9e221c459848302ee027c51f8e0f1106228c2e08e45038a0e5c66e8eae80bb00347118e4109be01742de80a1090e05e42fe84f3096241243608e450f561b6c2db877b19fe1e4438f87270ca505e624385bd0f9238fca4a81b70a2e0e5c72292f32279028602e800d013e028475740f18aae14f2050ce23014206dc2db8e4480bb00347118e3d01e2121c0bc8221240a0172110ce410c9e16c43e488710bd652547018397097611e42e08e4482f3003404f8eaf27561962078ce3d0b620034711809f1d5e0286a4a84950a2e0e5c0788c9301420b9c59b81a318bd003669e8d391c82137c2228daf02f238e43c984e51c7a16f49158bdb093612c421e8e450b6e003470191d11c1e077471883e5266a09a445041dd8b7a2f6c25784ad089e521ca0c904c801b3904722877b0b6e130c0658513001a145c6668e0f07fe1e5a0bccd391c82041471f81790b7a2f6c25883951c8a0ac436b85b70ef610043864179820a38fc2228daf1a7a34e472084df013e38f42d892011c320ac443885eb04421704480845b08922e5425784b1240612ec70181091c1e05e45a1903123b20774128410982c63f1c20681b502121b1225dc0cb0a2612ea22bc44f0532151c22b44459c8234e426f830b1c7e111471c830d09ca38f42de81b71c8a0ac424e8b2089cb135c23ec5b10aba3b3c290888711661b9c2c744459c8212549b89411056110f622d84e90c8a10f202ec05d05521392200c5bd06ee113c14c941908ad0aa6377912680bb124c02e85fd05523df432942f989be2f6c03886c4836f505c17c40f1892a145c0788c1c818b04ac021816f0a8e0ccc20094e901f204dc00e8aaf0e521c7422293b90189041624981b71f2a5044258810486171264185442d82de10b2105c4df0bfa124c23e86c124c6167a047c4cb0415006e047801a8aaf12c41ca455589b613e22a0c597067114c6264866509220ff434b452389be1994228853b054e0f12280c6411edd11ee14a85dc88ef0d3418a4457861e0c4c162822c88a3081421191e6884f124c082413d89be1324332813d0a761a5a210c4c90e5d0fbe0058e4287af1ddc06743af892a44ca1ccc4af0f4a16ec89883bd2106045488a40fb97324cdc07d43958b760e5427d41b789be06da1cac4df0f4a16ec47886c1095e11da19ec72b01f108ce3a284d70a4208ca15ec2bd0cde527c2e59334836f124c2fe8f6d036e12c4360859914710cae36b8cfd261633fa18ece911d4a0a1475542b19c3217ac15842f989be1e942dd88f1077a13ec25784b10e6a44c424a86c1022a208a158ce3f050a391214fc6d7146d0a1636b8554846711c4443889f0aad086e264866b122507e626e874883ef3b649b38ede802f0cac00b41d19ed2086a06ac4c92906006c3974079847201e41cc408f8ad215ac95d91da80f31264a3380478472010c14281bb276a140497193af0add002e06a80b10016035403c82008017027c06a808d00f2002c02386a303a2011c04f80d5011a002c03c86a30992023a074c0b301b901e606a80b1008e027c06a808d00160a7403c86a3099207dc07483950bae0acc6f08de70ef2377a0e8c043099244147ec81bb084e178416b93b5042611441d740d583a2011c7de80d503f21e2a06ac04703a23ef46d781d1008e3ef4119809f03f21a8c06a423383a236bc04f8047099207e4351808f807a19ac1488fd90376023c2f081f3067a1a720fcc04700f21a8c0fc8061099207447d7829d01d20e542eb82b31c7a38fc3bc8e4483f3011c03c84c903a23ebc14e80e903ee0e5421041f7853a08e446c9377028d0746023809f097e002a0a3c4c9220a520c30685e681d313241f740d58cd60a448828fd90376463c21381f72109023e3358291220a3f640dd918f084e18fa02fc03d08f60c72023c07900be023c265922f008e378c7988ea701fe3b0c0b2809b016a0a2477b4047811e132c02f804701d203ac9178079028e0ac42ae90670cbe1364044802f03a2035429141d1816a3a4a0a3c65f1bbe37546e78dbf0aba16c436781d081d31e9c06f8faf0986197c917807909b20224119802f01d2157460c8f0501aa3a7a074c65f245e01e426c8f091d4605743dd80e8808f023c265805f008e03ac9178079053e0ac42ae906703f2051c29142b1816a3bca14fc65f1bbe37846ea8dcf1b7e15742d886d303a3144c22b4047811e017c7d785eb008e037e0b8829f26f1011e7d784c30cbe)) (q (ReplayFast.packedGroup 6 0x54c8f340ff840a108c15a40dd89922402006c00d1466098c00684cb120248bc06e825d04d203fc7868f311d4e3cfc77b8ec31dc202f41a0886f0a3503fe13480dd001a48bc0b8919101fd09a6006922f0a2e0374265890102ca03ac78687971d4e3cfc3bf828481ff378c7988ea701fe3b0a12ec41b0019037600684cb1202137c917851705021e5c06e825d08323db4519833908e6192416a851304d21e0c66b82fb171909a605a8dd484bb098c06e82d905620a0400684cb120248bc28b82cb0bd61e5c26f826905aa0ce415f825d0f060a7c0b28284857f156c28984c30b5e0afc0a581650af60a7c4548f111e1616b408442bfa45e0afa16ac0b51b7d0afe16c824f0a2e18bc2c98ae68563037416c800d09962404131922f0a2e0a04165879709be464401c90d30eea0ce415885bd04ba1e0c16a829f1d563a9474685b7057d0a7e3c184c30a260a7a16ac5171dca42fc74842b1986a047a14fc0070795047e48084df09f211cc0d3811f203a01ea06ec00d09960a04261922f01ba3db42498a33090e106c7758e931dde143c77942858a26102a06ec00d09962404140922f04c6106c2f587970a2e037433f8ed11dea1744669428181d60032134c0b51b9503ae26580ea84c7419c006425d9e221dec2db8ccd0a263a62110c5130c36162a0f8c51305a907762898622838b056c2898461220d05e637794428227229c25c410984e21c3a082c6d70ae903c60aa80330a26441c05e8811102a205c440882d114e14da074c12b02c6447416c803f21ce4432069cfcb21b101762908ad4801b003408480d302120034254805d0b7a13ec2438bdb0212003426f80e9020a044c078827d01621cfa089c1f11022220440984b105021472078c5bd06ee0b6401f80b1220e36fc0ee8dd508c61cfa074c05d014e16f4084800d016237840748de6814f2f6c25885bd09f6116c21e80a701e20e62084c00d021223b4006805d045e06dc08482cb0b7a137c9158bdb090e1254258807105f21b1c2f985cb0f3a097492988831112204c45188b720b6098c135910702f2044c2db8eab23a204ac9ef8698822702cc1ed8efa8213017411781b70b7a003427d837717b6121c24a84b105f217cc2e581091e3e3cfc92988831026228c0898ea728a2441a089d1d101b63b0c2528f0c821301742de84fb092a08bc5ed84b105f2172c2f984df00e21b1c24381b7001a042492988831026044a0bccf3b1d4a32741fb41138b0a480415e905b07d6529c7b092f923a25292084cf1d1e4603a62db810880bb003408980d3022600343ab84d701d251a425884df00e21b1c3ce86c50be6126427d85af02260174006825d0096148423a8887116615742c7411381d2017400684df05b200fc1858113090e13ec2d781791bbe122c78d417989ae07c402585210aba4cd40bc90a0822703a416c803f0616017400684df0aa6135c23e81f081d3003411088ed0442017400680e904ba122439940e984420034069822100ba003407487570aba16c412e8a3f16b205dc66e870281d31d5c263808909ae15742d8825d00960aac76785211106221c45188b30cba163c3ce8269022603a40e2426989be240403886c684bb02cc777422180ba003426f808904423cc479b8f1f09ae15742d88521098a012c2448471147e0aac44188871d86197445188b30b1e1e7460280b11812378c813844b1d4d088602e800d04421a0c12e94b51bb5097626f84871eda12c4a0880710d8a1b1c2e58bd68443088412e87728443137c04a806b04423c747978a3f0aba16c4760869116b1088609581491e6a16dc3a286d70ef6088479a849d1f560a1476e4149825616c40a487450dae1dec1348221814233f4278822084d312747d5828505c5088668d879706521e440b78c31067905262d8855d1e4628fc1828b5880d7131c0a48f1d1e5e01ac75241498a2e05247518f350a261d1436b877b0561052628b84c702261d1436b877b0562144c74f8a3f1d9e220c1cf88a30d1a04ca089cf2300d63aaa04ac2d9007e1704480941108b6112403894210462442c094807705b200fc26f85c11202116c88c8449096201c411886c50b96044a02ec00d012a041411088ed0442034c11084870cb2405428f949509be4daca0884fb285e12c403882cb0b5e1b1c40385a323ee05243f4805d0ef62d22110c487282202c41108de31e6e3cfca4a80531ee64bcc3a2851725c217ac66a862719a108862439411044237846f392010bd60a146e5422189f616bc7b684b105b200fca0884df0df25254029865925923dcc97980710a2e147c80a86010bd61b1c18e88070b4647dc289941300ba0a7c1104095801a041404a826901a50256134825d012a173c25480b11bce0e54084c77b0e8a0caa04ac2690b9e137c134825d09f212c4257830d095202c422d87b9013e377c1ca855d02124bfc90085eb1b960edc63b8c41012a37541ffc46304a33e8c0fe409581960b641d59487012a1c245c9410988b6499416c803f0ff648042f583b719e633d43198cf1172a180c921825102121442186c4a9061a02c41cac5b11bbd0c3626f84f9098202c428b80891bbe36fc26b851302b62e9c66489b90cee46aa12ec5cf0b820c34254825d072a1b5c05093371f563edc5cc92ff016232ac94583b6872b13c42e0830d09be09740588395266e) (ReplayFast.packedGroup 6 0x3aa2042c4c500264db4006800b02b63c842558f32803702f47904013801a002c0098f3d245e3aa400d8de50a2601e4261922f1d52379408d8faf01be3b8c787878302ba0c8c06b882d114a07742c08f330abe0ee47624079816a3be200dc00d001648bc75484cb00721dd486992a71e423b147878bf11e662f7c7c2906709323be414f8ee28027017c009800b001a006a009c05f001a002c00980a08043003400585b10aba28fc0698b588027002c00680791e42365c6cc8021010a004c09594811e72039c79985bd01b61e5c22d911917b650640c68230810b121c2448f3909f61534123940b0109004e005800d1d52017c0ad80791e42134c04f81bd1e7a131c2558f330b7a3c8479e84c71b2e36645ed80dd096201c40098ec480f3002c006805f00f2125491580b881cf003400585b10aba28fc14180d38d223b1205ec4891e7101e6006800b014101ae09582408043002c006805f0036017c005800d01420034010806b00be002c27d84991e723cf4790937309a6131c04f81bd1b2e36640698f3317b612c403880dd1d8a004c754812b01b63c3c3c18079044a3b8c23185d1102e044c52d40138abe055422f803301e202f4135801281bb2f6c25784dd030605a488c845b247604a411840d3801a002c2d8855d147e45bc76288830cb6228c0fe8f0e80d70084006800b00d6006c02f406b892a13ea010c021001a002c2de85c100be01ac050c0b31df101ae006800b01123cf47998f411e42135c3bd845f01a6006c005800d1e423d0479e806b284e4bcc79c84890141034e26185171d52056c2898ba7235619dc66b406b801600347998f3d090e13bc24c806b02923ce202fc00d07dd0086010800b001a16f402f8e43001a002c05980b11ba5017e006800b292a017c7218f3d1e66543c5d38ea88043002c00685bd004202e6a4a93711c863aa479e8f330cfa3b8a010ce43003702c46f2400d801a12fc00684c917b600345ee800d09be132401083290cca0c5405c85c10036058c0b782dc8037003405c80210b82132433284df062a03fc00d84730bfe0ca493280d320223fec3ca847701f21bc40d0905107460b6a069c00d017200842e084c90cca137c18a80ff003611cc2ff8f6f0c92190424880d30bf60ca406185af0416156ca3492650f1e0fcc1fc80f90342050406e83d3013e049475740dd813e3bbc6e78ef3111a0f32069c4df09920ca4332926505b20a8486c803f20223fec828847702c603e2010c00d17ba006c00684c90cca1a5c26f83150b821404239401b801a13245ed800d17ba02e400684df099219942e0801b02c605bc0108697202211da010c01b0172058c00685c109be1994010853b08ca086a010c00d0172006c0b1816f0641006e00685c10172137c26486650036039c0d580270042124434b876107e6154407c402189be1994073926500424e14a4c820f0e6a1b042e280d2804f1324332802709221a5c18182ed03b1009e7b78027093606ac2e0802101ba4e1410740ff8e5203ca00dc00d0992199404f80b900361a5c24885c109be03fc14a81c481ff00342648665013e02e400d86970922170426f81a102a6201c07f4153801a02e40d084c90cca027c00d86970922170426f81d904b203fe16d829501fd0496058841081ff40441a683388043137c26480430bca04dc19981ef0b920f1200dc5c10cca137c9328f6f01fe126c09281ad0b3a006c9c2949900421cd4360860101a5006e26f86650b3a499402185e529d204dc0f781df078a006c0cb41259ede03fc24d85c1024a04b40d081530392201c16d82628393199426f926503b21b0430085ed0de249e20a9c5c102a6201c8824153808653a433284df24ca04b4092927903b103fe2e084df09921994a4a80fe827b170426f84c90cca3db4013849b027a06b40a984910d2e0a840e2c519087603e20a9c4c91eda009c24d85c101ba00842c483cf270904f616c803f0cca137c9328125025a518c362830f0622180c14e924281bb0b6401f85c10cca137c93281d90e6a1b0416290510c02034c7d8872d29321c1c1e784572021034e1d281cb01f1009e2e0866509be4994a4a8027027902e600684c917b600347b7800d01ba02e406984c928d2072426f84c90cca054c19d869682a7137c264825c81a700347b7800d0992199405c80d302a6052c34b8777092209ac1ea85f328d20374213848717ba16bc0e283971c720d8c8b8925281a303442f487cb0f86318a0a9c00d01a6054c0ed868d0776380a0edc00d09be3e7c2d784c90cca02e406e842701a61a5c0a990110a4a1ddc248826b28d2076c0e2c1c50fad076e28b83971c7238f42908ae081a702e4006850107a902e600684c90cca03742d480d304d21a5c14091e706a20d7c24884df201e182437688370bba0a9c1268531085e0bb42c4826b1ede2f740d684870b5e04640ed823302b602e474986a91d490a1626f84c90cca0c52140c00d01ba034c264866504d21a5c24884df08f63012119c09f1c7238fc7229511046638f20edc1db07a63bd2134c4df0992199429d84510bcd098e232837a81a70034264936b0392003406e93590842098c3b287b3088e0a74069426389be428212ec6650c820f5480782b482a70a54248413d89be199409e853b09220a840a940dd81ba00320a0d15d063605020a9c5dd180a)))) (q (q (q (ReplayFast.packedGroup 6 0x6f60058272832f002c1bc40ed801603b20c6c00b1aa9060e0058e7e8303002c6a541698016354a0acc00b1aa1054e0058e5e829f002c73241498016399a0a0c00b1bf104f60058e5a8253002c7394125801639e2090c00b1d05047e0058e808227002c6de4111801639a2082c00b1cf504060058e7c81ff002c6a740f78dde0f8419a80c881cf039c50f8bf50a962f8a073c0e7143a14fc5f540e78a6a14cc51240dd803a005407a40b5810e130c04984cf0a42130c2d8855d1022205c44b9333114e120c2c786610cc604ec099857f083a04043af409d801622b473b4089801639da023c4c9047200f414e831320f2011c805872e810b22bc46e94ad254a0262025c5b5005f1484a62916e8027138485a400d8aca1db418a400b801603fc06e800d01d600bc042804b016a13642618013001a002c0448dd91e2a4b143ba941704d63c4ca1b809c809700bc00680130016157c2ae80b50996012a042c02f001a004c265800b016a02142af855d0097012c869801b1bd10216a8388d1016a0034261800b011222b46ee87751e31012e7658dc51d921264975402f801a002c0178f0701be3bc2017c02f0cbe1364006922f0986004c0058ebd02ae3c9c75087a71e3228cc22f849f1e4900be00684cb0016059404d82891de1004e04280130096134c006800b011203740178487091a2f7c6ee8f252322052c0b880e71e0d00be006804b0986002c865888311a600bc3c180f71e0d00be365865f0c1e50ec343826b1f82310a009c08500163c64006800b0eea04140178012820b003426d86750016037c783906d0f2e19d4307800d1f5e17ac0058c430f0603743658d0e81ff03fc7944085810a03fe25f800c81ef03ac00640e78bea1574261865f0d961e0c45680691142220c46e857f0d6211d205fc6130fc9023e2c2879f0b661b54528400d801a023a058c4c90cd60a5497d40af8cd613247ec91050522179c0e6923d0f1a1e1c859802b015e03fa051d36d0516132439794830e4e504413d86a111b1026632f80e680df03dc07c80bf2869006e0b29245074d0036058801301ba0264a4a801b29020b64037800b1b123c9c78c80471db6028c24392df1106222c4698825001a3ca4263865f04fa310c99240a39b120b6403780471db600d4a408f27025600ec7c390fd269a013c1a8934b082e028a04cc09900163a8207fcfd903760734014821305ad03c62ae935281d30c0477240e78d9a437a04cc0b1013102ce2218f0881473ca43388f068133002c04c801301ba039c2438499092a3c6479392df111620940598ef1001b4db40058f19009636246c384d9001a1324335803122da0a2c39781bf0e4e07ec15782b90882028c7b580e902ee0442073c0dd0132004c00684c900164baca08936b09ee12dc05980e701e24bcc79380e9258e09545bc40f18bb63bc2074cf251e5a3c649be8f2681cf13243d782b3201a1bac37d86971de2176c0904099801a02640058f2a8133002c79480e70016377400d86a30016026424c84951e4e3c6402590cb0bea2c8c44182af102619e4783844f050e101c1848edb0bd6310c12a827d1805039e24380130036026616c800b010a0374a088f2d01323c1c6c484c7007e00cc0ac8f2702b6035476d803d038d0376005800d1e55035e01a80d48173057c05c40d584fa17440e8809281a7158427640c38e463e8c1f240bd8236122c2c1881c8173094439140a1898a475204fc21d0ce502562738059068a45545228c35021a337a02fc08b0abe0dca006c00b012a0034a4a922f00be3772013cf9f004e04f204ac00b012a101404f84df001a002c99a80b91e520284a4180d51ede1904a7b40b9812a002c9008edb006a027c75e8155098a137c99a85f31e3209f40498811102e22044539253090e13eca0885af192a3cb2050c4df09920ce433780a128d21bec3b78c048143137c19c803b025651a45ed8c350186047c38c409f812a002c20280950016362400680c102c6474426f80b11bba3374074818124f50256006922f011f002c71d408580163ca203cc24b03ad014e24890050789003602980b10016003425f8e3a80a700342648bdb001a1324332800b1bba3a8479280531c764daca34890117ba09a42d784910d2e157413583d680a712fc006c00d0016014c02fc0b11c75014e005841b005f02d4778402184ee0082006c01300163ca4006800b080a00340058ea11de238ec01c8419254e3c9c783800720ce3b6a006c00b1e520b64037800d09be002c18580951e4e3cb436b877b24020af42f58c430f2e343a006c00d0027002c6ee400d802600340058f29092a48140058f271d423b6c621827d02b650449158f2d020a3c92009c00b1bba002c3ba8e3a801b4804009800d0401008636d86de8037002c202400d8026480401e92e5075e04a4029938d259219640598d6d001a3d8a009c0130016419c6d940138016023c71d400d8cde0b3c283904e8017006c058801b001a002c03c800b001a390c9178ea90a26006c08d8013255a3c3c7de802f26da0a8c7998165029e3b1200dc00d00163794006800b0036028402f401b80365254009800d00164db4a408f391e423ccc244802080bf006c917805e803700340058de5001a002c00d80a10026456402f401b802600340059359249a176c1f7809f0036021204fc00d0016) (ReplayFast.packedGroup 6 0x54c2af80a70391035e2de84dd0316474491a813d0a3e144c90b84a10b01030e2de818b018653ec0a040c383164db4016800b0b0a040409483eb030619c43c1811f014e054c88181210dae48040fd40a7a6da062c0c180c3024a16dc1d881208017062c06f8141005a131404385bd089e1aac9b681250306054c2af815501ae0224005814f04fa024c4088817115a229c08f8c9d014e0482005c18b01ae02242de844f0d56054c2af936d0306049406f8141098a021c16c803f0802047c456932f1142327400540d78316037c0a085bd089e1aac0a9815526da060c0c68125098a0b6401f8a390202507408f80d7029e06ec9a5874f027a07443bd812106c2506411641d18abe08820c9ca330281062e0c985bd068a074495f818b09d62f6c25783bd0b4e44540ca41d1831613ac2df81d106ba0d14942837d147907460c585bf09d60d140c9938903a21ea421790a683a316fc0c5819327ce14b4275929f2712472c00a801d069241441c881f303a107e65b68b65075a2dd20f9d1cb003e007400a834b03260d140f992bf230214a438083fb018e504424d82a90ca907ce0c585bf27ce13ac0fc83450a5a064c1be929f208206c4852923b2396007c00a801d2712064c0c5852d069241441a59067070607cc12c828d213a05d20fcc5bf031613ac0e8c5a7095e4a120e1c2f705f631aa0b3c71f0f2104d61c58a2e81d3174479f405d9e5a070c79a8eab026a391402e814b01d23b1c0a6c4c50c4103a60b380e9174d0176090848f0c1e01840a68ec702fe056c02e414d891e183c030814d03a2017609084e11e6a29140ea849b00ba3c8a09ac1211d564bdc763813520be07460bb843e826b048497b8ec709c2046c24781711e221cdc8cb843e822f0b4433788bd100e413a05fc1d10fb21f345d840858f3e07e2002c113000a379408b83750023045c089801102e636fc0428dc31bc6138483680df02e2379c6ee85171b9e054436d851315cd00466f181170022377c0028de5022634a46938daf017e482451782d3026a0646226816f20a200dc2e081b4817f00146f2827704fa02fa09acdbf174e377208bc0051bca044c0428502817f1cfc6e74085800a379408984e1213100de22684e102de414419680f901ba3ec40558c3127b900460898005257e3792002c11309c200141d580371b5e132c0088191010a378c1cd84cc810b001408980371b5e00440c88dc30abe022c0428dcf0986541c46888ad068a376a008c0371b5e132c0898005010a373c6ef84d5017e378c32f84c32a0e234408b92f72496370c0088157079102fe01b8daf000a0eac1d48113006e4bdc6d74037810a373c08980371bc602fc36a80c71bcd02fe01b8de3000a02146e78113018e379c9b68ddf077e16cc3cf80be806f13140438005010a373c08986cf2a0e4aac468800900664f546df8ddf23a20d146e186a71bb500166ea800526da044c06384c9022613846ef80851b9e1a8c6948d271bce185436a879f0cd60a542fc82651826451c178844d191500166ea8de3000a00dc08b84fa806f00dc5ef8dae806f378c26180851b9e1b3c32f8113010e16f427f82031b86157c9c4834522860abc6ed879d09a201a435a40059bc6001401b85bd1bbd00de2c28116800b378c6ea811303fe377c0028dc302fe00466ef84870986197c08984e1148a02a46ed80451bba07541ca83810555001624384c30cbe044c270808b000a05dc52280a91bb601141558ddc800b04d4045855d09aa130c32f80851b9e00446d782770822437440892f9000a002489f401189aa130c32f80851b9e0a940b98dcb1b7e00dc0a8914121ba004422f88451bb618dc2498de083ff378c08982031b8607fc6d7818b022613840548015254d07fe0428dcf04ee021c0898193098634a4693855f03160d140ff8ddb08fe22b40d8881102de441c6df40858226512c08984e11f06044ca5c811300b2376c02280851bbe138404382131bc6197c2638ddd09ee121c1554213803e457c08941178cbe377c26a86a3022613842d785c11bba084c6f3879f0d9a15742618ad3002a007c02c81171bb6117c29089d7044902166ef811309c2130426584c91b5e378c043855d044e376c03482330b8237740428de6846713246f184c11bbe15742658daf010e13541138ddb115a228403488af0466379c1b880f10266113c34542338992378c2608ddf0aba132c6d78087044e376c03488af110650442438ddb1bbe157426a811309c237743188521072a11bc6714227a1ea044a0fcc4d50a4217d48c48889110e238c459858f0b2a129c0bb91c90d71064626584e1032242740fc825f0159075e258944e832b1ec40ca81d6844b459c2c7421389c2294a107c4090a461242100c77b0d8507ee07685eb1a1e50743cb41f1810e4cba0f7cef91de2373c1478eee83bf047c0769327020100be267802e83b710bc15a41d7885e02b20e8cb770f7e2dd204dc1d10996059404d828903a248bc09e84cb00360444082855d01d604a40ae83c10a2604920e8c1d1245e04f20e8d06701d6053c094815302a200dc261878303e2049209cc1390225017e044812902a6044422f84d100bd0736332913a8397124ca0841c9915a047a0e0c12907d6024209cc48b0111003e00784a30271002e00581c0838f002c11341c580160f7a0dfc00b0a85)) (q (ReplayFast.packedGroup 6 0xffc15e81288003060c000809d024a01ac028803b00be04ac076818d02b205a407f8111029e02242ae85b107fe04a40b780a302aa054c060839d0136487c1a391228147117c01a84c5010e1a4c31680b4813701440b7812b0076030466e947b073a487c0be8bcf224501aea4a805080030494000809d018a0142000c18300a20274a4a806b013604042af80ed025202242d880b907ca1224000409d8212001204dc051024e054a02fc277022101460038125020a04f42ae805f023e016c04d8141010e13140ad8ba724622284051818304ee09f404e80510221028e08285b109aa157404d8141098a056c91888a1112e028c2c7879f02422204264936b01125044a0b848722f60402051c51f0a421964044405f827a041409280a3015e050402f815d038a05ac094405f824a041409e80a3015e050428b805f099619d448081210ef603ac0948797211a2bac0b281a9033a31bc59e843508362232057cba704ee09f40e381108147049409e805f03062f742e08105030612fc0a084c502b63dbc0518101090e48c4452889d174e09ac1e284910cca132426f812108a24cfc9b5811b0009028e2498499011212040024051a6e2053a019c03300a208348424033806602bc051820d042a0844028835f06a60d6c1b3836501061254003852b00f61c7401c810101621e842e0805f01da022409085210e8a3312058c75d0eb617043768605221624045ee84b127c100ce058803309f5017e289813c806700cc0a5919100be0502019c0a300ea085c05d800706ca125408c821504220d7c0198141254e292c06486fd0e0242cc82d8604806704f408284c50a2600cc8cf92308163083410a81ab034e46440a0831100be0b8408840af841a084402885170076038403d40a381461264106821526c2078c18840a380a2083424c82151f0e020c3d184fb285e069c0d581a1028604440e282e080b703b406f8141000a02dc08f803101be0504002811109aa157432f84c5010e04942d8805b1032204440b88b7112e468c45380a3015e04843bd86cd0f3e0332057c55d005a04942d880b90252247408086cb0b822762051c0870cbe131402d88190b5a157409284ed011219d40a7827d288e077c0e5812080b7157401681250b6202e4094865f031a056426a867500b6028c0a7827d25f205549aa8152814705bc2278299066652749d0816d09e9016e09285b1098a021c28b813d02b6144c08d91ab127e26e40d389268063001406f81410212060c07680f1014613242c280af0062520c3978727268e536c33582a1256e126c0839375270211dc232850507c61bdc01582ef00b502be0c180a3023e03b40788101099202c401894830e5e1c9c14d8120814703c40808183000a037c0a08113015e028c0a340af800a047c06f81410306044c05784c9098a00b40af85c1014606f4049881111024ca42aa8088815f044c0c1800501be050405b80a3030202ba089c12101da037c0a0811f0f3e1b44089813f0251051e05b8eea827f16cc2e983bf0efe22a445b87e30e8a0522089c18301be05040028147021302dc088402f809215742d885210916306465086a5005d03c60768005023e037c0a0818301e24d9c04440f18aba049414780b70242028c08840ed800e041206fc11f013712fc04d818281b748bc0a040d782de170422981b1159606d40c482f705ce414453d82091545002e517920905a60642001c7830cbe1314955868700062342004c2d109c2002a001c4c3000600249ea40d58cd2006a061cf93166a126a053cc0105e231fa048c4e1274e3e0a038d3a71f25008626a80f08037138418a401185a2418c337813f236d002e8a98698800f4db4005818b0222002c0c5800723a2006c0a084c5002201c40108277027a04941658725024100860038011031601c4010812480bf056c09e40218316006c0a0827723a216f42c2813d0202441c28986d90382114c35540118316001c00d81410022060a00dc4cb00350046261800723a2062c09e81250a2600840909417016e0042003c0070316054a003c18b000e48bc0a080b7031604940c58007245e050403881550016044ca4a822f02021b64048814f018a04a402f8783023e06dc090849d0f2e1d1468d4091898a062c01a80d50d26047c40c81b70b5a042409040718316060a003c18b0306001c0c580b70325001e0c5813d0986062c00380910a26044c0809417093201c4090409183160492038cbdf00420502003c18b024a062c003812902a2130c2af851300e21604455881b01d6050413b910680e31dec0c580070252130c2af808b0226048495481b70282047c13b910704f2027440840078db2054413a8007024a053c28990670122441c0a0400b97b6002c16c803f26da16f426e818b095e415c008818300e2035c3c1877b02520484227923b283208c2038c18b0186132c0a0936d001600440c181010b7a415c26082d923a2036c0df8153025201c40cb803501aa029c08f407180e20b6401f90970472423c18840d783164db4061800b099605040088183024a01c425882d9027a145c878851302b6065c2f580ed04fa334c1b78be715ca0ff409440c3801616f40c593610225002e9b685bd0316161400580c317b613ec51c84c10996121c0a08087005a060c092808902520fac3c187231022205c44088a701ae) (ReplayFast.packedGroup 6 0x13f2027c00105ea076c056404b85d6012c3e887c50fbe3242025c04b0f9a1f64690404b991a1efc64740498002001c1a19209218603c2023cf47052a3c5a017c001082a00ba020cf93000100be01780710082011c024855d0002012c02d8ec50cbe3af402382d9007e13840dc80a3000e03ec8a3839108aa131c04391a5000a13b475d8a4501d206848a88ec68093000401780710082011c16c803f09c206e4051800700b603ec8a38391025a11542638087234a00142b080491d423aa432f80d31d3e291407481a122a23aaa024c001005e01c4020804705b200fc27081b90146001c07d9147071a1154000805b098e0aec1309221015a529ca55404780020b6401f84e10372028c00380fb228e04b40244041800200bc03880070082011c024cf331d4643d432f80070096016c75f8f25098e3c6c22f84d10002016c04391a5000a157c8d6858a808f000416c803f09c206e4051802f000e01c407d914708aa030c0808001005e016c020804b03ce0b6401f84e10372028c003807101f6451c22a808d234a00140ba81b50b82024406082370bd6529c06280491886177c027404180020b6401f84e10372028c017800700e2016c07d9147098e4694002802d011a012c02080790322038ca53831f0936024ca088817008e229c04d80b3077e02ea07dc00100b6131c043804b234a00146c48d8d1b32358c333865f01a5038e00084550187091483240418002075c020404780024694002805b005a0f1c79940418096010411d940d008d010602080c3065e038a061c00105b200fc8d280c281c7010c22a8237085a0e4c7d5840f01c603ea05ad285000100be00090f5005e001c798402f9e5201c479e8f1f00020b648d2800500b600fc0828561051e161427086310372021c05181070982365479f802f228e116c05a41078002469400281050ac20a3c0208f3e820b012c761410180020aeca04409b9e5e3cdc0998f3a80b7000481a805b01363902078c207109a086458840db8aba0ecc72140418082000204dc09b0147000427082c281370004270809b09ee028c22a80b48123024400040b58002469415d90f50622091424d40a380020b6401f84e10372451c1b4903501e1026e00082d9007e13840dc84cb0136451c1b480f0813701c40038455013602d42e091510ea6028a05ac001000e132c05a809b08aa19d403887970f6a41940008059234a1e6c122838f274e036c72240ff8116034a05ac00109c23e0c258801f29960002038c00120a60b6401f9209058e4b5c00384e1037201c42588fa72236182437d80b50f6503c60008d3909c206e469e836a81db018c5168a31075a28ea074c0010cbe0164273879f0d9a16d456940e1948a000206fd1550001036e2f180db19821f0c65e40db8f7a1f3c65f40d58b860b9406a87d90fa2321a06ac2e519121f7c68d40cd8b421732062cad700ca283a060ca0d00ca019c50340bb8002130c8d280051e6a15747228f2303e23d0205ac5c10145013e2d8855d009d02c697b8000815f000402a818f0151028e00093a709f502760bf800081373e240004089800213242b580d480f343d4000406b87ba190a02dc415000101460af804f805a0c9a025d33b0001012679d804901d23ba2024c5d11dc9011e00082bb0e9900ce1688000806314bc50b40278d9201e2011c66d000300042648023004e51a4076800100a2008c0188027093212fc0a09345282e04ac0a7812101064d342e98717025100c60008051004605640c68027093200ec7bf937b048e013c8ca8351082d009e02d8023004e001400084bf028200c423581250272012426484df039a053c8dc80ed0136133c090855d0ba6012c094879d0542113c3a183d48063000400284bf02120502011c0070202009c01881250912022400084bf0282131433284df08d6132408280230066228402383c5041e1ddc7cd8128808f009c01884df0002199408081250112122408284c9004600cc45084cf0a4212fc0a084c508d6014402388871166120c2c781770f3a076410286970eee09642bf93a302964c8c0a94047804e137c0008665024a041426484670be61b143608bdd0b82076a019c4cf0a42220444b83a108cd00c60808027000219d4028811f031a04940ac85f5006200cc04e806b008e053c051810509ba16ec8dc81210e8a1b4468b93371f6a4bfc5cc91ba8147022400084bf0282131401384d1024a117c04384c90aba14848c48883110e204c44888b308c619742c781290f3e0514090409d8112000433a8031097e05042628027023e17d42688159024a063422f8087099233e436886d3024204440238f9f26de053c25b8105028a1484094874b02be1842044c1250b6203b2035c027023e17d408886d3024a12246588001099213bc00385c102420c940764033804e11ac019860a804f01ac013810080d70224000806b0cca082c1bd406b8112000433a806b0061009e04e811f0c1e000425f81410992014426f808900d6001400380ed0146053c04d80b7024204442e9802702de04a2051c06b000a000425f81412402042204ec051013a5254044409d8d46016a04dc90100b5017e24a80048003014406d81250002017c02d8005005a060c076855d0b6202e4a0e812880bf00040c184c5010e0144a40949501da0404044855d0b6218a408f84df038e))) (q (q (ReplayFast.packedGroup 6 0x35dc367827105262fa20cac04d00760cc20c5cd870a26356203ac075245e53a40d3803a80eb0d3c1ae80710316073c0268331015201d491b418b8de20d3c0c5875b0eb2504408581a70259062e0038a87007e1c141ae8195031606bc0bb81d1002602d45bf84c1099238ec6d28d5d1b3e104c6b241d1800e1bfc382818b0ada1bc418d83190b82068ca1884030f221324347801a835f01c40a980a9009a069e0848d38832b001c1ac834f032a17040d380fb0359069e37f86f106b217040d187b30f2a048c6cd4195950e1c141ae8b7f1b0d040602b810101750646077845902d1018602d806082fb02dc71d4143807a050a0b9c1091a79050e098814282cb3a44759843f1db504be0978143828201ea09bc04d015103de13582771ece38ea07ac05f02f9009e07a8043004e03a41e840f581f203d409b872d01ee050c01383d082b304a4054414d80e20134055411d899206ec882866b0052142400d40c389aa16cc96540c1809a00ec05480ab00ff01fc08e800480c30184061407d80c20302002c07d000901fe03f800480f701ec002408381060012098c131000904be0978004828308f4002413584920012099c235000901de03b800480eb01d4002412d89320012095c12b000900e601c8004807700ec002403d807a0012026c04d0009049e1ab819080931ee4024408f8d46023a042c5b5010904960a881d0800709fc001400d801a185204dc09b0a8104862d894ba823f1cec09a411b8c9e0062088c1e9003104367008018821701c48364109816e006203ec04d00f901fe026807e80f7013403d410782b20012082c223003101e602c8079090903b60b68d8481a73eac9858bc0801b00340ca40b981da07e2050c04f0265008603887b90d9a0082043c09d035d01be33582950d3500b65dc923f01590086027870a8033001c00c88971102042c08d85b10042034c40e8483000a05dc09340218216046c2d880a1023e04440378001020a055426280870aba006441c803f01c252540bb8005001e00b4010812127aa02e4083800b034d01be050811f0216157400c883900e204240ad806f020a44ac0bb8125000a053408d406f821600644408141037a001402c806e8143042c00c8881107201c491780b1021204148978177024a0384002806f81a6207408d4019914220440388111007e046c086811f098a04b4003810b0b620adc08480c70002065c08283bf02aa02840d3850d00de0014016809304d605cc00a8019015205dca5d80d3038e05920eed367012905ce01f81111142046c086811f000e042c15b8109025a031c0cb83bf034e16c4000810501421434037816f0aba05cc00e805929a2063c0f74173807e0444450811b021a047c003810b056e042409680c7032e0efc0d385b100020414050850d00de001403880a902ee52ec06981e502cb4d9c04a821a80df05bc038804d02ca04ac01d818900b601ba096c12d000e042a096c10d023e046c45082b7021204842ae85b103fa069c088803f000205bc0828c9d032e114c2e08202821b046c45084bf0242130c003810b021a069c0b98109246205440588104821b001c08581dd245e0422078c4cb0021008601084bf023d008644b811b107203840bb936701e201642c284c9022200fc03880c7037a065c02781050e8a44bc0aa81090042041c0c7828517ba16a4096810d0346067417485150f962c62101d41b036206d4051812d20a204f402b80ba83ff1324335801a817f02fc2c3402f855e02b2011c02f0045000625e800081af035c0004037806e000209ac135000102160428000832b0654000401b803600020c8c1910001002e005800083f752dc00041f391f20002004c001005e002208bc117000107be01781ee83e331c40004013802600020f3c6310001025604a800083cb4ea400041e3805e1e020efc3c30001076e017918683b345a400041d7805e07920eac02f0861073625980008397142c00041c9805e107a0e3d0b1000100460088000804b00bc01241c5805e0ed20e0c02f1209031e0638000837f00bc3b040ef81de0002039c073000106f691480008373075400041b78a5a00020d3c02f1dd5065e0178efa81b303640004193805e0b2a0c7ca2f00010636a768000831753840004189a9fe00020c2c33f0001060ea6f80008303293c000417fa7de00020bed28f000105b69cd800082d7418c0004169a28e00020b2d3910001057e9cc800082b34bd40004153a0be00020a7d15b000105269258000828f48740004145a57200020a1c02f252105069118000827f4824000413da17a000209cc2d3000104ce45e8000825340ec0004127a1f20002092d05d000102ae055800080af015c000405580aa0002090c02f1ded047e0178e22823700bc7784113805e35c2088c02f1add042e0178ef2821300bc7494107805e3be2082c02f1d6904061648000814b029400040fb805e1172078c02f1de903a601782ac81c70b3400040d3805e3bba062c02f0499030e0178252809b013400040c1805e093a056c0ad000102a60548000817713f400040b3830a0002051c1890001026e275800080f3139c000407189c2000202cc0590001019e5098067146900c6018807100f22e12048c16f021501e629a8b8e806300c450c40718a8a14e45c1403180622852013c02f004d016e00080570412) (ReplayFast.packedGroup 6 0xbc721407b8082014c04d80050996132400380630212006436d8517084a1dec66b40639c823cc47948ba71d4d012e3dc800700e2006404d804700c61ee402540058992001c002809c8097012c17b807b017d02763dc84fb019a0282002c071009a02a40a684cb0992001c3dc84f1033a06840458005007a03a40b593dd005a0c5c09140478082132c04d801900a601c404e804d015206f405584f1033a0684045851700da2b145688acd14162b1c3bf86db0daa15240b580468157026c020809d0032001c05587b901aa028403d80b88157026c02084c9013a1ee405584fb18f2033609681928157026c00387d5014301c402681890f72035427d80cd025a1ecc3758754813b132c2648019021208047204077831e00b2020c09b000e01c43dc804f02461ee404d801900a601dc055829300823ed4050809d01730bec17e8b7481431ee48b080ab016a02e4020800702121dec72080a126ce034a050c0071c7a38ec39d803f03a638e405080da817301c4026814d015206749ee40ab8e421ee439d8019007e01047da8bc10bbe027436d86d503263cf4050c751031d02760c58c8880ef1ee48b0809b00a61d643aa8391071e01dc020864b178201040968f95016a001c03887b90bbe027405080aa813b3e540e081172326027405d40ab800e01c404e80ad01560674834409d84b2096c05c801b1e0e156c09940778f721d64029829306a20d4c3aa873b000e01c4027809b007e01040968295006e01dc16081090849026e029803f0f72026c39d871f205e3e341c7809d01a2132407380b481a30d441a980190f2e00dc1fe818100da0f4a04ec0710526132c21c409b80a61ee4038800700c21ddc114809b05260ff41f383f902be039c34a84f102f2020406880e30c560272071c019007e01c43dc804d011602a40c4806d016614541e980e303250276084809d1c76390432f848b1c86079471c40e78f72026c0388329014e0a543c840a781360ff41f3815f07f20a4c3bb800700e21bbc394878f08ee197404e825b0299027600381091c76383c71e8e410986049407f8e031c7203e40d080e08137001c0388797194640442648477065202c40de879500b201343748109000238ec71e8e39017a380a044c1f10f2d020637486f30f2101ee7da84fa80cb3eac32584fa80c700b4403818280c34c1c2c480ac80a701c40298f6726f2018400a807b00ab067405440538032001c029803f00e21ee402a807b00c61cf4016804f027e063c26484f10f660d5416f86fd1f621af4293818d01020e3c03240818102042471d8e390916043a040c00700e201340458131015206f40738177024e3ca2031c063003101ee00c800700a601c43dc807b027e00b4031407b8032001c029803f00e21ee403d80a717961cf401691e705ee063c19b838f169d01ee03d87d90faa2f32032c39100c901ee00c800700a61ee403191e717a20bf4608406397a60bf46094055800e00fc03887b901de01ec226838b070e0dfc1c480550112026c03191e702c1018e5ab8a27177e3054031854f028603240408eda8137001c03887b90456177c264804e811300645a782fb17f501560d481a300aa02a203dc07101de001c029803f0f7201ec69e8e3d02d2063c2d981b7005a068c600407b80e203bc0038053007e1ee4084804d015206f40d1819f033602240b4818f00b600b403d8a9a81131cec39e81731ac5014e04d80530c3101ae18f8e0f02ae38c202ac0ef00aa015c02681091a7a05a423f933d070e0e2471880dd0c0e0f42030c0711ece4de400a819b0151014e03087b9000e065405881bd013a0074026806b02121e5c71e80890f3e014c7214195800e01843dc819507ea05620cac007013601c403080ef0f3a00fc3dc810102b21134075807302d2068c6b18d3d02e705542e3415980e21e5c80884c90cd611da039c03f00e202a4039815300aa01340b9836a80f7032403d803900d9026e038806101de00fc39d838b00cf04040b4406180c2019c5a98bcd05ee0062033c0610f962d2c17d801880c3026c39d803f00e2016c1c78061009a0562030c09b071e019c328806081372a342fb4067821207ec0038e3d0f3e007c721406581060064032806305ee019a032ca1100ca2d32006c04f00e2003404d80b4803f071c00f816a82bf0274214815e8307060c0b5415f82be027425a80a883170bdc5d54183803e0762066c183019a1f643e68d1e8307033464587bf1911046e00c811b1c8209bc770417b80263902099cf111e123c3c1478f048103020475041279c763af4792817b1d41039601e864681c704cc09a836a810b38fc71c8e3d1c86021472240d380e2013c0698122819300ec095807a814702c42658fbf00e201340a6803901523d9c059825704b600a421b801a813301c402680a9016606f40c4803d0286053401f8101037604f49c180290dee1cec55780c9025601ec3d080e703c2067407c408b807604ac0024077807e01c45578517024e05a203ac0e3014602b2017c65f0f3e13540458561111e03944718177005e026201fc03f0316065491781a6807f01c403a8183034e01340548331150e00fc0ce819b09f6070c03b8b8905fa2dba0c1c1af030612fc6c9418387562a1c01f86ff0de219d43c187990306335c3678d96835f2a1c01f84bf0306419c6c98d971ad2)) (q (ReplayFast.packedGroup 6 0xb2011c0c700e201340de81890b82023400380c9011605bc0968022806301c4003808b025a032402681890b821edc06380088047008c3db402f811a006413b811b1b2a050c09e402d809a06f40ba851700e202a40cc81770b82031c01f8007004e018c093802d00b604a41c7810307fa1ff2016c071010600c402f81e6805701c4012804d015202cc0a685c1001e023400c803f000e10cc0da813102560bc4013813c804b0424007401f9e5e16c479340159e6216c47944013803209dc2618f2f1d8241ac752400f80e210cc007922f099602c4009801f0292121c0518025036606c405680a9023205c400a80451ece09640f6810b000a00647558ec71e22027c772402582ee0086002922f0162028c0858eab1e5a10fc763401f800a01c400385c11d563cb479a8ec71e46079c28b8151017a1484289804d00aa2b82009c0050162132c91780e102ee004c2e081451d563cb47638097087e00e2007c005000e391469e8e3d018e17040bd801f00b206f47078e3b0b62003c0b58e42801f03840bb80df055e130c2ae8019007e10cc26a865f00420bdc007402189aa22bc46e8591030e147c2f98078801f20ec1b6800f12be052c206401f800a39142e080c702f638e40108e03003e38ec0028d3d0002383c0038e3d1c8a16c440e8121110605dc451809107ca38c200fc0050042380c71c8e450b82031c0bd84c3000e38f42ae8d3d00e210cc026814d0256032471d801f0152079c0da820901b216c429088af029605bc61f88a3060e38c2010c0051c7239142e080071c7a01c40658e3b03ce145c212924e803f013471d846d0151007601d804d025e0612005c1bb051a051a002c005003a002c135800d023613249af400d803212fc075811104da3b82005c00b000a09ac01f8071020201d4006873b005a05a41c781f4801b1ee4002826b0376003400e812300e201d40dd800b000a09ac3dc801f002a482c32b802501f64a8405283ed00e5007e3dc800504d606ec006800b1f8201c4054802b0346067c0cd80432526195c0ea400b800a09ac7e087b903760034005801f002a010c0f5801900e202a43dc81bd00da0084032819d07a500b639d838502d1007e002826b003e41e400587b9037600348b08021803a048a00fc00b0f72001413581bb001a00747f8812280170404002826b1f8200fc03887b901de002c00f8387000e05a407d80191a7a1bcc37b817f04ee15b40ff8d94803f01c407787b9000a09ac0dd8101003e00fc83c837f004a4414133800702d212c46c680ed1b321d046ca80211b11002e3dc800504d606ec005800d803e003421592da801700141358fc1002a010c005838b005701c4054801d037a068c0cd806d0c69002e03880a9003a00fc3dc81bd0346066c005806d00ca18d200ec777000a09ac03887b9000e00b4017801d0236007c0ef81ff0ab600ac71d8e431c7a07740428e39051e041a015c019000a09bc76d8edd1dc63acc2db84c50daa1e7c0aa857f1152228445b88970fc6030c3a2852103ed00763dc8005005a00bc0bf87b9000a00b4017826b007e01c408081bb0056007400a80370f1e07fc8828fd901e60fa48fc83dd014a03f484f834b035900de121807501021e440b48727278500ae3dc8005005a00bc121810100e201d4135800700c200fc05480b3005602040b3879102d211fc01b823f00da064c114819d0a2900ae3dc8005005a00bc121800709921e3c0ff8c350ada1bdc08e802b00dd00be003826b00e21e5c0e284c906523fec802920b037a0562016c00704d602c49bc817102b10036038800c8017001c39e8076800b014c03887b9000e0014077800b0a2e00b41f8819b034a06a407d882f015206e4044838b009a1e847928f070b660bca016c00b0a2e001400c800700a600fc3dc8047004e00b4020802f1c76109436d86d50b6e2b8c0318e430992047c14280490ed20fcc0538794808f01c40778019000e1ee414984cb016242040a9809701f620bc0278177034600e41c5808902ca087414b85df175d01060058517000a001c013802d084a2b9c017ce03007e01c4036815d037a02bc718805708fd00b6003800b00a600b47928ea10aba16cc067877f0ef63c1c14a8062805b002c28b80050032001c03885b7005a3a8c0ad851315c602dc0d18136805b16dc0058053174e00b475382950aba002c038800501de1ee407d8e990efe01442e981431d2100b65d3855d0b6e001c0058027000a014c3dc86750ef64ac4016844d1d3203a40288098805b01c40778007007e1ee40b4818f036e00b475481a30d59009e6c68d3d1ab62e9c6c4400b800a014c3dc807101de06fc917802f001619d49588041004e0f640e680470e761cf469e8d6302aa18d2023c44d00e203bc01f8066804f48bc0df80fb03ae20bc1aa8389000203240358026808348bc03880ef000e0fc40cd882f01c2032400481091c7638f406d8e3880171ee403880ef037e00bc02083f10336058c0eb800b015901063dc807101de06fc0178041033e0e24039404181f203740438aaf0176002e157922f0032001c01f87b9016a1324798808f1e7a002c011402f8352068c0d580dd01510016029809b0082130425784c90996011c002804b0b5e01ec0a7802f02123902017c019000e00fc03887b90db6042469e8e3d03c6383c3bd800b13ea) (q (ReplayFast.packedGroup 5 0xc13581c901ee04040dd80e50226002c0148141002d000e0068001003600b42638d891d7a157c48380031d41008e00e801b1e4e008c01784c700323b6c75e86d9006a087c0aa802b1f52024a017c00f1e51008e00d800f0dc5006e0038021003638f2010c0010145006e007802d001a390426180190aba38ec00d80531c72148423488af0066390c03486cf139d006e008800d00360004002800f1a7a03d402f818d022a4a74293806100b6013c3778701007a10942f78021026a1d4ca034021801e390400c8e3f10e2297a007c0c7000b00b40028021001d00160088001001a00dc0028023004b02cc0a18046800b00b4000804b04de131401a802f0126204444b8007004a001401c803b08d2022c02f8040805f00240aa81bd005d00b60bb8010803b0abc006401b80120122008c00900390036000814c80130134000c019016e00240078007245e00140048001008200ec05e80388013006400480f102fa002409c80f1000207cc02981091a7a38e471e85c100ba16c429080428013001c08581091c76000400c8009098638f471c8e430aba1484367865f09da014c4e74001803201640de8007007e03840bb80df055e02dc0b680090cea003471d800f1c7e38f4707843f020a1b642d88e0300020434718802b10b20f92000c5c108a605bc0288000801b03840598059037a00fc06f816d0996419c008800d008e2ef403e802d012a116400d825b008900fe05b849328221e9c00740098012042425f80c7001d00b6011802d000e48bc02a400b807e002a030c03f00fd0176038803f0321016e038803f0181015e01f80d6800b001479a4055800a0172029c07103cd014601f840c809f00fc3a3404b800a065a024c0710311011e01f813c800300045b8404580022d2a021c00118e501060028f22807700147554039800a3cb201bc0051b3900be0028ec6805b001479d402b80020bfa011c0051dc9007603880a8801f001472240098212001479f810b1c81000e01f801c8003001400c800f0046000c000802b1d5500060028d9d000e3cd403880011d8e3cb40aa8009112e0424026808b0152017c0174009898a0064450813b0a1a02dc038804d0256032405480f900b60362001c00500463674007803f00e200b4755816f00023c44001881108c60424772804d0192050c054805b0251000e0028f11000e3cd40468019006e3cfc0048f410d9e000a01bc897003207fc0e580b7000a001c79a8071009a02a40ee8f2d005f05dc2348f22805b003c011801900570bc4012c005000e3cd45d38f2c8047003c0468019007e01c421980c7004a01340a680a9016600ac017802305ee) (ReplayFast.packedGroup 3 0x400481bc800300140008003025a5042001c001000a00842e08003029601ac0368453025606d2001c01b001a002c00384c70005001e00780210002001408d8019000e018c00a80168007003c016801b00420004002800b02360064003800d0006004476e8eb320d616c400b8e908023003c016801b00420004002800b02360064003800d0d26206427180110026007c00bc0c900ae04040ed80308023007436c821f00550036005835706ce0314000800f0042001c064811b004d002e00080030016026400d82770031002e0078d95001a000401280108007003c0118f29003600440048001007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31684 : (runProg 6 (evenMask 217) (s31684,get4 s31684 0) p31684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h46 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z4727,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1548,Z5493,Z1548,Z1548⟩,⟨Z2632,Z6906,Z2632,Z2632⟩⟩,⟨⟨Z191,Z3642,Z191,Z191⟩,⟨(R Z1116 u21 21),(R Z5084 u120 120),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1814,(R Z5739 u120 120),Z1814,Z1814⟩,⟨Z2774,(R (R Z7135 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,(R Z5179 u120 120),Z1228,Z1228⟩,⟨(R u121 Z2093 121),(R Z5849 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7680,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4400,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1422 91),Z5381,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2354 46),Z6528,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u46 Z3175 46)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z4959,Z1005,Z1005⟩,⟨(R u91 Z1584 91),Z5552,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,Z6971,Z2656,Z2656⟩⟩,⟨⟨(R u8 Z308 8),Z3742,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1136,Z5106,Z1136,Z1136⟩,⟨(R u37 Z1879 37),(R Z5764 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2805 u120 120),(R (R (R Z7250 u34 34) u98 98) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4060,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨Z2175,Z5872,Z2175,Z2175⟩,⟨(R u121 Z2974 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4528,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u85 Z1482 85),(R Z5404 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2421,(R Z6636 u108 108),Z2421,Z2421⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R Z5017 u120 120),Z1031,Z1031⟩,⟨(R Z1632 u16 16),Z5632,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2676,(R (R Z6998 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z437 65),Z3776,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1181,Z5136,Z1181,Z1181⟩,⟨Z1905,Z5788,Z1905,Z1905⟩,⟨(R Z2853 u120 120),(R (R Z7358 u34 34) u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z665 u69 69),Z4156,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1363 27),Z5291,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2234,(R Z6076 u108 108),Z2234,Z2234⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7768 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4608 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1511,Z5442,Z1511,Z1511⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6768,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3268⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5064,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5713 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2706 37),Z7083,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z489,Z3823,Z489,Z489⟩,⟨Z1206,Z5157,Z1206,Z1206⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5818,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2885 u40 40),(R (R Z7528 u34 34) u98 98),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z692 u16 16),Z4288,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u91 Z1388 91),Z5338,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6254 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨Z1532,Z5472,Z1532,Z1532⟩,⟨Z2580,(R (R Z6844 u34 34) u98 98),Z2580,Z2580⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z4906,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1552,Z5498,Z1552,Z1552⟩,⟨Z2644,Z6916,Z2644,Z2644⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3649,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1124 85),Z5090,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1826,(R Z5748 u120 120),Z1826,Z1826⟩,⟨Z2778,Z7176,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1248 u72 72),(R Z5183 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2109 121),(R Z5853 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,(R (R Z7692 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z4428,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1426 91),(R Z5386 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2389,Z2389⟩,Z3193⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1013,Z4965,Z1013,Z1013⟩,⟨(R u91 Z1591 91),Z5559,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2660,Z6977,Z2660,Z2660⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3747,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1140,Z5112,Z1140,Z1140⟩,⟨(R u37 Z1888 37),Z5774,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2813,(R (R Z7255 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u80 Z596 80),Z4088,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1331,Z5216,Z1331,Z1331⟩,⟨(R Z2220 u108 108),(R (R Z5992 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7751 u34 34) u98 98) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4544,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1496,(R Z5412 u120 120),Z1496,Z1496⟩,⟨Z2431,Z6714,Z2431,Z2431⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,Z5023,Z1035,Z1035⟩,⟨Z1641,Z5669,Z1641,Z1641⟩,⟨Z2683,Z7005,Z2683,Z2683⟩⟩,⟨⟨Z455,Z3786,Z455,Z455⟩,⟨(R u85 Z1186 85),Z5140,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5798 u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2857 u120 120),(R Z7378 u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z4172,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1372 27),(R Z5308 u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2238,Z6100,Z2238,Z2238⟩,⟨Z3074,(R Z7831 u108 108),Z3074,Z3074⟩⟩,⟨⟨Z898,Z4621,Z898,Z898⟩,⟨Z1515,Z5455,Z1515,Z1515⟩,⟨(R u121 Z2523 121),Z6778,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3272⟩⟩,⟨⟨⟨Z161,Z3591,Z161,Z161⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5069 u120 120),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5719,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z7108 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z498,Z3830,Z498,Z498⟩,⟨Z1210,Z5162,Z1210,Z1210⟩,⟨(R u101 Z1998 101),Z5822,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2930 121),Z7565,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z703,Z4304,Z703,Z703⟩,⟨(R u91 Z1392 91),(R Z5359 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R (R Z6362 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨Z1536,(R Z5477 u120 120),Z1536,Z1536⟩,⟨Z2589,(R Z6864 u108 108),Z2589,Z2589⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z977 91),Z4937,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1559 27),(R Z5504 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2648,Z6928,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z262 8),Z3663,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u85 Z1128 85),Z5095,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1843 u40 40),Z5752,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2796,(R (R Z7205 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5187 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u46 Z2129 46),(R Z5859 u120 120),(R u46 Z2129 46),(R u46 Z2129 46)⟩,⟨(R u57 Z2950 57),(R (R Z7696 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4460,Z765,Z765⟩,⟨(R u91 Z1430 91),(R Z5393 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z6556 u34 34) u98 98),Z2404,Z2404⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1021,Z5000,Z1021,Z1021⟩,⟨(R u91 Z1598 91),Z5587,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2664,(R (R Z6982 u34 34) u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z354 8),Z3753,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1158,Z5116,Z1158,Z1158⟩,⟨(R u101 Z1892 101),(R Z5779 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2827,Z7308,Z2827,Z2827⟩⟩,⟨⟨(R u80 Z608 80),Z4116,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1348,Z5221,Z1348,Z1348⟩,⟨Z2225,Z6040,Z2225,Z2225⟩,⟨(R u121 Z2982 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4576 u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1503,Z5417,Z1503,Z1503⟩,⟨(R u46 Z2436 46),Z6722,(R u46 Z2436 46),(R u46 Z2436 46)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,(R Z5032 u120 120),Z1039,Z1039⟩,⟨Z1647,Z5678,Z1647,Z1647⟩,⟨Z2693,(R Z7021 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,⟨(R u85 Z1190 85),Z5146,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1970 37),Z5804,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2864,(R (R Z7502 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u46 Z678 46),Z4188,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1379 91),Z5322,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2243,(R (R Z6130 u34 34) u98 98),Z2243,Z2243⟩,Z3093⟩,⟨⟨Z906,(R Z4636 u120 120),Z906,Z906⟩,⟨Z1520,Z5462,Z1520,Z1520⟩,⟨Z2554,Z6824,Z2554,Z2554⟩,Z3276⟩⟩,⟨⟨⟨Z177,Z3602,Z177,Z177⟩,⟨Z1108,Z5073,Z1108,Z1108⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7117,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨(R u8 Z1215 8),Z5169,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 Z2048 104),Z5838,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2934 121),(R (R (R Z7645 u34 34) u98 98) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4344,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u27 Z1397 27),Z5366,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2342 46),(R Z6468 u108 108),(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R u121 Z3144 121)⟩,⟨⟨Z929,Z4704,Z929,Z929⟩,⟨Z1540,Z5481,Z1540,Z1540⟩,⟨(R Z2593 u98 98),Z6877,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4945,Z985,Z985⟩,⟨(R u27 Z1566 27),Z5508,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2652,(R (R Z6949 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3670,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1132,Z5100,Z1132,Z1132⟩,⟨(R u104 Z1863 104),Z5758,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2801 u120 120),(R (R Z7238 u34 34) u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z565,Z3888,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5191,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z5865 u120 120),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 Z2954 57),(R (R (R Z7734 u34 34) u98 98) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4508,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1470,Z5400,Z1470,Z1470⟩,⟨Z2414,(R (R Z6564 u34 34) u98 98),Z2414,Z2414⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5009,Z1027,Z1027⟩,⟨Z1628,Z5618,Z1628,Z1628⟩,⟨Z2668,(R (R Z6992 u34 34) u98 98),Z2668,Z2668⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3757,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u85 Z1176 85),Z5132,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),(R Z5784 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,(R (R Z7343 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨Z640,Z4144,Z640,Z640⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨Z2230,(R (R Z6062 u34 34) u98 98),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7764 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4595,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1507,Z5431,Z1507,Z1507⟩,⟨(R (R Z2460 u16 16) u40 40),Z6730,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),Z5044,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u80 Z1651 80),Z5699,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2698 u120 120),Z7033,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z483,Z3817,Z483,Z483⟩,⟨Z1201,Z5152,Z1201,Z1201⟩,⟨(R u37 Z1974 37),(R Z5813 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2872,(R (R Z7522 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z688,Z4268,Z688,Z688⟩,⟨(R u91 Z1383 91),Z5326,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2249,(R (R Z6194 u34 34) u98 98),Z2249,Z2249⟩,(R Z3101 u108 108)⟩,⟨⟨Z911,(R Z4659 u120 120),Z911,Z911⟩,⟨Z1528,Z5467,Z1528,Z1528⟩,⟨(R Z2567 u34 34),(R Z6832 u108 108),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3280⟩⟩,⟨⟨⟨Z187,Z3616,Z187,Z187⟩,⟨Z1112,Z5079,Z1112,Z1112⟩,⟨Z1801,(R Z5734 u120 120),Z1801,Z1801⟩,⟨Z2764,(R (R (R Z7130 u34 34) u98 98) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨Z1219,Z5175,Z1219,Z1219⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R Z5843 u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨(R u121 Z2938 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z739,Z4368,Z739,Z739⟩,⟨(R u27 Z1401 27),Z5376,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2350 46),(R (R Z6496 u34 34) u98 98),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u46 Z3166 46)⟩,⟨⟨Z933,(R Z4719 u120 120),Z933,Z933⟩,⟨Z1544,Z5487,Z1544,Z1544⟩,⟨Z2618,(R (R Z6891 u34 34) u98 98),Z2618,Z2618⟩,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1549,Z5494,Z1549,Z1549⟩,⟨Z2639,(R (R Z6907 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R Z192 u72 72),Z3644,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1119 u21 21),Z5085,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1815,Z5740,Z1815,Z1815⟩,⟨Z2775,(R (R Z7136 u34 34) u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1229,Z5180,Z1229,Z1229⟩,⟨(R u121 Z2096 121),Z5850,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7681,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4408 u120 120),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1423 91),Z5382,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2355 46),(R (R Z6534 u34 34) u98 98),(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R Z4962 u120 120),Z1008,Z1008⟩,⟨(R u91 Z1585 91),Z5553,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2657,(R (R Z6972 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨Z326,Z3743,Z326,Z326⟩,⟨Z1137,Z5108,Z1137,Z1137⟩,⟨(R u37 Z1882 37),Z5765,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2806,(R (R Z7252 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z591 u16 16),Z4068,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1324,Z5213,Z1324,Z1324⟩,⟨Z2193,Z5956,Z2193,Z2193⟩,⟨(R u121 Z2975 121),(R (R Z7740 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4532,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u85 Z1487 85),Z5405,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2427,(R Z6640 u108 108),Z2427,Z2427⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5020,Z1032,Z1032⟩,⟨Z1634,Z5653,Z1634,Z1634⟩,⟨Z2677,(R (R Z6999 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z3778,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1182,Z5137,Z1182,Z1182⟩,⟨(R u46 (R u37 Z1913 37) 46),Z5789,(R u46 (R u37 Z1913 37) 46),(R u46 (R u37 Z1913 37) 46)⟩,⟨(R Z2854 u120 120),(R (R Z7359 u34 34) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z666 u69 69),Z4160,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1364 27),Z5292,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨Z3052,(R Z7826 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨Z1512,Z5443,Z1512,Z1512⟩,⟨(R u57 Z2490 57),(R (R Z6769 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3269⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3570,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5065,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5714,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2708 37),Z7084,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z491,Z3824,Z491,Z491⟩,⟨(R u8 Z1207 8),Z5158,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1995 101),(R Z5819 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),(R (R Z7529 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4292,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1389 91),(R Z5348 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),(R (R Z6256 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z921,(R Z4679 u120 120),Z921,Z921⟩,⟨Z1533,Z5473,Z1533,Z1533⟩,⟨Z2582,(R (R Z6845 u34 34) u98 98),Z2582,Z2582⟩,Z3285⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),Z4910,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1553,(R Z5499 u120 120),Z1553,Z1553⟩,⟨Z2645,Z6920,Z2645,Z2645⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3651,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1125 85),Z5091,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1827,(R Z5749 u120 120),Z1827,Z1827⟩,⟨Z2779,Z7177,Z2779,Z2779⟩⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),Z5184,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2112,Z5854,Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R (R Z7693 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4436,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1427 91),Z5387,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R (R Z6550 u34 34) u98 98),Z2392,Z2392⟩,Z3197⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z1014,Z4988,Z1014,Z1014⟩,⟨(R u91 Z1592 91),(R Z5568 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,Z6978,Z2661,Z2661⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3749,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1141,Z5113,Z1141,Z1141⟩,⟨(R u101 Z1889 101),(R Z5775 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2815,(R (R Z7256 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z602 80),Z4092,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1344,Z5217,Z1344,Z1344⟩,⟨(R Z2221 u108 108),Z6012,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z7752 u34 34) u98 98) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4548,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1500,(R Z5413 u120 120),Z1500,Z1500⟩,⟨Z2432,Z6715,Z2432,Z2432⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1036,(R Z5025 u120 120),Z1036,Z1036⟩,⟨(R u80 Z1642 80),Z5671,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2687,Z7008,Z2687,Z2687⟩⟩,⟨⟨Z459,Z3787,Z459,Z459⟩,⟨(R u85 Z1187 85),Z5141,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5799,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2860,(R Z7379 u108 108),Z2860,Z2860⟩⟩,⟨⟨Z671,(R Z4176 u120 120),Z671,Z671⟩,⟨(R u27 Z1374 27),Z5316,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2239,Z6124,Z2239,Z2239⟩,⟨Z3075,Z7845,Z3075,Z3075⟩⟩,⟨⟨Z901,Z4624,Z901,Z901⟩,⟨Z1516,Z5457,Z1516,Z1516⟩,⟨(R u121 Z2529 121),(R (R Z6796 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩⟩,⟨⟨⟨Z165,Z3593,Z165,Z165⟩,⟨Z1095,Z5070,Z1095,Z1095⟩,⟨Z1765,(R Z5721 u120 120),Z1765,Z1765⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7111 u108 108),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z499,Z3832,Z499,Z499⟩,⟨(R u8 Z1211 8),Z5163,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1999 101),(R Z5824 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2931 121),(R (R Z7633 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z705,Z4308,Z705,Z705⟩,⟨(R u91 Z1393 91),Z5360,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R (R Z6364 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z925,Z4692,Z925,Z925⟩,⟨Z1537,Z5478,Z1537,Z1537⟩,⟨(R Z2590 u98 98),(R Z6868 u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z979 91),Z4941,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1560 27),(R Z5505 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2649,Z6931,Z2649,Z2649⟩⟩,⟨⟨Z272,Z3665,Z272,Z272⟩,⟨(R u85 Z1129 85),Z5096,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 Z1850 104),Z5754,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2797,(R (R Z7228 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),Z3884,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5188 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u46 Z2130 46),Z5860,(R u46 Z2130 46),(R u46 Z2130 46)⟩,⟨(R u57 Z2951 57),(R Z7698 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,Z4464,Z768,Z768⟩,⟨Z1446,Z5394,Z1446,Z1446⟩,⟨Z2406,(R (R Z6558 u34 34) u98 98),Z2406,Z2406⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1022,Z5001,Z1022,Z1022⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2665,Z6983,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z356 8),Z3754,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1172 u21 21),Z5127,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1894 101),Z5780,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,(R (R Z7310 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R Z615 u108 108),Z4128,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1350,Z5257,Z1350,Z1350⟩,⟨Z2226,Z6056,Z2226,Z2226⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7761 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4584,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1504,Z5420,Z1504,Z1504⟩,⟨(R u46 Z2438 46),(R Z6724 u108 108),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z5033,Z1040,Z1040⟩,⟨(R u80 Z1648 80),Z5691,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2694 u120 120),Z7027,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z480,Z3811,Z480,Z480⟩,⟨Z1193,Z5147,Z1193,Z1193⟩,⟨(R u37 Z1971 37),Z5805,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2866,Z7509,Z2866,Z2866⟩⟩,⟨⟨Z679,Z4212,Z679,Z679⟩,⟨(R u91 Z1380 91),(R Z5323 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2244,(R (R Z6131 u34 34) u98 98),Z2244,Z2244⟩,Z3096⟩,⟨⟨Z908,Z4640,Z908,Z908⟩,⟨Z1521,Z5463,Z1521,Z1521⟩,⟨(R Z2562 u34 34),Z6827,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3277⟩⟩,⟨⟨⟨Z181,Z3613,Z181,Z181⟩,⟨Z1109,Z5074,Z1109,Z1109⟩,⟨Z1788,Z5725,Z1788,Z1788⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7118 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z505,Z3858,Z505,Z505⟩,⟨Z1216,Z5171,Z1216,Z1216⟩,⟨(R (R u104 Z2058 104) u120 120),(R Z5839 u120 120),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨(R u121 Z2935 121),(R (R Z7647 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z714,(R Z4356 u120 120),Z714,Z714⟩,⟨(R u27 Z1398 27),(R Z5369 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2345 46),Z6474,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R u121 Z3150 121)⟩,⟨⟨Z930,(R Z4712 u120 120),Z930,Z930⟩,⟨Z1541,(R Z5484 u120 120),Z1541,Z1541⟩,⟨Z2594,Z6882,Z2594,Z2594⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4956,Z989,Z989⟩,⟨(R u27 Z1571 27),(R Z5538 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2653,(R Z6952 u108 108),Z2653,Z2653⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3716,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1133,Z5101,Z1133,Z1133⟩,⟨(R (R Z1868 u98 98) u108 108),Z5760,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2802 u120 120),Z7244,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z580,Z3890,Z580,Z580⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5192,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z5869 u120 120),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z2955 57),(R (R Z7736 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4516,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u85 Z1475 85),Z5401,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2415,(R (R Z6566 u34 34) u98 98),Z2415,Z2415⟩,(R Z3210 u110 110)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,Z5010,Z1028,Z1028⟩,⟨(R Z1629 u16 16),Z5619,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2672,(R (R (R Z6994 u34 34) u98 98) u108 108),Z2672,Z2672⟩⟩,⟨⟨Z406,Z3762,Z406,Z406⟩,⟨(R u85 Z1177 85),Z5133,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1899 101),(R Z5785 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2847,(R (R Z7353 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨Z643,Z4148,Z643,Z643⟩,⟨Z1356,Z5278,Z1356,Z1356⟩,⟨Z2231,(R (R Z6063 u34 34) u98 98),Z2231,Z2231⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7765 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4596,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1508,Z5432,Z1508,Z1508⟩,⟨(R u104 Z2469 104),Z6737,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1072 85),Z5045,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u80 Z1652 80),(R Z5702 u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2699 u120 120),(R (R Z7043 u34 34) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z484,Z3818,Z484,Z484⟩,⟨Z1202,(R Z5153 u120 120),Z1202,Z1202⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5814,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2874,(R (R (R Z7524 u34 34) u98 98) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u46 Z689 46),Z4272,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1384 91),Z5329,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R (R Z6196 u34 34) u98 98),Z2276,Z2276⟩,(R Z3102 u108 108)⟩,⟨⟨Z913,(R Z4660 u120 120),Z913,Z913⟩,⟨Z1529,(R Z5469 u120 120),Z1529,Z1529⟩,⟨Z2568,(R (R Z6839 u34 34) u98 98),Z2568,Z2568⟩,Z3281⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3617,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1113,Z5081,Z1113,Z1113⟩,⟨Z1811,Z5735,Z1811,Z1811⟩,⟨Z2766,(R (R Z7132 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨(R u8 Z1220 8),Z5176,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z5845,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u121 Z2939 121),(R (R Z7651 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z748 u16 16),Z4372,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1403 27),Z5377,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2351 46),Z6500,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u46 Z3172 46)⟩,⟨⟨Z934,(R Z4720 u120 120),Z934,Z934⟩,⟨Z1545,(R Z5490 u120 120),Z1545,Z1545⟩,⟨Z2621,Z6896,Z2621,Z2621⟩,(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1550,(R Z5495 u120 120),Z1550,Z1550⟩,⟨Z2641,Z6908,Z2641,Z2641⟩⟩,⟨⟨(R Z193 u72 72),Z3645,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1122 85),Z5086,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1817,Z5742,Z1817,Z1817⟩,⟨Z2776,(R Z7157 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u27 Z531 27),Z3873,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,Z5181,Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z5851,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),(R (R Z7688 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4412,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1424 91),Z5383,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R Z6536 u34 34) u98 98),Z2382,Z2382⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1010,Z4963,Z1010,Z1010⟩,⟨(R u91 Z1586 91),(R Z5555 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2658,Z6973,Z2658,Z2658⟩⟩,⟨⟨Z343,Z3745,Z343,Z343⟩,⟨Z1138,Z5109,Z1138,Z1138⟩,⟨(R u37 Z1883 37),Z5767,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2808,(R (R Z7253 u34 34) u98 98),Z2808,Z2808⟩⟩,⟨⟨(R u80 Z592 80),Z4080,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1329,Z5214,Z1329,Z1329⟩,⟨(R Z2217 u108 108),Z5988,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7749 u34 34) u98 98) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4536,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u85 Z1488 85),(R Z5408 u120 120),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2429,(R Z6642 u108 108),Z2429,Z2429⟩,Z3245⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z1033,Z5021,Z1033,Z1033⟩,⟨(R u80 Z1635 80),(R Z5659 u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2681,(R (R Z7000 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z443 65),Z3783,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,Z5138,Z1183,Z1183⟩,⟨(R u46 (R u37 Z1914 37) 46),Z5793,(R u46 (R u37 Z1914 37) 46),(R u46 (R u37 Z1914 37) 46)⟩,⟨(R Z2855 u120 120),(R (R Z7360 u34 34) u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4164,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1365 27),Z5296,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2236,Z6088,Z2236,Z2236⟩,⟨Z3069,(R Z7829 u108 108),Z3069,Z3069⟩⟩,⟨⟨Z894,Z4616,Z894,Z894⟩,⟨Z1513,Z5452,Z1513,Z1513⟩,⟨(R u121 Z2516 121),(R Z6772 u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3270⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3572,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5066,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5716,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z495,Z3828,Z495,Z495⟩,⟨Z1208,Z5159,Z1208,Z1208⟩,⟨(R u101 Z1996 101),Z5820,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2916 57),(R (R Z7530 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4296,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1390 91),Z5350,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R Z6266 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z922,(R Z4680 u120 120),Z922,Z922⟩,⟨Z1534,Z5474,Z1534,Z1534⟩,⟨Z2585,(R (R Z6846 u34 34) u98 98),Z2585,Z2585⟩,Z3288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z4911,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1554 27),Z5500,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,Z6921,Z2646,Z2646⟩⟩,⟨⟨Z247,Z3658,Z247,Z247⟩,⟨(R u85 Z1126 85),Z5092,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1828,Z5750,Z1828,Z1828⟩,⟨Z2784,(R (R Z7178 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5185,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2117,(R Z5857 u120 120),Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R (R Z7694 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4440,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1428 91),Z5388,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z6552 u34 34) u98 98),Z2401,Z2401⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,Z4989,Z1016,Z1016⟩,⟨(R u91 Z1596 91),(R Z5581 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,Z6979,Z2662,Z2662⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3750,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1147,Z5114,Z1147,Z1147⟩,⟨(R u101 Z1890 101),Z5776,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2817,(R Z7277 u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z603 80),(R Z4108 u120 120),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1345,(R Z5218 u120 120),Z1345,Z1345⟩,⟨Z2222,Z6032,Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R (R (R Z7753 u34 34) u98 98) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4552,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1501,(R Z5414 u120 120),Z1501,Z1501⟩,⟨Z2433,Z6720,Z2433,Z2433⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z5026,Z1037,Z1037⟩,⟨(R u80 Z1644 80),Z5673,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2688,(R Z7017 u108 108),Z2688,Z2688⟩⟩,⟨⟨Z471,Z3794,Z471,Z471⟩,⟨(R u85 Z1188 85),(R Z5144 u120 120),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1941 101),Z5800,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2861,(R Z7382 u108 108),Z2861,Z2861⟩⟩,⟨⟨Z676,Z4180,Z676,Z676⟩,⟨(R u27 Z1377 27),Z5317,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2240,Z6128,Z2240,Z2240⟩,⟨Z3076,Z7850,Z3076,Z3076⟩⟩,⟨⟨Z904,Z4632,Z904,Z904⟩,⟨Z1517,(R Z5460 u120 120),Z1517,Z1517⟩,⟨Z2537,Z6805,Z2537,Z2537⟩,Z3274⟩⟩,⟨⟨⟨Z175,Z3596,Z175,Z175⟩,⟨Z1106,Z5071,Z1106,Z1106⟩,⟨Z1773,Z5722,Z1773,Z1773⟩,⟨(R u101 Z2738 101),Z7113,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z500,Z3837,Z500,Z500⟩,⟨(R u8 Z1213 8),Z5164,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2000 101),(R Z5832 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),Z7640,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4312,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1394,Z5361,Z1394,Z1394⟩,⟨(R Z2325 u110 110),(R (R Z6454 u34 34) u98 98),(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u121 Z3142 121)⟩,⟨⟨Z926,(R Z4696 u120 120),Z926,Z926⟩,⟨Z1538,Z5479,Z1538,Z1538⟩,⟨(R Z2591 u98 98),Z6874,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z4943,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1564 27),Z5506,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2650,Z6947,Z2650,Z2650⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3666,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),(R Z5098 u120 120),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 Z1851 104),Z5755,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2799,Z7234,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z557 91),Z3885,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5189 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5861,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2952 57),(R Z7714 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,Z4468,Z770,Z770⟩,⟨Z1447,Z5397,Z1447,Z1447⟩,⟨Z2407,(R (R Z6560 u34 34) u98 98),Z2407,Z2407⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5002,Z1025,Z1025⟩,⟨Z1621,Z5598,Z1621,Z1621⟩,⟨Z2666,(R Z6985 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z359 8),Z3755,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1173,Z5129,Z1173,Z1173⟩,⟨(R u101 Z1895 101),Z5782,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,(R (R Z7333 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z2227,Z6060,Z2227,Z2227⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7762 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4588,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1505,Z5424,Z1505,Z1505⟩,⟨Z2441,Z6726,Z2441,Z2441⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,Z5039,Z1041,Z1041⟩,⟨(R u80 Z1649 80),Z5695,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2695 u120 120),Z7028,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z481,Z3814,Z481,Z481⟩,⟨Z1194,Z5149,Z1194,Z1194⟩,⟨(R u37 Z1972 37),(R Z5811 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2868,(R (R Z7512 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u46 Z680 46),(R Z4240 u120 120),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1381 91),Z5324,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2245,(R (R Z6132 u34 34) u98 98),Z2245,Z2245⟩,(R Z3099 u108 108)⟩,⟨⟨Z909,Z4644,Z909,Z909⟩,⟨Z1526,Z5464,Z1526,Z1526⟩,⟨Z2563,(R (R Z6829 u34 34) u98 98),Z2563,Z2563⟩,Z3278⟩⟩,⟨⟨⟨Z182,Z3614,Z182,Z182⟩,⟨Z1110,Z5077,Z1110,Z1110⟩,⟨Z1791,(R Z5728 u120 120),Z1791,Z1791⟩,⟨Z2753,(R Z7121 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨(R u8 Z1217 8),Z5172,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5840,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2936 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4360,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1399 27),Z5371,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2347 46),Z6476,(R u46 Z2347 46),(R u46 Z2347 46)⟩,Z3155⟩,⟨⟨Z931,(R Z4715 u120 120),Z931,Z931⟩,⟨Z1542,Z5485,Z1542,Z1542⟩,⟨Z2600,Z6885,Z2600,Z2600⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4957,Z1001,Z1001⟩,⟨(R u27 Z1572 27),Z5542,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2654,Z6954,Z2654,Z2654⟩⟩,⟨⟨(R Z298 u69 69),Z3727,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1134,Z5103,Z1134,Z1134⟩,⟨(R u37 Z1875 37),Z5761,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2803 u120 120),Z7245,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z3891,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5204 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z5870 u120 120),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2956 57),(R (R Z7737 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4520,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1476,Z5402,Z1476,Z1476⟩,⟨Z2418,(R (R Z6568 u34 34) u98 98),Z2418,Z2418⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3445,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5011,Z1029,Z1029⟩,⟨(R Z1630 u16 16),Z5623,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2673,(R (R Z6996 u34 34) u98 98),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1178 85),(R Z5134 u120 120),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1901 101),Z5786,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,(R (R (R Z7355 u34 34) u98 98) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,⟨Z1357,Z5283,Z1357,Z1357⟩,⟨Z2232,(R (R Z6064 u34 34) u98 98),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7766 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4604,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1509,Z5434,Z1509,Z1509⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z6738 u34 34) u98 98),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1077 85),(R Z5051 u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1654,(R Z5703 u120 120),Z1654,Z1654⟩,⟨Z2700,Z7057,Z2700,Z2700⟩⟩,⟨⟨Z485,Z3820,Z485,Z485⟩,⟨Z1203,Z5154,Z1203,Z1203⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5815,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2877,(R (R Z7526 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u46 Z690 46),Z4280,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1385 91),Z5333,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6206 u108 108),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R Z3103 u108 108)⟩,⟨⟨Z914,Z4664,Z914,Z914⟩,⟨Z1530,Z5470,Z1530,Z1530⟩,⟨Z2574,(R (R (R Z6841 u34 34) u98 98) u108 108),Z2574,Z2574⟩,Z3282⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3619,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1114,Z5082,Z1114,Z1114⟩,⟨Z1812,Z5736,Z1812,Z1812⟩,⟨Z2768,(R (R Z7133 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,⟨(R u8 Z1221 8),Z5177,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),(R Z5847 u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u121 Z2940 121),(R Z7669 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4380,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1404 27),(R Z5378 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2352 46),(R Z6508 u108 108),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3173⟩,⟨⟨Z935,Z4723,Z935,Z935⟩,⟨Z1546,Z5491,Z1546,Z1546⟩,⟨Z2626,Z6901,Z2626,Z2626⟩,(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z964 91),Z4905,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1551,Z5496,Z1551,Z1551⟩,⟨Z2642,Z6912,Z2642,Z2642⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3647,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1123 85),Z5089,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,(R Z5747 u120 120),Z1818,Z1818⟩,⟨Z2777,Z7163,Z2777,Z2777⟩⟩,⟨⟨(R u91 Z541 91),Z3874,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,Z5182,Z1238,Z1238⟩,⟨(R u121 Z2106 121),Z5852,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7690 u34 34) u98 98) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4420,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1425 91),Z5384,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2388,Z2388⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3399,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1011,Z4964,Z1011,Z1011⟩,⟨(R u91 Z1590 91),Z5556,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2659,(R Z6975 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3746,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1139,(R Z5111 u120 120),Z1139,Z1139⟩,⟨(R u37 Z1885 37),Z5773,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2811,(R (R Z7254 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z593,Z4087,Z593,Z593⟩,⟨Z1330,Z5215,Z1330,Z1330⟩,⟨(R Z2219 u108 108),(R (R Z5990 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7750 u34 34) u98 98) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z816 80),(R Z4540 u120 120),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u85 Z1493 85),Z5409,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2430,(R Z6644 u108 108),Z2430,Z2430⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z5022,Z1034,Z1034⟩,⟨(R u80 Z1640 80),Z5660,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2682,Z7004,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z450 65),Z3784,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1184,Z5139,Z1184,Z1184⟩,⟨(R u37 Z1915 37),Z5796,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2856 u120 120),(R (R Z7361 u34 34) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4168,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1371 27),(R Z5299 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨Z3073,(R Z7830 u108 108),Z3073,Z3073⟩⟩,⟨⟨Z896,Z4620,Z896,Z896⟩,⟨Z1514,Z5454,Z1514,Z1514⟩,⟨(R u121 Z2519 121),Z6776,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3271⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3589,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5067,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5718,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2732 101),(R Z7088 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z497,Z3829,Z497,Z497⟩,⟨(R u8 Z1209 8),(R Z5161 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1997 101),Z5821,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2929 57),(R Z7549 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4300 u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1391 91),Z5358,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),Z6280,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z923,Z4684,Z923,Z923⟩,⟨Z1535,Z5475,Z1535,Z1535⟩,⟨(R Z2588 u98 98),(R (R Z6847 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z4915,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1558 27),(R Z5503 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2647,(R (R Z6922 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z261 8),Z3661,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1127 85),Z5093,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1838,Z5751,Z1838,Z1838⟩,⟨Z2788,Z7187,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5186,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u46 Z2118 46),(R Z5858 u120 120),(R u46 Z2118 46),(R u46 Z2118 46)⟩,⟨(R u57 Z2949 57),(R (R Z7695 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z761,(R Z4456 u120 120),Z761,Z761⟩,⟨(R u91 Z1429 91),Z5390,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z6554 u34 34) u98 98),Z2403,Z2403⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z4999,Z1018,Z1018⟩,⟨(R u91 Z1597 91),(R Z5582 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2663,Z6981,Z2663,Z2663⟩⟩,⟨⟨(R Z352 u69 69),Z3752,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z5778,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2819,Z7289,Z2819,Z2819⟩⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,⟨Z1347,Z5219,Z1347,Z1347⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨(R u121 Z2981 121),(R (R Z7759 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4564,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1502,Z5415,Z1502,Z1502⟩,⟨Z2435,(R (R Z6721 u34 34) u98 98),Z2435,Z2435⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5029,Z1038,Z1038⟩,⟨(R u80 Z1646 80),Z5677,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2689,(R Z7019 u108 108),Z2689,Z2689⟩⟩,⟨⟨Z475,Z3799,Z475,Z475⟩,⟨(R u85 Z1189 85),Z5145,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1969 37),(R Z5803 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2863,Z7501,Z2863,Z2863⟩⟩,⟨⟨Z677,Z4184,Z677,Z677⟩,⟨(R u91 Z1378 91),Z5320,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,(R (R Z6129 u34 34) u98 98),Z2242,Z2242⟩,Z3077⟩,⟨⟨Z905,(R Z4633 u120 120),Z905,Z905⟩,⟨Z1519,Z5461,Z1519,Z1519⟩,⟨Z2541,(R (R Z6819 u34 34) u98 98),Z2541,Z2541⟩,Z3275⟩⟩,⟨⟨⟨Z176,Z3598,Z176,Z176⟩,⟨Z1107,Z5072,Z1107,Z1107⟩,⟨Z1786,Z5723,Z1786,Z1786⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7116,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨Z1214,Z5165,Z1214,Z1214⟩,⟨(R u104 Z2042 104),(R Z5834 u120 120),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2933 121),(R (R Z7643 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4328,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1395 27),Z5364,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2341 46),(R (R Z6456 u34 34) u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R u121 Z3143 121)⟩,⟨⟨Z927,Z4700,Z927,Z927⟩,⟨Z1539,Z5480,Z1539,Z1539⟩,⟨(R Z2592 u98 98),Z6875,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4944,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1565 27),Z5507,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,Z6948,Z2651,Z2651⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3668,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z5099,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1854,(R Z5757 u120 120),Z1854,Z1854⟩,⟨(R Z2800 u120 120),Z7237,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3886,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5190,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z5863 u120 120),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2953 57),(R Z7716 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z776,Z4504,Z776,Z776⟩,⟨(R Z1469 u21 21),(R Z5399 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2411,(R (R Z6562 u34 34) u98 98),Z2411,Z2411⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,Z5003,Z1026,Z1026⟩,⟨(R Z1627 u16 16),Z5616,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2667,Z6988,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z365 8),Z3756,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u85 Z1175 85),Z5131,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1896 101),(R Z5783 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2831,Z7342,Z2831,Z2831⟩⟩,⟨⟨Z621,Z4140,Z621,Z621⟩,⟨Z1354,Z5268,Z1354,Z1354⟩,⟨Z2229,(R (R Z6061 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7763 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z830,Z4592,Z830,Z830⟩,⟨Z1506,(R Z5427 u120 120),Z1506,Z1506⟩,⟨(R u46 Z2447 46),Z6727,(R u46 Z2447 46),(R u46 Z2447 46)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1069 85),Z5040,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1650,(R Z5698 u120 120),Z1650,Z1650⟩,⟨(R Z2696 u120 120),Z7030,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z482,Z3816,Z482,Z482⟩,⟨Z1199,Z5151,Z1199,Z1199⟩,⟨(R u37 Z1973 37),(R Z5812 u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2870,Z7519,Z2870,Z2870⟩⟩,⟨⟨(R u46 Z681 46),Z4264,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1382 91),Z5325,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2248,Z6152,Z2248,Z2248⟩,Z3100⟩,⟨⟨Z910,Z4645,Z910,Z910⟩,⟨Z1527,Z5465,Z1527,Z1527⟩,⟨(R Z2564 u34 34),Z6830,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3279⟩⟩,⟨⟨⟨Z183,Z3615,Z183,Z183⟩,⟨Z1111,Z5078,Z1111,Z1111⟩,⟨Z1799,Z5732,Z1799,Z1799⟩,⟨Z2757,(R (R Z7128 u34 34) u98 98),Z2757,Z2757⟩⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨(R u8 Z1218 8),(R Z5174 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z5841,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u27 Z1400 27),Z5372,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2348 46),(R (R Z6494 u34 34) u98 98),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3158⟩,⟨⟨Z932,(R Z4716 u120 120),Z932,Z932⟩,⟨Z1543,Z5486,Z1543,Z1543⟩,⟨Z2616,Z6890,Z2616,Z2616⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4958,Z1002,Z1002⟩,⟨(R u91 Z1580 91),Z5550,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2655,Z6956,Z2655,Z2655⟩⟩,⟨⟨Z300,Z3729,Z300,Z300⟩,⟨Z1135,Z5104,Z1135,Z1135⟩,⟨(R u37 Z1876 37),Z5762,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2804,(R (R Z7248 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R Z588 u16 16),Z4052,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5211,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,(R Z5871 u120 120),Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R (R Z7738 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4524,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u85 Z1481 85),Z5403,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2420,(R Z6634 u108 108),Z2420,Z2420⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,Z5015,Z1030,Z1030⟩,⟨(R Z1631 u16 16),Z5625,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2675,(R (R Z6997 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z434 65),Z3775,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,Z5135,Z1180,Z1180⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5787,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2852,(R (R Z7357 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z660,Z4155,Z660,Z660⟩,⟨Z1358,Z5285,Z1358,Z1358⟩,⟨Z2233,Z6068,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7767 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4607 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨(R u80 Z2471 80),(R (R Z6754 u34 34) u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3267⟩⟩,⟨⟨⟨Z139,Z3564,Z139,Z139⟩,⟨(R u85 Z1083 85),Z5056,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5708,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),(R (R Z7058 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z488,Z3822,Z488,Z488⟩,⟨(R u8 Z1204 8),Z5156,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5816,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2884 u40 40),(R (R Z7527 u34 34) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u46 Z691 46),Z4287,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1387 91),(R Z5336 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6252,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u57 Z3106 57)⟩,⟨⟨Z918,Z4668,Z918,Z918⟩,⟨Z1531,Z5471,Z1531,Z1531⟩,⟨Z2578,(R (R Z6843 u34 34) u98 98),Z2578,Z2578⟩,Z3283⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3620,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1115,Z5083,Z1115,Z1115⟩,⟨Z1813,Z5737,Z1813,Z1813⟩,⟨Z2771,(R (R Z7134 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z511,Z3864,Z511,Z511⟩,⟨Z1223,Z5178,Z1223,Z1223⟩,⟨(R u57 Z2067 57),(R Z5848 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),Z7678,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4388,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1421 91),Z5379,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2353 46),Z6520,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u46 Z3174 46)⟩,⟨⟨Z936,Z4724,Z936,Z936⟩,⟨Z1547,Z5492,Z1547,Z1547⟩,⟨Z2627,Z6905,Z2627,Z2627⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31684 ok31684)
