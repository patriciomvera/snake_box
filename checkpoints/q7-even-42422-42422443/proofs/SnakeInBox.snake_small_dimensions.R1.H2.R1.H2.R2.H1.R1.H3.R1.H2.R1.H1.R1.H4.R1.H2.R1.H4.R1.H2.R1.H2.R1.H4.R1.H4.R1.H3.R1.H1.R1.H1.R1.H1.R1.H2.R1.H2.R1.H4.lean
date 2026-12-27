import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264979100320919928860) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 1212436) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 8781641085360360095824) (lf 1630279) (lf 1630279)) (lf 16175145137)) (node (node (lf 9961448981879698046982) (lf 84671522357256) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128105521160357) (lf 122056126218266) (lf 128105521160357) (lf 128105521160357)) (lf 1098999269653364932) (lf 17114816735)) (node (node (lf 7822230218758660702340) (lf 7305604284502109274124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320616) (lf 120957285662756) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 126459139874978) (lf 3522869)) (node (node (lf 51129237020685) (lf 8781650055176219508748) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 8191291214212866113584) (lf 35738221977629) (lf 35738221977629)) (lf 1080992019110461608) (lf 3187075))) (node (node (node (lf 1335443) (lf 9150611973642008690728) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 8707754996888236507156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047094281) (lf 8707908158857985982556) (lf 7047094281) (lf 7047094281)) (lf 7852564533)) (node (node (lf 11879424137) (lf 96766150443016) (lf 11879424137) (lf 11879424137)) (node (lf 59926672416781) (lf 120957017227296) (lf 59926672416781) (lf 59926672416781)) (lf 6376087635) (lf 1144052860462170304)) (node (node (lf 18143619768341) (lf 90169349013516) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 1540156) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 134705812644037) (lf 3227973)) (node (node (lf 8117414157133615939724) (lf 127552879132686) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7084401006900703232156) (lf 8117459208518689669180) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13429788193594314407980) (lf 1080987063388209163))) (node (node (node (lf 13221666949) (lf 9298167914032467279916) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 8117288053041151606810) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1941645) (lf 16712016057)) (node (node (lf 1812111379) (lf 8191237149027105013768) (lf 1812111379) (lf 1812111379)) (node (lf 34637904994319) (lf 129753110380576) (lf 34637904994319) (lf 34637904994319)) (lf 12839492374438441811996) (lf 3326221)) (node (node (lf 828750302635278484) (lf 8191147079233580695564) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120705081) (lf 122059750096976) (lf 8120705081) (lf 8120705081)) (lf 128108608413863) (lf 3195229)) (node (node (lf 105014166282383) (lf 8707754993589701623822) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 114362363281476) (lf 12819325103) (lf 12819325103)) (lf 110621361578709332567638062) (lf 8265096191712208519192))) (node (node (node (lf 13356032135) (lf 8855464099248444571744) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 7674638252865355120666) (lf 31339370061861) (lf 31339370061861)) (lf 5839167571) (lf 16980599021)) (node (node (lf 83418980840616371656237074) (lf 78074720927756) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1450033) (lf 8707655926492527198244) (lf 1450033) (lf 1450033)) (lf 139652943757470) (lf 3277083)) (node (node (lf 18143888236565) (lf 8707754992490189996044) (lf 18143888236565) (lf 18143888236565)) (node (lf 138001528610971) (lf 129757942218856) (lf 138001528610971) (lf 138001528610971)) (lf 8121032805) (lf 3309933)) (node (node (lf 35736342749213) (lf 8781695092272004923406) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559225) (lf 120959567364166) (lf 12953559225) (lf 12953559225)) (lf 62129722695729) (lf 6862963500321660567580)))) (node (node (node (node (lf 548869) (lf 8855301932278463594524) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 129752305074196) (lf 15101075617) (lf 15101075617)) (node (lf 14362927238) (lf 122060555403356) (lf 14362927238) (lf 14362927238)) (lf 1666398940121808978)) (node (node (lf 11745353871) (lf 84671522357256) (lf 11745353871) (lf 11745353871)) (node (lf 128104984289417) (lf 8560280126788628873242) (lf 128104984289417) (lf 128104984289417)) (lf 1098999269653250196) (lf 140204578824415)) (node (node (lf 5838675991) (lf 8559982881516640485388) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136852) (lf 130852890460196) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 59930430971973) (lf 3506487)) (node (node (lf 103914654638235) (lf 7305604285601620901902) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311901) (lf 122057602613296) (lf 68723839311901) (lf 68723839311901)) (lf 7449976939) (lf 3416479))) (node (node (node (lf 1409359877) (lf 6862999537914772619308) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130211) (lf 8707800032884510294036) (lf 125905424130211) (lf 125905424130211)) (node (lf 647179) (lf 8781713156148537688168) (lf 647179) (lf 647179)) (lf 16712114389)) (node (node (lf 14027202701) (lf 1114120) (lf 14027202701) (lf 14027202701)) (node (lf 59927477723149) (lf 130852622024736) (lf 59927477723149) (lf 59927477723149)) (lf 104576584825608357357961242) (lf 1135043461647171776)) (node (node (lf 10330428900450345598996) (lf 107761535320076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 114362363281476) (lf 1564857) (lf 1564857)) (lf 130307497435301) (lf 3162443)) (node (node (lf 18144022454287) (lf 96766553096206) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808193998979228) (lf 122058407919676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980517101) (lf 8264843990133075312664))) (node (node (node (lf 1006706695) (lf 7084387492795500675124) (lf 1006706695) (lf 1006706695)) (node (lf 6912548903) (lf 7674584209669826576410) (lf 6912548903) (lf 6912548903)) (lf 7449747535) (lf 8389615675)) (node (node (lf 10403094675) (lf 8191246156226359771144) (lf 10403094675) (lf 10403094675)) (node (lf 97318524477583) (lf 96768029491236) (lf 97318524477583) (lf 97318524477583)) (lf 53332690034719) (lf 3293455)) (node (node (lf 1269787) (lf 103363488743436) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1802332) (lf 16711622837) (lf 16711622837)) (lf 1071984270166999206) (lf 3211615)) (node (node (lf 105014032031887) (lf 8707800029585975410702) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 122058944790596) (lf 17114325167) (lf 17114325167)) (lf 140203773452463) (lf 9298167903037351002136))) (node (node (node (lf 11342651529) (lf 76974940848136) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 8117414153830718210074) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14430134419) (lf 16980549869)) (node (node (lf 117108257235091) (lf 8117206980551277395980) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446953) (lf 7305793448880598712356) (lf 62126769446953) (lf 62126769446953)) (lf 53332689952801) (lf 3326241)) (node (node (lf 15944730714125) (lf 8191291194421656813580) (lf 15944730714125) (lf 15944730714125)) (node (lf 137451705688218) (lf 7305793455477668479024) (lf 137451705688218) (lf 137451705688218)) (lf 66528037642281) (lf 3285391)) (node (node (lf 53330676293663) (lf 84672327663636) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288670369) (lf 130855172161606) (lf 106115288670369) (lf 106115288670369)) (lf 16175194349) (lf 8855211860285916020764)))) (node (node (node (node (lf 548871) (lf 9150611967044938924060) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 96766955749396) (lf 15235063971) (lf 15235063971)) (node (lf 5436399685) (lf 127558247841886) (lf 5436399685) (lf 5436399685)) (lf 2056419)) (node (node (lf 14026924173) (lf 8117288043145546956808) (lf 14026924173) (lf 14026924173)) (node (lf 8560118009301034123400) (lf 8707908122574102265882) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211661586583) (lf 1148555359906676926)) (node (node (lf 14429659287) (lf 6936696424625011425292) (lf 14429659287) (lf 14429659287)) (node (lf 134702859493557) (lf 107763951239216) (lf 134702859493557) (lf 134702859493557)) (lf 59930162274341) (lf 3309885)) (node (node (lf 103914386186381) (lf 90169483231246) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 8191345257408394657840) (lf 68723570745373) (lf 68723570745373)) (lf 1941613) (lf 3408255))) (node (node (node (lf 4630618117) (lf 7084387488397454164012) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 127553281785876) (lf 95119098552453) (lf 95119098552453)) (lf 1810641) (lf 16980549813)) (node (node (lf 14027202721) (lf 8191147077034557440008) (lf 14027202721) (lf 14027202721)) (node (lf 103915460010125) (lf 8781496943784004911136) (lf 103915460010125) (lf 103915460010125)) (lf 68725987057749) (lf 3547567)) (node (node (lf 88520954929301) (lf 122055186694156) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 130855037943876) (lf 1564823) (lf 1564823)) (lf 8707908163813707907236) (lf 3178833)) (node (node (lf 52229017165839) (lf 103363622961166) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 8191345264005464424508) (lf 8523358271) (lf 8523358271)) (lf 1135039063399366828) (lf 7822194189957278826520))) (node (node (node (lf 9597689991) (lf 9298023803242437673012) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 103364428267546) (lf 15503532199) (lf 15503532199)) (lf 5302181903) (lf 16980598971)) (node (node (lf 14161240211) (lf 8560226073697495678984) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 1343524) (lf 131403519221903) (lf 131403519221903)) (lf 105785658228184424664186958) (lf 3277077)) (node (node (lf 102815008792731) (lf 7305793435686459179020) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 1949806) (lf 16711622825) (lf 16711622825)) (lf 7047274597) (lf 3408225)) (node (node (lf 122608365592719) (lf 127552879132686) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356260913) (lf 8560289157077627813956) (lf 35738356260913) (lf 35738356260913)) (lf 1144046262788341934) (lf 6346436651858344083484))) (node (node (node (lf 221195) (lf 8190984947447971807240) (lf 221195) (lf 221195)) (node (lf 128104447402149) (lf 108861986488346) (lf 128104447402149) (lf 128104447402149)) (lf 51132995510293) (lf 16980484285)) (node (node (lf 99516339658901) (lf 7305577262904345001996) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 7674737337554715590692) (lf 11879702701) (lf 11879702701)) (lf 15101321425) (lf 3375401)) (node (node (lf 51129237069837) (lf 122055186694156) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 8781532981377116962864) (lf 35738222026781) (lf 35738222026781)) (lf 132506789404901) (lf 3359091)) (node (node (lf 10625756967207516209176) (lf 7231862348601457147924) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 565315) (lf 8781713137456840015942) (lf 565315) (lf 565315)) (lf 132507192074449) (lf 7084333436405832597532)))) (node (node (node (node (lf 1204357) (lf 8855301938875533361192) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 107762072190996) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436399625) (lf 130857453863016) (lf 5436399625) (lf 5436399625)) (lf 2007157)) (node (node (lf 11879587983) (lf 8117306057544056471560) (lf 11879587983) (lf 11879587983)) (node (lf 26941055082509) (lf 8117306070738196004896) (lf 26941055082509) (lf 26941055082509)) (lf 118211594469526) (lf 16980582641)) (node (node (lf 14429708439) (lf 8560009903114404757516) (lf 14429708439) (lf 14429708439)) (node (lf 134702322458773) (lf 122057602613296) (lf 134702322458773) (lf 134702322458773)) (lf 130307497681061) (lf 3440961)) (node (node (lf 121508719763613) (lf 8117306060842591354894) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 7305793462074738245692) (lf 103916399599773) (lf 103916399599773)) (lf 68726792478765) (lf 1080947480969371672))) (node (node (node (lf 11074084997) (lf 8265096202707324796972) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 8707854076080038838292) (lf 125906229436549) (lf 125906229436549)) (lf 1941701) (lf 9298276040562678857908)) (node (node (lf 936845490254889100) (lf 8560136001704948105224) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1062952877763625100) (lf 8560226086891635212320) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 12839492374438441861204) (lf 3195149)) (node (node (lf 101715631349909) (lf 7305703363693911605260) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 127556637229126) (lf 3825639465) (lf 3825639465)) (lf 13208337187768711561254) (lf 3490133)) (node (node (lf 105014166282395) (lf 7674737325460087685134) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 108864805060676) (lf 12953575611) (lf 12953575611)) (lf 69826572574767) (lf 7822284261949826400280))) (node (node (node (lf 10134610055) (lf 9298239979323086733370) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 1261594) (lf 15503515783) (lf 15503515783)) (lf 1712209) (lf 68727732019293)) (node (node (lf 46732801155093) (lf 129751499767816) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731410598) (lf 130852890460196) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 139653010940118) (lf 3490073)) (node (node (lf 102265185861787) (lf 7674737324360576057356) (lf 102265185861787) (lf 102265185861787)) (node (lf 1414197357364871227) (lf 130856648556636) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 7047274537) (lf 3457383)) (node (node (lf 8191210140627843072142) (lf 8707854072781503954958) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568160) (lf 8191291226307494019142) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 62129856946225) (lf 8412471988117571960860))) (node (node (node (lf 1206988891270258698) (lf 81372987424776) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 101716705222821) (lf 114359544709146) (lf 101716705222821) (lf 101716705222821)) (lf 121510330785941) (lf 2089087)) (node (node (lf 117110136316053) (lf 5903651734897633214476) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686383) (lf 8707755005684329529380) (lf 16174686383) (lf 16174686383)) (lf 6913040483) (lf 3326257)) (node (node (lf 33537319477261) (lf 8191345237617185357836) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 8191246178216592326704) (lf 68723570860085) (lf 68723570860085)) (lf 132506789404841) (lf 3252619)) (node (node (lf 12953329823) (lf 96766955749396) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 129756331606096) (lf 1613893) (lf 1613893)) (lf 16175177961) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 90117) (lf 9297996768450533867548) (lf 90117) (lf 90117)) (node (lf 12953329817) (lf 120956211920916) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821735768159698950) (lf 8560289163674697580624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132506789224625)) (node (node (lf 9961593097067773902854) (lf 6936669400828223897608) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128104447385737) (lf 127553684439066) (lf 128104447385737) (lf 128104447385737)) (lf 990909030104334484) (lf 17114718431)) (node (node (lf 7822230220957683957892) (lf 7674539165976971395084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 122056797306916) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 3359031)) (node (node (lf 51131384569877) (lf 81373390077966) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 8707800048277673082928) (lf 68723839311925) (lf 68723839311925)) (lf 1117020816129425576) (lf 3219847))) (node (node (node (lf 89070240841860) (lf 8855473075661373751336) (lf 89070240841860) (lf 89070240841860)) (node (lf 88255274414894044227608580) (lf 8781541973183208931348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12101532530699875680264) (lf 8781695135152958406748) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 7852433461)) (node (node (lf 14026907785) (lf 103363220307976) (lf 14026907785) (lf 14026907785)) (node (lf 33538124849165) (lf 122056528871456) (lf 33538124849165) (lf 33538124849165)) (lf 8255168603) (lf 1144052860462039232)) (node (node (lf 18143619751945) (lf 8707601870102859120652) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098981675319459988) (lf 120958896275516) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 134705812644005) (lf 3342661)) (node (node (lf 8117414155484147122316) (lf 129751902421006) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697964) (lf 8781541995173441486908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13429788191944845590572) (lf 6346382606463792283672))) (node (node (node (lf 13221798021) (lf 8855464070661142249516) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 90170288537626) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1062970472298741900) (lf 136905574121656)) (node (node (lf 5570207763) (lf 7674737322161552801800) (lf 5570207763) (lf 5570207763)) (node (lf 61027123601455) (lf 130852622024736) (lf 61027123601455) (lf 61027123601455)) (lf 1135030266232471708) (lf 3162383)) (node (node (lf 828746454143238280) (lf 8560081960708442816524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 127557308317776) (lf 12953526453) (lf 12953526453)) (lf 131407143526599) (lf 3277149)) (node (node (lf 122606352326799) (lf 114358739402766) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 8191291225207982391364) (lf 12819325087) (lf 12819325087)) (lf 140203907735783) (lf 8855392002071987912728))) (node (node (node (lf 1122313) (lf 9298240000213807661152) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 96767358402586) (lf 26940786647049) (lf 26940786647049)) (lf 6107603027) (lf 16980599005)) (node (node (lf 83418980840616371454885892) (lf 7305550241306580729868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 7231970443788607258660) (lf 35737416622121) (lf 35737416622121)) (lf 1843297) (lf 3178785)) (node (node (lf 18143888236557) (lf 8781541968785162420236) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222637210) (lf 130857453863016) (lf 104466222637210) (lf 104466222637210)) (lf 66527500738601) (lf 3342701)) (node (node (lf 53328528793629) (lf 84672327663636) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557105825) (lf 122059079008326) (lf 106115557105825) (lf 106115557105825)) (lf 62129722499121) (lf 7084324429206577840156)))) (node (node (node (node (lf 90119) (lf 9298023790048298139676) (lf 90119) (lf 90119)) (node (lf 8265006124671624773784) (lf 130851816718356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15436669062) (lf 127558113624156) (lf 15436669062) (lf 15436669062)) (lf 2056437)) (node (node (lf 95668115988614) (lf 8117261021547782684680) (lf 95668115988614) (lf 95668115988614)) (node (lf 128105521160329) (lf 8707854079378573721626) (lf 128105521160329) (lf 128105521160329)) (lf 1761367) (lf 140204578824383)) (node (node (lf 10268893331) (lf 6051252709085342334988) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741415444) (lf 8781641061171104284708) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 59930430971941) (lf 3359035)) (node (node (lf 121506840682651) (lf 7674539167076483022862) (lf 121506840682651) (lf 121506840682651)) (node (lf 33538661785629) (lf 127555160834096) (lf 33538661785629) (lf 33538661785629)) (lf 7315742819) (lf 3539325))) (node (node (node (lf 4630585349) (lf 7084360466799689891884) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 8781587009179482718228) (lf 99517413499043) (lf 99517413499043)) (lf 876635) (lf 16712114357)) (node (node (lf 11879587977) (lf 120955406614536) (lf 11879587977) (lf 11879587977)) (node (lf 103915728511141) (lf 96767761055776) (lf 103915728511141) (lf 103915728511141)) (lf 1810525) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 114358605185036) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 1605700) (lf 1515687) (lf 1515687)) (lf 134705543946405) (lf 3195211)) (node (node (lf 52229017165851) (lf 8117360104038119899150) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 127555966140476) (lf 4362592315) (lf 4362592315)) (lf 16980484325) (lf 8855139800492854706200))) (node (node (node (lf 1543626759) (lf 8855274923874838855732) (lf 1543626759) (lf 1543626759)) (node (lf 11342766243) (lf 90170288537626) (lf 11342766243) (lf 11342766243)) (lf 5436465167) (lf 8523833435)) (node (node (lf 14161191059) (lf 8560181037701221892104) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 103365099356196) (lf 131403519221927) (lf 131403519221927)) (lf 69825498701911) (lf 3326223)) (node (node (lf 85232590831888008332066826) (lf 8117414146134136815628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 1818718) (lf 12953526441) (lf 12953526441)) (lf 1044962122311188646) (lf 3277151)) (node (node (lf 122606218076303) (lf 8781587005880947834894) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 127556503011396) (lf 17114325151) (lf 17114325151)) (lf 139654084813030) (lf 7822131141761518780444))) (node (node (node (lf 756688309476966532) (lf 7231754255613330292744) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 89464347826474012186542088) (lf 8781496940485470027802) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117661972979858) (lf 16980549853)) (node (node (lf 99516339626131) (lf 5682263784414951669772) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126824) (lf 107763145932836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 53332555735073) (lf 3195173)) (node (node (lf 33537051025429) (lf 8707800028486463782924) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 107763951239216) (lf 1548349) (lf 1548349)) (lf 7584161833) (lf 3309935)) (node (node (lf 53330676293657) (lf 8117261028144852451348) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526449) (lf 8707854103567829532742) (lf 12953526449) (lf 12953526449)) (lf 132507192107217) (lf 9150359765465805717532)))) (node (node (node (node (lf 548883) (lf 9150666010240467468316) (lf 548883) (lf 548883)) (node (lf 124255955353763) (lf 8117414150532183326740) (lf 124255955353763) (lf 124255955353763)) (node (lf 7047012421) (lf 129757271130206) (lf 7047012421) (lf 7047012421)) (lf 2056403)) (node (node (lf 10805698697) (lf 7231862342004387381256) (lf 10805698697) (lf 10805698697)) (node (lf 8560118009301034107016) (lf 8781695098869074690074) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 122609976533143) (lf 17114833145)) (node (node (lf 10671546515) (lf 87970325725196) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 114361021104176) (lf 101716973625493) (lf 101716973625493)) (lf 130307766132963) (lf 3350935)) (node (node (lf 121508719730843) (lf 7305649321597894688782) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 8560280138883256778800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 68727060930667) (lf 3441023))) (node (node (node (lf 2483200005) (lf 9297996777246626889772) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 129752305074196) (lf 125906229469349) (lf 125906229469349)) (lf 1941713) (lf 16443547861)) (node (node (lf 792721504878035080) (lf 7231970428395444469768) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 130304812884133) (lf 107762877497376) (lf 130304812884133) (lf 130304812884133)) (lf 53332555767837) (lf 3383707)) (node (node (lf 84122774184073) (lf 129751768203276) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 1622086) (lf 1368215) (lf 1368215)) (lf 9003074083391570215076) (lf 3211601)) (node (node (lf 52228882915343) (lf 8560136005003482988558) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 8707854098070271393852) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 8855211858086892765208))) (node (node (node (lf 10134560903) (lf 9298239976024551850036) (lf 10134560903) (lf 10134560903)) (node (lf 11745419427) (lf 107762474844186) (lf 11745419427) (lf 11745419427)) (lf 7449862223) (lf 17114816699)) (node (node (lf 945840594210685075) (lf 120955406614536) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 131403384938639) (lf 120957285662756) (lf 131403384938639) (lf 131403384938639)) (lf 105784551419033653416149022) (lf 3375385)) (node (node (lf 102814874558611) (lf 107761535320076) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 122060555403356) (lf 16711622809) (lf 16711622809)) (lf 57731273498665) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 129751902421006) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222010401) (lf 8781695121958818873412) (lf 35738222010401) (lf 35738222010401)) (lf 139654017630382) (lf 6420223628153316507676))) (node (node (node (lf 1155085) (lf 8559919828922833928200) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 8117459189826991996954) (lf 97318121824393) (lf 97318121824393)) (lf 64327135043605) (lf 16980353213)) (node (node (lf 117108525703317) (lf 7674512144379207122956) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 108862657576996) (lf 106114751783081) (lf 106114751783081)) (lf 15101321377) (lf 3178801)) (node (node (lf 51131384569883) (lf 127552744914956) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 7674737344151785357360) (lf 68723839311931) (lf 68723839311931)) (lf 136904835916005) (lf 3391859)) (node (node (lf 10805829789) (lf 7305649324896429572116) (lf 10805829789) (lf 10805829789)) (node (lf 581699) (lf 120960238452816) (lf 581699) (lf 581699)) (lf 16175194321) (lf 8855220867485170778140)))) (node (node (node (node (lf 1335429) (lf 8265096200508301541416) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 7674737328758622568468) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094341) (lf 130857722298476) (lf 7047094341) (lf 7047094341)) (lf 8389599349)) (node (node (lf 14027071631) (lf 8191093033839028895752) (lf 14027071631) (lf 14027071631)) (node (lf 59926672416805) (lf 103364830920736) (lf 59926672416805) (lf 59926672416805)) (lf 122060220711062) (lf 16980582625)) (node (node (lf 14429642887) (lf 6936714439023520940044) (lf 14429642887) (lf 14429642887)) (node (lf 846777897163456660) (lf 129754184122416) (lf 846777897163456660) (lf 846777897163456660)) (lf 125909316706469) (lf 3522881)) (node (node (lf 121508719730837) (lf 107761669537806) (lf 121508719730837) (lf 121508719730837)) (node (lf 103915996946589) (lf 107764756545596) (lf 103915996946589) (lf 103915996946589)) (lf 68727060930661) (lf 1080949679992627228))) (node (node (node (lf 13221568645) (lf 9298113870836938735660) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 87971265249306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613965) (lf 1693419988130267192)) (node (node (lf 936845490254889096) (lf 7305793433487435923464) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 8707709976289488437388) (lf 120957017227296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12839366271999406669852) (lf 3244301)) (node (node (lf 101715094446217) (lf 7674638245168773726220) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 129755660517446) (lf 3825639449) (lf 3825639449)) (lf 128108608643271) (lf 3359063)) (node (node (lf 122606352326811) (lf 108861181181966) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 8117459212916736180292) (lf 12953575599) (lf 12953575599)) (lf 69826438324271) (lf 8265006119719660945432))) (node (node (node (lf 11208351879) (lf 8265096213702441074752) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 120956614574106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1513271053890756686) (lf 68727329366109)) (node (node (lf 46732801187861) (lf 130851011411976) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071953480082833550) (lf 7231916400593078714404) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 123160269340830) (lf 3522841)) (node (node (lf 102265051635858) (lf 108861046964236) (lf 102265051635858) (lf 102265051635858)) (node (lf 11585104751533025091610) (lf 127558247841886) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 66528037642341) (lf 3309929)) (node (node (lf 8191210140077751713934) (lf 8781641049076476379150) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 8560226107782356140102) (lf 12953575601) (lf 12953575601)) (lf 62129856913489) (lf 8855193845887406506012))) (node (node (node (lf 9887652997285959254020) (lf 81372987424776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318121808009) (lf 8117504225823265783834) (lf 97318121808009) (lf 97318121808009)) (lf 117112149942421) (lf 1720444884832075838)) (node (node (lf 6641530511650192507012) (lf 84671790792716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 8781541981979301953572) (lf 12953460909) (lf 12953460909)) (lf 15504023779) (lf 3391797)) (node (node (lf 51129505521677) (lf 8560280119092047478796) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 8781541988576371720240) (lf 33539064438813) (lf 33539064438813)) (lf 136904835915945) (lf 3424633)) (node (node (lf 15100813471) (lf 103364025614356) (lf 15100813471) (lf 15100813471)) (node (lf 6778691653) (lf 130855843250256) (lf 6778691653) (lf 6778691653)) (lf 132507057856689) (lf 8855247889082935050268))))) (node (node (node (node (node (lf 155653) (lf 7822284264148849655836) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 122055723565076) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044231) (lf 8781650092559614853200) (lf 127008023044231) (lf 127008023044231)) (lf 8892402629997261095088)) (node (node (lf 9961593105863866925062) (lf 7231817306008113594376) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716705222793) (lf 129752707727386) (lf 101716705222793) (lf 101716705222793)) (lf 1098999269653364884) (lf 17114718399)) (node (node (lf 7822230220957885309060) (lf 84671790792716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661720085) (lf 127554355527716) (lf 33538661720085) (lf 33538661720085)) (lf 59930162520133) (lf 3424567)) (node (node (lf 51131384569869) (lf 7305577264003856629774) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 8781587024572645507120) (lf 35738221912093) (lf 35738221912093)) (lf 1117024664621465768) (lf 3375485))) (node (node (node (lf 1089541) (lf 9150620980841263448104) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 114359142055956) (lf 95119098552483) (lf 95119098552483)) (node (lf 745551) (lf 8781713149551467921500) (lf 745551) (lf 745551)) (lf 16980582645)) (node (node (lf 11879587981) (lf 107761266884616) (lf 11879587981) (lf 11879587981)) (node (lf 59927477723173) (lf 127554087092256) (lf 59927477723173) (lf 59927477723173)) (lf 6376087579) (lf 1144052859925168320)) (node (node (lf 31338296188949) (lf 96766418878476) (lf 31338296188949) (lf 31338296188949)) (node (lf 466967) (lf 127555966140476) (lf 466967) (lf 466967)) (lf 128108474179749) (lf 3162439)) (node (node (lf 8117414157133615890572) (lf 130851414065166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9298023808194401632412) (lf 114361826410556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429788193594314358828) (lf 7084252369413516525592))) (node (node (node (lf 7231862348606289805445) (lf 9298239971626505338924) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855876) (lf 7231862351899992031258) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5436465223) (lf 8523849851)) (node (node (lf 1812127763) (lf 108860778528776) (lf 1812127763) (lf 1812127763)) (node (lf 61026184060943) (lf 8560280130087163756576) (lf 61026184060943) (lf 61026184060943)) (lf 1826911) (lf 3211535)) (node (node (lf 828750302635278472) (lf 8707655913298387664908) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 129756331606096) (lf 12416622761) (lf 12416622761)) (lf 127008828350631) (lf 3342685)) (node (node (lf 122608365609119) (lf 8117504219226196017166) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 8560226106682844512324) (lf 17114325179) (lf 17114325179)) (lf 132507192058031) (lf 9298113859841822457880))) (node (node (node (lf 2751668233) (lf 9150666049822886068324) (lf 2751668233) (lf 2751668233)) (node (lf 57727649128485) (lf 8117360110635189665818) (lf 57727649128485) (lf 57727649128485)) (lf 14430150867) (lf 16980598973)) (node (node (lf 83418980840616371656237060) (lf 7674485122781442850828) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62125695688745) (lf 103365099356196) (lf 62125695688745) (lf 62125695688745)) (lf 53332690051153) (lf 3211553)) (node (node (lf 33537319477275) (lf 114358605185036) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451705696443) (lf 103365904662576) (lf 137451705696443) (lf 137451705696443)) (lf 7047258153) (lf 3162479)) (node (node (lf 35736342749209) (lf 6936669407425293664276) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559217) (lf 127556637229126) (lf 12953559217) (lf 12953559217)) (lf 62129454063665) (lf 7822194192156302082076)))) (node (node (node (node (lf 155655) (lf 8265096193911231774748) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 7305703368091958116372) (lf 6644080675) (lf 6644080675)) (node (lf 126458200121478) (lf 129757136912476) (lf 126458200121478) (lf 126458200121478)) (lf 2007267)) (node (node (lf 9597722761) (lf 8191047997842755108872) (lf 9597722761) (lf 9597722761)) (node (lf 8560118009301034123428) (lf 8781641055673546145818) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1540278906820018198) (lf 140204578693311)) (node (node (lf 10671562903) (lf 87970325725196) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 8781650068370359042084) (lf 103916265447589) (lf 103916265447589)) (lf 64328745918533) (lf 3440955)) (node (node (lf 103914386186389) (lf 8117261024846317568014) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 129754184122416) (lf 68723570810925) (lf 68723570810925)) (lf 8255283307) (lf 3359103))) (node (node (node (lf 1409392645) (lf 8855247897879028072492) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 120956211920916) (lf 125906229436579) (lf 125906229436579)) (lf 12175328519692063621130) (lf 16980549861)) (node (node (lf 14027071625) (lf 122054918258696) (lf 14027071625) (lf 14027071625)) (node (lf 130304007577765) (lf 8117360113933724549152) (lf 130304007577765) (lf 130304007577765)) (lf 68725987057755) (lf 3318163)) (node (node (lf 10330428900450345598984) (lf 1146892) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 120959433146436) (lf 1515671) (lf 1515671)) (lf 9003074085041039229124) (lf 3293515)) (node (node (lf 18144022421519) (lf 8560081961807954444302) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 129754989428796) (lf 4362592303) (lf 4362592303)) (lf 15906676909) (lf 7822131139562495524888))) (node (node (node (lf 2617368583) (lf 9297996781644673400884) (lf 2617368583) (lf 2617368583)) (node (lf 11745435815) (lf 8117306067439661121562) (lf 11745435815) (lf 11745435815)) (lf 6375989319) (lf 8523833403)) (node (node (lf 10403111059) (lf 8781541966586139164680) (lf 10403111059) (lf 10403111059)) (node (lf 105015240155279) (lf 107763145932836) (lf 105015240155279) (lf 105015240155279)) (lf 53332690001951) (lf 3178773)) (node (node (lf 85232590957989897477251082) (lf 8560136003903971360780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 1900648) (lf 12953526425) (lf 12953526425)) (lf 1071983720075411622) (lf 3318163)) (node (node (lf 122608365592731) (lf 120955809267726) (lf 122608365592731) (lf 122608365592731)) (node (lf 9371810785588751483038) (lf 129755526299716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131957436235950) (lf 8264852999531353325596))) (node (node (node (lf 106507) (lf 76974940848136) (lf 106507) (lf 106507)) (node (lf 97318121824421) (lf 7305793443383040573466) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 16980549821)) (node (node (lf 117108525670547) (lf 6936642381429482881036) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678124) (lf 8191237164420267802660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1585320401457348640) (lf 3227941)) (node (node (lf 51129237069845) (lf 8781587004781436207116) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026805) (lf 8117450194722365145136) (lf 35738222026805) (lf 35738222026805)) (lf 8121032745) (lf 3342703)) (node (node (lf 10625612834976808796184) (lf 87970862596116) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953526433) (lf 8781641079862801956934) (lf 12953526433) (lf 12953526433)) (lf 132507192107185) (lf 9297933718055750565916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855211861385427648542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8707709960891962720276) (lf 1351717) (lf 1351717)) (node (lf 4765294601) (lf 130856782774366) (lf 4765294601) (lf 4765294601)) (lf 1859795)) (node (node (lf 11879440521) (lf 7305649318299359805448) (lf 11879440521) (lf 11879440521)) (node (lf 1417261) (lf 90170691190816) (lf 1417261) (lf 1417261)) (lf 122060220809414) (lf 17114833121)) (node (node (lf 14429642899) (lf 8117288045344570212364) (lf 14429642899) (lf 14429642899)) (node (lf 103915996881045) (lf 1441840) (lf 103915996881045) (lf 103915996881045)) (lf 128108474425541) (lf 3375425)) (node (node (lf 103914654638229) (lf 7674584203072756809742) (lf 103914654638229) (lf 103914654638229)) (node (lf 95509714816837451367415836) (lf 8707854091473201627184) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 4630814725) (lf 8855301941074556616748) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 130851816718356) (lf 125905424130181) (lf 125905424130181)) (lf 1712269) (lf 16443547829)) (node (node (lf 936836692953890952) (lf 7305757404690416893960) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1062946280693858444) (lf 8117459193125526880288) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 68725987057693) (lf 3227913)) (node (node (lf 88520954929289) (lf 130851279847436) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465954029718) (lf 120959567364166) (lf 104465954029718) (lf 104465954029718)) (lf 9003074085041038983332) (lf 3293521)) (node (node (lf 88521357615255) (lf 7305793436785970806798) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 8781641074365243818044) (lf 8523341871) (lf 8523341871)) (lf 69826572574827) (lf 8264952076524132401176))) (node (node (node (lf 11208302727) (lf 8855301948771138011194) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 108861986488346) (lf 15503515811) (lf 15503515811)) (lf 6375989263) (lf 139654890217658)) (node (node (lf 1220629) (lf 122054918258696) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 122056797306916) (lf 131404458745999) (lf 131404458745999)) (lf 105785658228184424664121374) (lf 3408153)) (node (node (lf 837756402579759250) (lf 8117450174931155845132) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405299277976) (lf 127558113624156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7584161895) (lf 3539297)) (node (node (lf 8191210140627843104918) (lf 130851414065166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221944865) (lf 114362497499206) (lf 35738221944865) (lf 35738221944865)) (lf 1974385) (lf 7084306414808068325404))) (node (node (node (lf 1206980094170578948) (lf 6051171642093026263048) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128104984289447) (lf 8707755000186771390490) (lf 128104984289447) (lf 128104984289447)) (lf 12544308438262509879364) (lf 139104664527037)) (node (node (lf 99516071190661) (lf 81373255860236) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702697) (lf 8117459195324550135844) (lf 11879702697) (lf 11879702697)) (lf 15101304993) (lf 3211569)) (node (node (lf 18143888187405) (lf 129751768203276) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 108863462883376) (lf 33539064504365) (lf 33539064504365)) (lf 128108608659625) (lf 3506547)) (node (node (lf 106113677910173) (lf 7674584206371291693076) (lf 106113677910173) (lf 106113677910173)) (node (lf 680003) (lf 122059750096976) (lf 680003) (lf 680003)) (lf 16175194289) (lf 6862999529118679597084)))) (node (node (node (node (lf 1204359) (lf 8855446054063609479208) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 108861583835156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436383241) (lf 8560289170271767347292) (lf 5436383241) (lf 5436383241)) (lf 8389566549)) (node (node (lf 14027202703) (lf 8560027915313891016712) (lf 14027202703) (lf 14027202703)) (node (lf 33538393350157) (lf 107762877497376) (lf 33538393350157) (lf 33538393350157)) (lf 6376104027) (lf 16980582593)) (node (node (lf 7895918115861830975622) (lf 7231862344203410636812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098981675520925860) (lf 107764756545596) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 134706081112293) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 1163278) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905971869) (lf 8560172059089269456956) (lf 139100905971869) (lf 139100905971869)) (lf 13429788193594314408036) (lf 1080969471201927232))) (node (node (node (lf 11074117765) (lf 8855401020266358947884) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 6936696432321592819738) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1941725) (lf 206716307144760)) (node (node (lf 936845490254872712) (lf 107761266884616) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1433647) (lf 122056528871456) (lf 1433647) (lf 1433647)) (lf 12839492374438441861148) (lf 3260685)) (node (node (lf 101715631349897) (lf 96766418878476) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1704016) (lf 4362543145) (lf 4362543145)) (lf 131407277777095) (lf 3490139)) (node (node (lf 88521357582479) (lf 8117459183229922230286) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 8191246189211708604484) (lf 12953575583) (lf 12953575583)) (lf 110621361578709332567834702) (lf 8855301930079440338968))) (node (node (node (lf 13355835527) (lf 9298239982621621616704) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 122056126218266) (lf 1384489) (lf 1384489)) (lf 1843409) (lf 68726792364093)) (node (node (lf 83417800140907063963435012) (lf 8560289124092278980616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071961176731410574) (lf 7674638258362913259556) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 139653010940062) (lf 3162395)) (node (node (lf 102265185853586) (lf 8117459182130410602508) (lf 102265185853586) (lf 102265185853586)) (node (lf 105016045559963) (lf 129757271130206) (lf 105016045559963) (lf 105016045559963)) (lf 7584161893) (lf 3178861)) (node (node (lf 1318945) (lf 8781650056275731136526) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 8707800060372300988486) (lf 12953575585) (lf 12953575585)) (lf 62129856716849) (lf 9150341751067296202780))) (node (node (node (lf 11611119757) (lf 5903651732698609958920) (lf 11611119757) (lf 11611119757)) (node (lf 128104984289445) (lf 8781587012478017601562) (lf 128104984289445) (lf 128104984289445)) (lf 121510330671253) (lf 1720444884831944766)) (node (node (lf 7822122132367603810436) (lf 6493947545257412608012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686381) (lf 8117504231320823922724) (lf 16174686381) (lf 16174686381)) (lf 15369789603) (lf 3424565)) (node (node (lf 51131384602653) (lf 8707854071681992327180) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 114361021104176) (lf 68723570860077) (lf 68723570860077)) (lf 136904835899561) (lf 3449251)) (node (node (lf 10805813401) (lf 107762072190996) (lf 10805813401) (lf 10805813401)) (node (lf 11953940565910645915652) (lf 8560280156475442823248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175177905) (lf 9297969746852769595420))))) (node (node (node (node (node (lf 286725) (lf 8265006121918684200988) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 127553281785876) (lf 123708011454617) (lf 123708011454617)) (node (lf 15436792007) (lf 8781713142954398154832) (lf 15436792007) (lf 15436792007)) (lf 1007699)) (node (node (lf 9961593105864873598986) (lf 7305604282303086018568) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128105521225897) (lf 130852219371546) (lf 128105521225897) (lf 128105521225897)) (lf 1098995421161226388) (lf 17114587327)) (node (node (lf 2080579607) (lf 8117261023746805940236) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136868) (lf 129753378816036) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 59930162520101) (lf 3473719)) (node (node (lf 88521223397525) (lf 7674512145478718750734) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311917) (lf 120958090969136) (lf 68723839311917) (lf 68723839311917)) (lf 1117024664621449384) (lf 3391869))) (node (node (node (lf 872488965) (lf 9150666016837537234984) (lf 872488965) (lf 872488965)) (node (lf 99517145063587) (lf 8117504222524730900500) (lf 99517145063587) (lf 99517145063587)) (node (lf 876623) (lf 8781695136252470034526) (lf 876623) (lf 876623)) (lf 16712114405)) (node (node (lf 14027071629) (lf 114358336749576) (lf 14027071629) (lf 14027071629)) (node (lf 59926403915789) (lf 129753110380576) (lf 59926403915789) (lf 59926403915789)) (lf 6107586587) (lf 1144050660901912768)) (node (node (lf 10330320810210796666888) (lf 103363488743436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1396149973103722518) (lf 129754989428796) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 134706081079461) (lf 3490121)) (node (node (lf 1302559) (lf 7674638246268285353998) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 120958896275516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16175177957) (lf 7822122132363240767512))) (node (node (node (lf 1105927) (lf 9372026947921477763116) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 7305649328194964455450) (lf 3154452519) (lf 3154452519)) (lf 6376005711) (lf 8389615707)) (node (node (lf 10134659219) (lf 8117459179931387346952) (lf 10134659219) (lf 10134659219)) (node (lf 61026049777679) (lf 8781641058972081029152) (lf 61026049777679) (lf 61026049777679)) (lf 69825498701915) (lf 3260687)) (node (node (lf 828750302635262088) (lf 7305757406889440149516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 130855843250256) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 3162463)) (node (node (lf 87421577519247) (lf 8191291195521168441358) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 120959433146436) (lf 12819226783) (lf 12819226783)) (lf 140203907735727) (lf 8855446045267516456984))) (node (node (node (lf 9740061028098481635332) (lf 9150666050922397696102) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 8560081968405024210970) (lf 57727649128457) (lf 57727649128457)) (lf 14295916691) (lf 139105067180221)) (node (node (lf 99516071190675) (lf 78074720927756) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 8707709969688055742500) (lf 62126769446959) (lf 62126769446959)) (lf 53332690051105) (lf 3277089)) (node (node (lf 51129505521691) (lf 8117504218126684389388) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004373065261210) (lf 8707709976285125509168) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8121098345) (lf 3211631)) (node (node (lf 53328528793625) (lf 7674539170375017906196) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559201) (lf 129755660517446) (lf 12953559201) (lf 12953559201)) (lf 132507192107241) (lf 8264916049926136627228)))) (node (node (node (node (lf 286727) (lf 8855464061865049227292) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 7674638249566820237332) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121478) (lf 130856648556636) (lf 126458200121478) (lf 126458200121478)) (lf 2007251)) (node (node (lf 11879440525) (lf 87970057289736) (lf 11879440525) (lf 11879440525)) (node (lf 8560081976655523119240) (lf 8560289133987883630618) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122609976631495) (lf 140203773386943)) (node (node (lf 10268893319) (lf 6493974566855176880140) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447573) (lf 103365904662576) (lf 103916265447573) (lf 103916265447573)) (lf 64328745918501) (lf 3522875)) (node (node (lf 121506572230805) (lf 8117288046444081840142) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 130853695766576) (lf 68723570810909) (lf 68723570810909)) (lf 8255299691) (lf 3383707))) (node (node (node (lf 2483134469) (lf 9297969755648862617644) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 122055723565076) (lf 99517413531813) (lf 99517413531813)) (lf 1712325) (lf 16980549845)) (node (node (lf 14027202697) (lf 96766150443016) (lf 14027202697) (lf 14027202697)) (node (lf 130304812916909) (lf 8117414157129253093408) (lf 130304812916909) (lf 130304812916909)) (lf 68725718605853) (lf 3514795)) (node (node (lf 10330428900450345582600) (lf 120955675049996) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564839) (lf 127556503011396) (lf 1564839) (lf 1564839)) (lf 9003074085041039229092) (lf 3342667)) (node (node (lf 34636831121423) (lf 7305757407988951777294) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592287) (lf 130854501072956) (lf 4362592287) (lf 4362592287)) (lf 16980484269) (lf 8855148807692109463576))) (node (node (node (lf 4764852231) (lf 8855301945472603127860) (lf 4764852231) (lf 4764852231)) (node (lf 11342766215) (lf 96767358402586) (lf 11342766215) (lf 11342766215)) (lf 7449731143) (lf 17114833147)) (node (node (lf 14161207443) (lf 114358336749576) (lf 14161207443) (lf 14161207443)) (node (lf 131404458762415) (lf 108862657576996) (lf 131404458762415) (lf 131404458762415)) (lf 69825364451359) (lf 3227925)) (node (node (lf 85232590957988797898440714) (lf 8707709956493916209164) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416524441) (lf 1933420) (lf 12416524441) (lf 12416524441)) (lf 1908841) (lf 3342687)) (node (node (lf 122606218043535) (lf 122055320911886) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 130855037943876) (lf 1581121) (lf 1581121)) (lf 139654084812974) (lf 8855148809891132719132))) (node (node (node (lf 122891) (lf 8117197971152999383048) (lf 122891) (lf 122891)) (node (lf 92919941079177) (lf 107762474844186) (lf 92919941079177) (lf 92919941079177)) (lf 46734814781461) (lf 16980484317)) (node (node (lf 117110136283283) (lf 7231790286609372577804) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333661736) (lf 8781532974780047196196) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 15101321437) (lf 3309861)) (node (node (lf 33537051025421) (lf 120955675049996) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 8560172052492199690288) (lf 35738222026797) (lf 35738222026797)) (lf 108807751488355205487820840) (lf 3482023)) (node (node (lf 10625756950164884652056) (lf 90169885884436) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7121298999747529801888) (lf 8781650087062056714310) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16175194345) (lf 9371720694350722990108)))) (node (node (node (node (lf 1106053) (lf 8855446048566051340318) (lf 1106053) (lf 1106053)) (node (lf 29139809902627) (lf 7305793440084505690132) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047094343) (lf 129757942218856) (lf 7047094343) (lf 7047094343)) (lf 137455329886418)) (node (node (lf 14026924169) (lf 90169080578056) (lf 14026924169) (lf 14026924169)) (node (lf 33538393350181) (lf 7231862355198526914592) (lf 33538393350181) (lf 33538393350181)) (lf 122060220809366) (lf 17114833089)) (node (node (lf 10671546503) (lf 8191075021639542636556) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 120958090969136) (lf 134702859460773) (lf 134702859460773)) (lf 128108474425509) (lf 3408193)) (node (node (lf 121506840682645) (lf 90169483231246) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187765) (lf 8560289146082511536176) (lf 106115557187765) (lf 106115557187765)) (lf 59930565189677) (lf 864774695835664408))) (node (node (node (lf 10000343173) (lf 9298023798844391161900) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 8560280123490093989908) (lf 99517413499013) (lf 99517413499013)) (lf 1810629) (lf 16443416757)) (node (node (lf 936845489046913160) (lf 8117414143935113560072) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1062952877965025420) (lf 114359947362336) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 68725718556701) (lf 3178765)) (node (node (lf 88520954912905) (lf 7231916387398939181068) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 122059079008326) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3342673)) (node (node (lf 88521357615247) (lf 107761669537806) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 8781695117560772362300) (lf 8523341855) (lf 8523341855)) (lf 62129856929839) (lf 8264979098121896673304))) (node (node (node (lf 13355786375) (lf 9298023806540972556346) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 114359544709146) (lf 15503581351) (lf 15503581351)) (lf 7449731087) (lf 2072701)) (node (node (lf 29139004497941) (lf 127552476479496) (lf 29139004497941) (lf 29139004497941)) (node (lf 855780697969049742) (lf 129753378816036) (lf 855780697969049742) (lf 855780697969049742)) (lf 140202699579551) (lf 3424537)) (node (node (lf 86871888846994) (lf 8560172032700990390284) (lf 86871888846994) (lf 86871888846994)) (node (lf 1531963) (lf 129757136912476) (lf 1531963) (lf 1531963)) (lf 8121032807) (lf 3408231)) (node (node (lf 8191210140627843104910) (lf 8560280120191559106574) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806208975238779568176) (lf 8117504250012521594950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 62129856946257) (lf 7822176177757792567324))) (node (node (node (lf 1206988890263601156) (lf 78074452492296) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128104447402121) (lf 8781541976481743814682) (lf 128104447402121) (lf 128104447402121)) (lf 12544308438262509879316) (lf 9335178535360133824700)) (node (node (lf 117108257235077) (lf 8117234002149041668108) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460911) (lf 8191246171619522560036) (lf 12953460911) (lf 12953460911)) (lf 1013431976714698912) (lf 3309873)) (node (node (lf 51129505521685) (lf 130851279847436) (lf 51129505521685) (lf 51129505521685)) (node (lf 33539064504349) (lf 8117459201921619902512) (lf 33539064504349) (lf 33539064504349)) (lf 136905372803303) (lf 3539315)) (node (node (lf 10805829785) (lf 90169885884436) (lf 10805829785) (lf 10805829785)) (node (lf 811075) (lf 127557308317776) (lf 811075) (lf 811075)) (lf 132507191877809) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335431) (lf 8855464068462118993960) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 8117459186528457113620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7046995977) (lf 8781650099156684619868) (lf 7046995977) (lf 7046995977)) (lf 8389566517)) (node (node (lf 10805682313) (lf 8781388844198808289288) (lf 10805682313) (lf 10805682313)) (node (lf 59927477755949) (lf 1310752) (lf 59927477755949) (lf 59927477755949)) (lf 6241869851) (lf 1144052860462170336)) (node (node (lf 1253401) (lf 7674584201973245181964) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925844) (lf 108864268189756) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 130307766132901) (lf 3195205)) (node (node (lf 8117288054694580748428) (lf 120955809267726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 108864268189756) (lf 139100905906333) (lf 139100905906333)) (lf 13429734148749317144620) (lf 1080980466318344259))) (node (node (node (lf 11074183301) (lf 8855446056262632734764) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 87971265249306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1810573) (lf 16712114409)) (node (node (lf 1204243) (lf 8117450172732132589576) (lf 1204243) (lf 1204243)) (node (lf 61026184060967) (lf 127554087092256) (lf 61026184060967) (lf 61026184060967)) (lf 12839492372788973043740) (lf 3293453)) (node (node (lf 720660063086346376) (lf 8117360102938608271372) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543129) (lf 120960238452816) (lf 4362543129) (lf 4362543129)) (lf 131407277777063) (lf 3178845)) (node (node (lf 122606352326807) (lf 8191246159524894654478) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 8781541999571487998020) (lf 17114341567) (lf 17114341567)) (lf 110620845065368920025317422) (lf 9298023787849274884120))) (node (node (node (lf 13355901063) (lf 8855446078252865290324) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663461) (lf 127553684439066) (lf 26940786663461) (lf 26940786663461)) (lf 1974481) (lf 14020088513050675216444)) (node (node (lf 83418980732527781374738436) (lf 5903597691702104670220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176664227982) (lf 96768029491236) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1144037465621446814) (lf 3195163)) (node (node (lf 1286173) (lf 8191246158425383026700) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 130856782774366) (lf 138001394393243) (lf 138001394393243)) (lf 62129454227497) (lf 3195245)) (node (node (lf 18144022470681) (lf 8707908115977032499214) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557171377) (lf 8781587036667273412678) (lf 106115557171377) (lf 106115557171377)) (lf 62129722695761) (lf 6641602571436743295004))) (node (node (node (lf 1171471) (lf 6051225685288554807304) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 120956614574106) (lf 101716168319113) (lf 101716168319113)) (lf 134704470204565) (lf 17114816751)) (node (node (lf 7822230220957885309074) (lf 6936669403027247153164) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174817457) (lf 8707800041680603316260) (lf 16174817457) (lf 16174817457)) (lf 15504007331) (lf 3506485)) (node (node (lf 33537050976269) (lf 8781641047976964751372) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 8117504237917893689392) (lf 35738221977645) (lf 35738221977645)) (lf 9150666052579048063144) (lf 3506553)) (node (node (lf 12953329821) (lf 108861583835156) (lf 12953329821) (lf 12953329821)) (node (lf 125358554259588) (lf 8707854109065387671632) (lf 125358554259588) (lf 125358554259588)) (lf 16175145169) (lf 7084387479601361141788))))))
set_option maxRecDepth 524288 in
private def p20343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x341e060814a8b2b165425f44078a7a101a682c61308111cfe39f84ba9a0701246214d0182e201e267fc1871951174e2e984df0a6e33f6245840299f7017415e808a99f3083c011414d893e053267bc47b0c2d33d60c0802d00f533ce2d08cf1885612f23c4c1870f1133be28d852b0c2d33b623883fc99d7189c2b984fb0a5d33a634186a499c300fc6704ce78dba127c673814a829f1b7424f814f19cf004c3834ce5893e03040a74cbf8a6e19e42de4c81804e01d263dc1bf0669319629e85cc98bf01240414c3b8542329a09cc13102720cd210cc21900292f660248084948301740454789819203f23c3c077000202123c1c653078a0d923c0c2c50ed11df60d9871d0eef003404147758b120b142e0428580ba3232139c273050a0cd23b9c0490d6e1b0c0424765805a317a3a9c29f14811d3601b8c808e3b01c463243fd87e20ff2201c3f30805053e038814e829b01c40a6414b80e2052a043c06f010d02060378080810701bc041407580da01d203cc06d00f101ee036807a8e272f642228cbe8e1f1c7438746db8e3a1b6a382c77d0e091b2e38986ca885b1e0c21646eb8f061baa254c75309511ce63a987388e4f1d4c39347478f121dca39ec7890f0d1c463a687108e0f1e0438340158f020052396c7810ec91cae3c087468c131ddc30447298eea1822254c73d095110b6395842c8e131cb421647078e5210b2193c709064d1aae3838326802b1aac00a476988a201bc61d457d88d231ea29ac57d0a691d2e3b4874a98bf01b40b480c118be01ea671c54704b5338619a8139062603ea66fc53b0c2d0b261648c568ed71d343b545158a2a148430b4217842e037266ec2bd0b7d336e0298055066933662c485c099af197425e424585020cd211ec245003608f266ac1c706692f665ec844d089e3012145c28b06691b7e3c186de99a70084080454d8b0e161427d854c99a318fc3544aaf947a244447f8167129528f651e816302f629a251ecaaf02e228f2520c2a1124d1ae63c186b8922b0a8459346f58cba1682133c02704ce01dc37a82ee920f1bd417648f98d0a0b542e7436787860d9a0b2c8f902f205940be890691f324540c2817311f1245648a816f1481333e1ea82ec8df31c4c37c4ccd88ca185a665c5ef0c821a823b9c7730c11332600f823e998f1d04399475f8ebe1e0c3994779857a0bb21f7c33107dd1b3e3bc86ce998b0d4c19a46e98e261ba2661cc93066a19043544cc186260cd25ecccbf17be114c5ec4cbf8892111c5f74ca189e63282308c68f09b9183630686110ced32f62f98cbb8d06173a65cc3c3196f19441b24cb5869a0fba659c3030445318e09d8334885310a42128c6299630a7c14e89608d831c4c36046e78ed21b9a3a0c7830e811c163828326995f022c02880bc995b1a0c27784dc995705f425e4ca98192055a653c02700ed32962248b50994709fc03546e18ed21b82559c4eb1565328634184dc993f00ec035466d8cca19b430b4c9d80ae102a64dc26518911e3e3c783d8993317bc29e85ca992f324403b4c958cba0aa40c285a1186a01e2649c3dd07da0cd2648cc350b41323e60484eb1579323629e840a9917047c0f5806b191309741774c878d52171c35146f78e9a1bda642c6830d3d320e13b833499030a2c09d806a98ff01b4016817500e91d863a6876098fb010c1ff4c7b822a125a63cc0c9004531de1a8829098eb03c4639c347063d31c60cc819509092ab64878171155931be196832903b51cbe397842c98db1b0438987368d6b1de435a4c6b8d8a31a63c1875e98cf05ec532478f8e2a1e363c7878c98cb12940d9814a98c703040a54c6198b201da38fc7830e3d317e0a58c5d8dba1ada62dc4650931316636087130e4530c63a387810e611bf63be86fc8e171e3c385487d82e221f2179c3bb05e5144e289861685e7093417982d687930f242e647018306241a358c6b10e012796318831e8ef72434497816711f50d0e38c877d0ef5075e1a1831e83a7074c19881d68ee327940b88a128e371ac438d476f951225ec0b18ac48daf1df436b47598ede1d6237dc6d302511ace35987710c110b7616e86d28dab1bec36a454b89f6152a38bc7170df71e2437d47038d661c0c19346d9823a0cd2357c6af0db12b263298616924b2b2458d82a712492c3e1548b0e86b319241ac473b8ca630c216ec78f0e750b6e16d832f05b9050e088814298af083c12d46d18ed21b4262ac465090d314e0dc875b836a0cd2309c1110c17119424b45358c4e313227fc25509fe1522298c60b0c2612120a3c5310c1a14d209fc147065a04fa390c3510c52190a1a7c34f05210f6e1f583db06691ab6356875a89131de439044838906183c2444c518c16184c2404c4f869e0a4e0888144851f0a3c1958292989b0d443214c4b86a6190a624c02f053201dc623c2eb0deb1ae43c186f4988b1af43a1c7690e851bbe3a686ee98870b1404246ed805e1bb403b4c418cba168a03bc06d00ed02160378084987f13fc12a82128e4b1e043924c3d8bb2167a61dc04f010930e635b86c38f021b0a61bc13506691b763c086dc986b1d843a686be8ddb087c35d87790dd930ce128833498630f141b44c2f878a194c1b34c2d845208d40114c2b8b92095c2a6428784a2152213ac111092d08c614382750669089611282310045) (ReplayFast.packedGroup 6 0x52e24f814b18ba01e2710c33305bd387e1b78b209c332c5414e8b208e0b18ac70c404d809601343824e1d8182038a70dc349063d38661a486429c2f0d24315831c9c2b385451f8171157538560b1817b14fd384e0b48a589c2306a452c4e0f85422d3a706c6291895382e34381c509b937c66f884d28e9f1b2c3a74e0982f601e2703c039061a09fc11d4e0589c61372701c2eb067a0bb2700c29d030a01e2697c02f1a5d37fe138854118ad35e66bc82ea9bfb13ac22d4dfb8cc6185a6fcc3470635328e01c8ca29bef084c0114df5998e12f2664cd23090203f200bc017199137ce00f84ff081537c63a786cb010537be1628c4700f137b606681b502ad37ae18a823a9bd306346b74de7832a0f9c1d44de584de083c11d4de3818e04cc080414b82e2052a6f0cc4500f1377e29385190c2d37766ce8d969bb713946ecc44708b5375e01d83fe9bab19742c48c908a73092427cc4f90a71374e0d78c5e9ba311242eb845a8f271e4c33e4317847e08f410883170c2d373e24f8167029537363af859e9acb127439586c309ce34e40d880471ac9372e15080769b93046424b4dc78a3e16c2687c4bd1a1e1d12235c48f01a211aa6d3c62f09090c9633885b0825f369c03c4127825e0c940934d3d80be34f26e2c77d0d6d370e6818c1a9b8305bc3be4dbf8042006c0804cd3807e334c1214dbd88c211da6ddc36502b536e65fc8b25179934de0b186cc99a301742044b25883a236258dc0171a8d20ae0ad8d3702ad20a601f810101ef008412040e981ee03a40114385870a0e2c1bd884886ef20a41b887df06da1f8a1b8c82906e20ddc415483196c20aa4592476594be2d6c3b28a0690531f84414838110610a8e14e8b0f16350a5e151829696cf2f9c5e6841117f120de3358cd0906706641d2482f96ce20dc417836d10652d9e5b3883106f220aa5b3c373070620a239ec73d17aa2b9e20e8bb88e7b105420c8bc0821f03e439e410b821e042c0114ae1806201da4a7c44b0109248e0cc867309850a8e15082a28efb1b7436184550ef91e4608a80228e7b18dc19042a38e7a2d9c1518ae08e7b0a7414c8ae6852f20944a78297124518ce335863309850f6632283d90cbe1cf43c8491b8896021a412c2a105360a7c48d45558aaa159c2b5882490cb05bc03c482180be102a40fc03f01f5158606380fa8abb158440f856b0aba208240fc561104e159443245618ace15b42b0881e9b6f336c0354db58d6e01da6d9c58908921c1a6d8c5e308b534260248d090d6d36be2cf850307fd36b615085d90b41352608f8d489b571ddc0a54da98302365c6d3cc450975369624e84470859368e0b182a100f136860188d889923324403d4d9f8316055a685c49f1a153676636845a9b3704ec18780fa9b331afc36480770002020a6cbc02d030201d236ac1710d9b00c403a459587e200c4238818100ea1adc35d86bd0e0e12243a1859507f910a609181610182037c36686c30dba10a2185c30b0daa04aa3aac411082a233a36dc6db0ea9094e0118253066904b608381e70259365600b801f0485223e6ca80950132223a6cacaab012622ba6bfc0571919313629a872107fd189635386a50c4a313231ec02f0a1635fa1ecc6450cf50e761d783d886870e7463a4341868218f41a183d89b2700bc6c8c2a700ed363e00080749b1b17b42e646ed8a161bb2686c6830ba10f0e1e18ca899ef13bc686447f88fe33da6c5c0271b1305ec03a4d87830e06ec6544d85854e2c9a6c1c6cb0e6d360665b815c9aff167c6becc3500ed35ee01680769af31b0c3794ca38276328a6bbc4550362021a6bac541066935ce3618d669ae300740354d6f839632a26b6c11f02011c2614d85890e12356a6b5c00d00cd1c263b087089ad300d428883fc9acf013c22880829acb134c24584089ac70b140434cb982b632e40ab4c4388ae310a16cc33305b10f0e1e1815a9ac311942424d418362139c6a04d5f9a2634e43658744885301242144d5d8352317a6adc511187b162461e4d59823e01aa145c2770515355e22987069aab0b4c16a83349aa7022c0e7c1cf03a20cd26a8c4690931344e2738d129a9f123c235470f845a008a304c70f0c1135361078334842f06ac252814a802b085c00a405980b2016c19a4cd5839233526a5c7390e511b8624f81a90dc2052a6a4c0bf01bd351e00f82409a8b1a0c2704d43892211aa6a0cd3903de1b9c3634d3f807201ac13d80b89a7b018419a4d3988aa34e2214c1a90852020a69dc0c101bd34e60d880829a6f0f0c1b24d35809e11440d481631a67020c61c80749a6314f42c04ced98b233b2368c6d10d7934be14c80769a5b0b1469442198432038a3b2c1b30ec934ae1a5828c9a5311540d980869a4f032407d8d25844e008a691c0fb0c6e03f21b3c65106cd348635c80769a3f03ec07e863706391c7606081690e39347611d823f0a4e0c7a659c46d07f632cc07f4d1b8d821cba68cc5e718c91d6622a87589a2f084429d8500820b008411f40ff820a006407f4d15878232da3acc1b301051a4633486168c9f1aa4353864f0d2114760f9808a8a27147428946ab8eb21aaa681c4571a05344e24e84ba986f04f461b4d1189260472391c7231a1f1b0403a4d0d8d061362685c0c102da052a08bc113022e008a684c6c301051b8637086c70105)) (q (ReplayFast.packedGroup 6 0x24c46d82bf11aa112402e840b0a6e0b0a0e1c0311b961ae42f180930386236c15f8a4108920af42e04779812636e23abc54f01263a9a261ce030f1e0bb2090ca9f1cd62d3c2c781210062372c35f8761101e0a842618d5b15a1130e5848511098504867358b4f0bc600c46e586b90e6637645a58e6b0b1e2d3c40780311b961ae439981211ba22d42090c4eb1692138c735858f169e203c466805d0812124c20585370bc600c46e5841d0d7e1dac03981210eae049415e8caf03a202f46ba8a008eaf017446d8a351aea074434384dc898730f45a8412189d639ac2c78b4f101e233410a85e30062372c35c87331bb2107435d84890d6e1b7435f86f70ec20a842a7806d07e2130c1fe850d0a0a2d440908db289871d5c271846d07f630f42cf85a50856195c68384c30ef22a1a466c4111665203e208828516651de60e581931482333c5d74757834e07a43bc8a408b1f106c5a6456384fe30ca27cc18b02b1131e1f38189041512a610880228947163c2518706894f158c407421782c6085a161c5890bae01b403b86bf0d6e1ae43b58db30e6616f4263845a857f00c46e586b90e661afc3b587610d6e0a8403683f11cc2233422d85891b6630f427185a10c8e143428284ad118e0b0c46484c7094233642de8747057e1d5c27c42c38b12070c2e084dd057a0afc33c8eab0b7a007427c8e9d0eae221c253874684d7311c6e5412588923aa2090c5891b961afc3b08dad0c8e1aec36786f7054205d406180df03d6049409082ed05de0b0c15f826a8187030c06084a89d5f0a6457c4ead8af218124fccc7f13f1396e2298e5a8903032c2404eab8386022a2e3c5c70b9215fa754c5890b7d3a9e46b828511893a9662883689d47122c0d38c309d430a7c32e85a49d3f19740b984bc9d3b06dc6cf431f93f60c7c31884c29d3715f42074d298b1234a274cc65709853a5e232827501f51ca6010881e889f16242278706839300fc0e444a989521ca274ac4eb170d3a4e2a3840e852715f408180fd068e0a4a6a7cd4f0c2d3a4629b840a9d1b01c47464dbd88c2352c6de4cf382fa33ca747c6890ca90c2e083830a9cff00841214d6d83de02fc6b64ccf857a333a09dc13b1cfd3a3624f8db285b30cc416c4e8b8ec21692744c0cd00453a1e01b8133018e03f2742c27f04de0cd2741c18d02b509ae38186f104d53a0608683349cff0c4c40f4ccf853e333a614c5dd0bca30a273ec4e9191d35d63a68d7508153376224858919ba2902737c03904fe39ba73dc2ed19f7069c67d4e79804208ea660c2d5148107260c78e310192040c0e381c919811bd614f86f49cef15f40114d0782c2341a73ac49f02ce12ea384c3f10e111cfe24e84e702ee11c439f4e7380e2127c6fe8db30e610916138824498af37f43c387308b83162439987671ba2315c2e04e71819a0572702c41112b5315e33c8e048a7f14fc62b4e6b9cd62cf2737c313047512960d584a509a5344e0bb8d129cdb03240c6881e9a2711c46894e5b80e2396a735cbdb17c939a6288829b0b3d2f9620e88a897b7023449648d188222f92461c8d10826107c46148d197b610544684dcd9b9a3762733c41b11ad1bce39686f29ccb106c4b9470f84721c3a082c019020935be13c831304792ec618a8195151b0f8c1d44a6b836e056251eca3d02de06145464a3d94d605c45da4a1382be05e40ba8a3d176235bc5094ab1956206145634e6388ca120260fc449088e307a730c449088a233272fc17b1a2539762fe82d11975396e2528706919f2fdc20f88ce9cb317ec6e34e4b84f2392a72bc4eb09d22d4a72ac113021a207a178c1cb05e2022a729c0c9031a00fc18a81029bb313a46ec4e518d72393e3998dda9c9b367403a4e4b861a08f2724c0c902b9391e1d1818906d1391608c833482a30e8c0a883a89b1b14f46c64e4387b60c02720c10d0281382e18a823c9bab31b46fe45bb884e16ea664c1151991349e1548dd486170cec18546e182ce1b82673c03f1a4d053e038814e8f0f01c4673438588961e1a0a5c17102950dc61c283708c7b0a9c31e47758bb21dd264ac06d192919be156866e9bcb13cc7054429805210a2432c2a910c90a8e1b582a2961f0a845874d9b806e366a6c6c2d11b19344602f8d109bc700dc6f145538072379229cc5530a71248e27a89229c7f06ec6504ce582da3392087c347021d0d0e318834298b7044462d466f8bf6147c33785b09c7b04340ec4e3b8bb216fa618c49d09a516e62dc84d48b77127427285b70b76376c61884d49c7311b43c44cc9822212446644e37806e032409b8187015601ac07d83451a4e0a323c4c037026e1e221e4c3c90b9538d627d8575050d37ae01f8dea99db00c46768d969c67149463e4e31831e32a2717c5e10b3d356e14d8d5a82ab06241ae81b902a938b60dd818902ad38ae2738e29893a36a2713c7450d82365a712c2c51891388e2f182a11be337f46368e0881cf039c0114cc19a1233023c2c49d09791ace35987850cbd34ee0b08d3a889b0fcc24e844d0e0d364622a8d649b0b06c422a84e7093a37c26abc455010534a624e8d569a13018467c4aaf822205020b2c165155d27ee31b80f918e5035e06b89fa95972b2c6c2892687830f042e74c5d9a12320262ccd831a5127a60188d9118b235a230dc16f02fe27a21a0c61b0681) (q (ReplayFast.packedGroup 6 0x148621b8095110a375439986b91aa6364c451889b113213a424e8520910b0174205853719a210dc02085d7012a39f46e887330e6a1ae43b58c81024a057c15e8293148211ec6e4453f82c22cf429f809510da058459e853f1109222e0048db28017002c0088db2910b10744a9453f812a2c746a5853f1dc61ccc39886b9116e37a44458eed0012221245bc8b71d393b8e2eb84491dc53bb636681631111352e20e85d7089221bc5e3853f80ba334420586010926123c29d85410a7d2c7658e8d4a9117025444580749d3b1b3403c82a91165375604a87aa963b175c20e8b1d1dc21ccc35c8c811b26058c5668dd514a52c7620e85d71dc21ccc35c8c8102f22c720e7c2ab039d09b635b8da0839f073c6f98dea839f01741368279039d3a4637181ee9d07140c23683fe898303241af8e8282fb05f42604dd58eae394c3098cd0839f073c17a4d6f87ca0bc63368662859b0174205853b0a82334424980410192072c178802305ea084c29282cc8cc71aa435286410d0e0cd229fc3db09de20dc30b86810cc50586772809502c2231477281610a7e2cf44ad89798892175c4378879886e2f82437cdd51b15058659e853f012a05844368095086e21bc43c48d580123a32437c5d708923b9c4694869801201d23d5c5d71bb223523ccc86f093a3744290c05d081614dc668848b0bae112439a87310ed61cac0928cfb09a5074617c8a4082c3280459e853f02c21e620cec4eb12dd05860ce8095027e0584210897282c3017409185d719a2102c249848f0a8214ec0e887ab02c21ebc0e5890483a318040e883db0a411ebe52082f905ee1ebc0f087bc8f57048c02e8e910e351e6629f8b3d033a048c02e840b0a6e1de438d81770f2b10dc4b7477989d225c238dc5d71ba21cd439b86e90ed607bc67d812486ab13ac2748978833b048c02e85d7089216240368c7f02ea3b9c35f86b70d7a1ae43b586e70e6637446ec8421081614dc09285bd057a0ed452081a703da0d540ce8337886e302a0cec095027e0b842a086010396175c3cc87ab1b660674325836b0cfa1e5438d83d7066e073a1aac437191d07461ed860103a2135c11883548a431ef40f487ae86ab0cd432085870d420d5429285210cda0c8a29fc095167a14fc3bc88bd012a399a3bcc779167a14fc39ec421179514fe59e80950e7a22f404a887b012a1d54434805d0bae11242c48c7f0d7e1ae4668840b0ed61ccc29b85411bb2116c09285bd09c60af433c8a410232025474e83db0a7d1cf659e873d083a28644a9812300ba175c224858918fe05d435f86bd0d721dac37387331bb2116c271840b0a6e150409285bd057a19e452081a703da0f3c5e4853f8c0214fc35348a38a4a09f44514d5380ee382403c802f116e226445fc27d0a4a3362166c03f1ade08fc00b8105041e0b346a94885917e3a34442431f868e0c7a775c1cb01153ba60e584da9dcf13ac6ee4ee59a96106459e42f585ea022a6a5c095115111d66a584749dc737f446944c18cba1302434c09510d13b866ec8bc89dbf0c1411048ef9dbe23bc019891c9dbf00bc01689f08ebf1d7c65742cd859a094a490c039124129a627584e5122d28e6050892093031124223898082d305a45344a15875205440cf49eb942a060451c47718ee205bc0c289ea9dbb05ec5094edb82ba055c0c4836496772cec1538ace91a3367403b441391a2106c2094ed988f2032c07e488b82f622aa43ec87d02f6058c4454dcf88e2303227cc27904da0cd21aec1b906ba13e23bbc1a90eee373a76bc057081138761818e1c890f03442434ed5940605ec4f64bb3816227b216fc32b05bd28e60bf8bb2942b28540c28a389da705c43be42df86520b7a104c2090601314e6298156855f0abc19249dd88922772768c17b16913b3e064818701f528ee0b88a3a9d9b32dc2d848918cc2185a43ec87d11213b2e0b88a429d9306c46b34ec786a60502762c3bf0b9d34860188d208cc7198c3524ec185963b02654c18d19513b0e15e8eba9d830b3c19a48b782f205ec45b4ebf82b6034430b4ebd839e0b2602e826d0a8e0b2275dc6011d6d14fe32081ce80b7016c29f4eb9901e2a7a75bc3e50601228e15488a29197106c208841d119529ee0c2816f14f5349e0c38d269c970aac7254eb5854e2b62759c8d5082a2f8a758c41117d13aa65fa841117c51d563aa83f91d4f1cf44624e9d97ea107446a4d1b8b12346a667cccf0b493a2e15583009cdb3a2c35f4e6b8ec21682730c0af115118d631a8c72881b015c2064e5b854e2b426becd3d0926103a6b6c5110a122c12394c3150e51006e010801b0205349e0648ce08e531ca46f548a399b2228a683c17f00f533661558e0a91a323445fb841388262f52667c0311af92ec61558bb08f1f180429e878f10421e1411845a18b12175c2d04caf8b12175c2cf478f8c021e3a623c9c3082226ea46dccb70f061a92407c80f119b02ac4544881830a349a407c0b10ef11e3e29e8c8d0b0a20840308641066a1e1616786850ba11de620e8b3c81030af40d380808357085c0d58d6c8eaf0c5473645c1915a396c440412182422c5224ac5770d450c7624a860f08ca3a1c6f181950639160e29b8582857f139c3c2412182422cf20e1c29905422c1a090c58f0a9e0484735803107f20fc420e84110eae1de42f182a10386) (ReplayFast.packedGroup 6 0x39e07a80e68497093c1254223893a13941114c2983521df4748486f90de1d122dcc1b1093a112c27586c50e661d2404385b91bf92f4668981770e8a1ba40f74b278b260afa4bcc45512f12c760248d84885b30e469c4013889606a4370808300261b143618731085913f60d8889c8497092c011422388e236a20e7c1cf00f1087634383c709b9001e11180070439084e27e8212951f06c40d48a8e95db15f401184050236126a0a2c06302892b9e0df81c51d0921360b1884c894b36cc252484d8efa1adc69b475f8ebe37422cac51105990ece036849d08aa16521c8c4711c550b5616a808a871b1d540b88dc487170d1419a437d87660d621bdc37b06ea0e341c5880286f70dec3fa839110990dee1be837b0ff921261c6837d10910dfe1b7838706fe213246ecd391b063762465c05d1d5602f2151c03b0527015c0354271854623720e8c1d10525016e138805a918717c469847758bc630a22fec8cb1185146622b87748a03146428043c381920f0a157c5fd055d2b6e3148e62955f0ab472c4115822a354210cc033043100560198014949b00d4659481d903a1b12509c0c907860dda4fdc03b0a4a0a0c1ff823d13f6327a4bccd651b0a1adc6c749578bba37ba49bc45500de1b0c38380111a7104962eb8124923b015c6ba48ff8b12114c71d444f87e6113a476c12f0d7e11b43b08dae91bb2c3c59348d580ae0a0c2928c9f119334146eb48698e6621a439845018422150c28048c78e6612b46e8452f8c2a14ba45bcc6b0f0122d61e482d6915b16246d648ab858a326a451c3cf1911227622b8d629137017c06684090232055a449c8210c15221e1508eae9107220c5e6488596d62e1c2388a1091070a9c1508ada8e4700c439183fc90ff2f3449b829b123921f66bc808490e705dc6a048719cbe05ec6af8745000221be3608d8890d7048405b48698dbe1b0c3bb484b8d86310a37ac5890bb21bd240ec6b90ea9205e2798ce8901730d470447ff8bba112422d47bb80a2022a2d1c0790d7e1af43b0874319e2168a18ec31d09351ebe3148d60840f081c1a68aae8f570cac2a443778906032409d803919b60ddc0998cf906690dde24180c918a21d5c6dd437186ee0dc43d587f506de1fda3d5c37f06ea1ffa3ccc7990ff11e9601f831504851e764a588ed02da23fa3ccc37507162002243cd9f1c62121a3bcc0391a8e01aa3aac17100e91cf6234811501a51c6e0248d568e33069c650471580ba102a385c2ad04fa147c11e46fd812a0482324c4e51c5118f639987310d721b0c1c2461f88b202e20f3c07f0171078e2f28c9a83bf078c0f381df100d078e3dd81e30f4917061c18373109514fe21584be86b701cc1ad452180663b7a216c741089601bc2758167093e37f42168593097912963988dd088f335cc35b435b88b2018c05a41c990160de43ff41498c3e192438c87150dfa1c2c184835b01aa05240cf419d828a03ea0b0c05d19a2102c2be85411bed01067728161167a01040ce895b0bae11242c48095039211e421b88c702f632546fe88b50e661cc46f486b9110e235403a447992f20722166c2a71b26073e61a8cae83930254753419d80822cf4772895b0bae162404a806d033a23246ec87330d72072421b88c702f621a46d241c9812a06743aa88ba833b175c224886f10f22b9a020c92d0392067459e8161012a0b3421b84791dc61ccc39886b91b2610dc020805d0b6602546f98023019221f403a807900120aa40e78e8d1155073e04a887f039e220a23cc4370bae112443783558842302a166c1d1012a0a4e73388bc83a3107439e41c9833a058459e81c903a225c41498437059a1de402e840f0a6e25bc38d8904859b0a4c3bc8dd10e621cac224848b094a2412149c5b3008201740648df30045074604a81d110d6106c43941d1883a10844ab41c98b1202540e482930f561ccc39886b9086e13dc0e8887d00ea00242e041d18b66025421b8e7d0f561ccc35c8731008201b402e85d70192008c27f840f03a201d40048db31156127445642938b660724020805d0bae112443784371cfa13dc6e887330d7232040b181d1081e13fc01180c914b507460af8041012a0a4c23d8613092e04640e887af03be205a0e4c5b3012a072416687330d72364c1aa803f00ba33446f98e7686ab227420d8892859b175c6ec88c1083623720e4c5d7089221bc20e8b2d083a01742eb81c908f23b84668840b0e6a125c29b876b023233720e4c41d0bae16240e482cd1ba21ccc35c8c8102c6294a166c4e908422f420e4c41d03920b346ec87330d72364c56642cd97a218f4576419d967a058429f84370a420d54166819c8e37059c2eb84490b1215d4739871b034e079452081d105ee1e720cec05d033a102c29b85d7089216246e887350ed6049415e8a41034e24144b7857582ce315a1aac161167a14fc2908437012a0d542ba879910e115d602e840b0a6e334421b80410bae02546e887350ed6049415e8a41023213dc24b847b07fe0a4c2b8857502be2074032871a8a43017420585410a76334421b80950a420b34249848f110a3b8c43e87330e621ae46a98d9300ea228c00488991d1a21fa442c4c50bae112443788850e661ae46408d9302c6284c45f8a4c910b175c224886f1ba2138c70a860107b635bc6408663174e1afc32b82a91cd5)))) (q (q (ReplayFast.packedGroup 6 0x2d3c22282a10bc637c454f8d79057a1da436286b91b2e364c03c89f7160605c46c38a4a9af317bc65d8b4a9aeb34c45958439169e13942228739005e2b422c1c5830805174e02786c30e4a02142e98d6681cb140c0724d7388b2344c03f80b69ae303440ae4d6f893a13946fa8dda9acb024c4e84d63812626726b0c4eb153d357e04f8a9e9a1b17d468649fb88720adc4fd4d578566382a6a9c0c902ba32a43c14d5188b2079a6a5c3cb0b9d351e03f80b49a8317243504cab8822266a1d6c65d075a32aa44bc419112d34c6689892c9a2f047c64f4d1388763442679c65d09d637f4399874118d233ca688c411165533e6046899a99e310644544cab8cba32aa674c0191ae13376050896e99af048c5164cb588722caa659c01713f5174e0d382bd0ba5231e2e7808909b9113e2c485d700da00bc1538d93192e1adc35c88c7089d326e34184f69913033c6ef4c81855a147c5578105197131b614d84608e9b1d3468f44bb88e212ea488c0e3001a310a003c50b04ca001a152c2a7054a2442635cde9147d319e0c28cd6800f1694003838305dd22f63308690842308fc11e82110c6e185a190c637068a0c8237dc8bd012a26da370cb4d084222a22aec437165507860d9845502e234ca0efc1df03d207940f087a881cb11b46eb40e181ca00140704555809e114437080051a6909666c184fc84ab095412c8022875f0cfc1d786fa8a9715742a5855488cf01b42338db2955b2ab40b18c66955b2ab451f425b80aa096a3aec75d0d5131861f386a884cf1784133459f82f20aa403c44618b1211842cf486990d20492401c17b100516d60d885b498b3080427b45138d02144a62bcc0d170e178c5f9424d849a173261ccdcf14650fbe19683ee97a3236c0ae4bc59582048c51942f385e6173a2a6c32b068a15325e0c45910750f5e2088b7486670cb4199829087570cf41d5837307ad0d6e0ee835a9093077476e4273818e09ca123c33d048d0e1e1c388488a2f145c68b414386a6050a02dc2d300b52c760308dfe8357058c0d5414986f205221adc07f06b52c461968d7c8083077402044a388a6128a47bc1b3147d220e1dd8ec490ff220c43f4869933623dc5884803836234ca36dc593089918be6ce80788c5b127c227462789d621a22a2cd03054230e4653452d8c5a14b2139c1331a2108de1398e42845708ac11b8022839307241b68383100504561028137022a071426e84db078a1cf40fe8158822b10e400e8137027a00ec0568c3701561b6c0fe81f70406136c08a873d08d2102c23b854102b2151430286531592189c1ff8e0d0c5e1aa2313c6270c5a1aa236dc1f709b9049e27686db024d2aee0c481bb02b120ae54a882a890303fc24080fa954f1a2c2e74a9581a2377a51dc1b51ce1253671384be8aaf07442ab8bc0899f1c14390810084d7176415084cf058a0004135442d885a31fa313c6270a2a190a492c203196901362ec804d0b4119de32886768e9f39bc010813a80a7014c74445b99716274404a88d6896f0d341dd81eb066a044427043af820e0ebc38143d785d20f5a06dc4b701b5022e69e840e80b3016404545b7988e26da12bc5cb04ae173a2dac49d089601bc27585b91b4a16dc2da80870e9e1352434c44b10d2116a48cc5e70b9523de1628b3091a30de43ef48cf98b2376a43ec17916411e4633883150566379a3c6c0311b951e2e22588d08ec73674697475d8b861a8a39ccdcb18da36c237fc3e7102d004636185890e0e004462146d38162293a358cdcb1872310a2cec671119d0766196832903b10eb6215859c84d30cbc1948290848f091c171826886830eb41a0467d854230f43ae87630d861b0462180011b95197e2728ddc831f063c71883c303b118ae26a82bd0c0f19e42e7448d8966243223bc0610a8e102a233c4ad115911862f1804c8763042c0a0438f87ca1a82184c2a7194d0b7627b824b8bd232ea06dc38f01b60c220f5c3c71d01054e01d824b193d04a60f583b1025219f43c686d2825718ac70d411b8c560d24190410982361e42076c10908c2036424682dd0255034e23380ed02a6034a184c61d06121bfc35887390f1611dc303865e909703f40808315034121062458b1c8e5f162422b872e8f2709f411e477398721c6a37cc773194d192e6538c351879133e162845710f90136224875d0e5a1d8c37c86c3058a1464621808705da380c1d8800b099e013432587928c8b112436182c50a32310c04382ed1c0619141d8800b099e01343c9456d809e212a2b5c6bf07fa1d842368e990b49159e2b387dd0ad6204a2b3c56d0ace1f6a1fec03118c20ff20e1c1c312591dee3bd817b14751c0601c8700907702f437e80b8907300b447b44b3954e0a9c54a40f581ea20e42598840907312dc25a8838896712cc41d41c383862492380c26f0e0124262738bd08edf1dbc541816702e2246247bc1811b2e1b4407248eb8bf20ada467c5f90b61219e72b8aba8177048405d482796ca06140b988fc8f3b01847494771921225340b9897a8e03083c11f41698e021e743b8818102d11e76380879c904705bc0c28a888ab307442ab8bc4846308c42c3455783a2233a2aac5590aaa155c2b688228ab315544338559104d1c0662b870111d605cc47b470182d61c0262bc17f0ee1093e0bc8aba81eb1f9c3f684b10fc9) (ReplayFast.packedGroup 6 0xa5454f81eb005a2c8437d835a83d710dc59086fb1459066e06180ab153e030c07086d9086e02542608d31139a025437d89b081c3030c69880e1033610dc0558a9f02ea113a0cdc0c305fe29ba070c0c314de021406182ab003609ec01c8d310802066c17f84370a4a375c72580170f260414380846d0952327c181811f18b607ac63f86d101c107ae5018871140a3aec17c81eb0b0230ac27042ff8336021406182ab003634c4208827b13fa31fc35b86c31d861da20cdc08501860aac00d809504f634c436c84370a4a375c00b879308da327c181811f130620e44cf401b818629bc698801b10fa11d200dc47d08ea057c46680c3010a09ec68982ab19b2066c394851b026e006c23f876e803711d4200847d010a030c13d815f05561ca46f588cd19b20c5400d847b0a56312c2a9854b05fe0ea41d0865119dd11f60618a6f082e11d46988175146111d60618a6f119a11f42aa84171a62130420884450b7201e435b86bd0d861d0c6b38ec9034e1b6c2eb8df108e91b6e36d8c19182232b460545b98aaa105c2608591106234c22aac47d0b722334061808504f633640cd851b01562a7c20b8d31010a2d542aa847f14bd1bee2cf86bd0e860aa42758cae88fb1bec061419b88fa066a2dcc5b90156030a2dcca9f0b72105c26085911a6220c403c86bd0e8634c426088cd0db60cdc46646db89d632bc5d545b9953e23342dc8417010a030c155827b1a6211145038c7f0d6e1ae43618733086e1da45aa82bd1bfa175475b45b981860b8403184170b711b6636c80c3962a030c2608591010a00e4689898d05061b6c09b8d110a4a01ac6748017056e26a618a8195103d1b6e2228d3109820a842f18a9f1be234442c1c4371691143e06484a908fd11d660584371795030e0618d111a6210dc5da8a00889f3b5469840c39a2213046988085088a11d453f8437050614946eb80c3009e143c645802d00ea1adc3928583170e34c40168445009e34cc0d3806d0db6113c5c4450f818601fc689861e818711d42878a7f1a2202142928dd7050610dc23a84c10b2234c42228459153e27e435c87331d2a116c6e885d518ae26a45c785870186014432087af1712327c7208d44991711d45084a7f88ea105c5c544759a2213040428d31088a0a8403c86b70d721b0c39287331b62138c23a804f1ace069c4c68437050614946eb858309b62d2469884c1054201e435c87330bc6376c5a5498d882e2d3223acd6308e9160e24587af0b0511d62228d310982344404284750a4a375c2368283086e0a8403c86b90e6636c435d86cf0d7e1bdc2f1803908022a7c2758cb3005a32fc4c68c8b1a7629fa4c6c051163638744c64cbf953e13ac2928dd7050610dc27189cd1cae01447748c5b193d32ce21b8a2c88eb13042228d31082e359415080790d721ccc6d88a9f086e11d2655c52519652ed60c08b488b3b147c2ce419b8556066a466c411119929be0558a9e919b105c5e546d9812a32aa260c8971a2111fe260847f1ca5191e0bd81791769126609b84988ba304dc3ab419b9bd6066c18a801a864b0acc1924593893e3a7a227c4f309b503de00c80f6810b105c04243258bd20c92042c0851a610afe61b86d8810b104404240c382f601b422286b70d7a1ae422687430e660afc2c98dfc810b2b445a680c3119a2cac042804f0c8e00bc537844502f634cc0d381b11b121adc3618769057a225c222844f005e362435b872516a217445a54caf82f619740be80e50b4529be0178a6f06b70d6c027844500ee234c35f86b70d7210e414487610ed61b0c3928733181a1da46b38ec9057a069c60486010ba2303c6578dd10bae162428184e30b0232fc26e4647810a191c54f4a6f854e10e45ab48cd919a0212061c0c3054e2cac44bc439169d030e44b8085196a2a7c21b80c2919b33c437dc0951339030e01780770d761b3c35b86c30d7e1d84255806d07e62f3437d804f1a6a3b246b38a6f1792069c7188cad14322f3c0ba80c28df7106437d4897810a191e20c88cc8a1f024c4d4449999ee32b40cb8ed9037e1262283c09311cd11d62758c0a88c7303c2728c14810b10446898475010a24f210ccda51c9d021623a8085171e11d456f84750a0e143c23182188a1f113c5c34507886e0862231c4391719086623a8b6a818736cc65785a10c8e141c28784630186086223ac8971655118e231847494c7198435048979a622b4444b84371a5e0a6422285dd0d6e1b0c3c08cf10872298c5ab84391be22a7c04989d294c7113c5a44897810a2d422e9c4eb02f6393229fc65d0a7e3252242c6370909021658a8d31010a2cac21b85d308321114454809308722a7c5a782990bc637c45a445d3886e111444b809308722a7c5808e23160d0216042899c897327344e985e31bb502162ae8b490ba62e2c2e98d3109722dac21c8b8d009e111456f8d930d6e1b0c39280851ace0af40d38b890ba317bc34185d10a6e33f427044b98ba634c46b98b6b09ca1274027806f08722b7c5c6802f1b260a9c36d81e10d6e1af43c58a1114c61b0c22687430b263b2425c8e39153d1b6e272849d088a00b40c08d971bba343c36d86b68ba734c46ba8d79088a013c5828d2f0d6e1b0c04282bd0ba6305c1258c108ba711145828d2f0d6e00bc39c84e3088a2d6c34185d29af335d46988b2b0872)) (q (ReplayFast.packedGroup 6 0x31c66481331caa0472185c05f017904ee0f0803f00be0904010820f007e0dd409d80bc83070c2c4b3818311e50c2e0c2817f144d05ce53d817312cd017e02f8b3c85f317b416783871a962902168c2d10169075e731811c83a72b6c204411982321b1c20d88b283a30dec3f688d10fc104e623b813882cb1a0c27986a680bf017c055843903a1046636388b881f70be407d8569094d03ee409855f102103ce40087e706de201a06cc03f1cfe03ca02fc05f0232078415684390a020e1c1b183eb06fe149c06c80fb0072015c13d848302ca08ec31a8d3e82cb00842d58e8f1a9d03660f0837f0a4e0fac02f8119070e0d8c0d081650bda0ab421c80b503a609ec06c41d383ae0ebc27b88071002387c3f340d983a60d8c0d0816501b20ebc27b8c4b0ace1f9c3cc87cd154a2a3c4d940d980c608541d7848309ee20343d487f90f9a0364311830a86ff0fac08c81e106fe078415685ed0b62005c11e863118e634fc05a43eb80be078408c838703420ab421c83eb083300fc00e8021018e13e411d8313066a3b0467143eb816a1d3c1f4c03f1a120dd21c3c1e1055a0efc1bfc27b01690dd619a8d3d19921022079c03f103e3654682810280bf017c71f80f2851f04ac0eb86a081e7078402f85ed01e60694147882b0d12173c2d58527023202d417b80571a7e312c350428f855a17b41f5855301a1090e1bf882f070e21441ba8856847f398c204405f8bda0784156828f00be090c095854b0832006401080cd09f208fc68e83e9060216ac3a58201190d1d2e0f0828f00be090c2a585ed0832033427c82ad0032008468e83e9060208fc2d5812b190e0784156828f00be090c2a58419003200842f680cd09f208fc2d58d1d07d204ac0fd81590f061a822a5c2ad0bda0ca41df89e5046616c220cc12b0bda106429381d70a9607cc1008bd08a9716ac2f6815b02ae1e0c0fd869e88330ab41f581f30a95090e14785ed03c2034412184188dff09e469e8c2c8833078414785ed01a21bfc0f9820103fe2f42121c2cf03721062068c5ed055a006401080cd01a208ec1218ddf04f213e47608aa68dff0a3c0f085ed055a0fac4158ded02b6055c3c1836104ae0cd41f481fb11b5017e2f681e1030e017c16781b91aa6173a147c1190bda078407981a5051e154c31a80b500ae34fa2a9c2ad0b620fac4f2827902090fae65c85b0851f03cc0d2811903c20ab405a803904f6154c11d802102ae07641f540f3823217b40f082ad01f6015c0798319051e31d469f40f383c20ab413d83bf00ae1b6c01f80c91a1203cc3a443bf8bda0b3c1df40f383c210e437f805701e634fa3a4cdbf1bc6318a1bfc3cf06fe20ba37fc0c9007e284c08140fb823202d202fc0c9007e0ab4147810301f6184c204801f00be13e411d43bf8b9e0efc18043eb8bda0b241678d4a8593391469e8408851f032418983c3197234f438785b0823317b404c82d11482173c1e582c9023217b416885cf051e2902164c1e10bda0b4452082c9055a335413c83eb06011b1e20e84211739137e091804910e50d963c183c106c90c0e0e2868f09bd01860308302875f323c272886683c311040f041e583ca0eba0f0cb3d087a07820eac617091e102208cc1d50232334223acecb1c99078656881e116910a3e26b8cd083c3078437f88a883c31084496828f0c921d2423a84e5093a346415e853d123219e401787690872111c20e8a9d133601245ec81e10d8a1b1c52986b90e96365c26a89fd034e33fa3b4c49d09ca111c6c486b70e561f7420347498c92107423a84390a7a24643418bc888eb107421c8bca851f24b432486ff051e21c443e84750ed222ba23ac49d09ca111c01782e108ea1d2435c8d89111d21f614286ff11ad21c63248285106310845a6428f8c920a3c41886ff1696232c05e8089194120c66c68e5d18210a3e49686490dfe153c2108831051e21c44188a41119602f40f981b71162223413285e50bd205c43ed4871857a078c45048319cba106c21c88c088eb17b4168847514811f7624584d08fb313ac489478988961b0c395862b12351dbe5998d7f0b1d1da62f28e511a5d1bfe37f8b3c8dc71b9437186df0d8636aa3aac44b036213a4269474788362afa394c00d1a651c0614c878a8dff19246bf858f19691b6e01b8c7886b70d6c5ba46d594ce2e5c0b88dc50da90c3e0c48037026e33fc76787890192348c0dc81b5061e398c36cc79d06691b4620d89d08ca3106c60544e1962206fc24985c909c103f607e8a4d04ba33a2324c35b1665181e151828d065a125a2dccb790c9228322b0c447089626fa098c03f062a065409885608b3b391c546455b8bd219c437f455586be0e8a2a5cd810b610dde3c4818719fe06e41bb441988320572295c02f005a27d20b9c1731205146e04f8964898306c447b447f805a341a23ec1c50c2111ee23784730e8d11d60d380890c0e1352227c7551b1228fa20cc7830b9d1046159831519a50d6e00d8b3c860722d42e642ff98722f3217cc7db0fb2156c3ee41eb85522c8a00dc4190035066e2338dd081c3311429f40438192010c155831508fe12a428d8d94818705c4444401b803622a2042c2b30b39006e00d8d11010a030c0558a9f01c222fc21b84c11a622c8437d8b4881c3006c04280c304f6130469880e10336344421b8cab0156) (q (ReplayFast.packedGroup 6 0x33402b81e1003a04ec29a8c2d081205942be413b84560782066c0eb03c20074293805f0172033409c8c4b0b56046209cc057007201ac204822902123a12095c371174904663548c9b0d4103ae2f480ea81f7006401f8103103e11dc1a7823b003e08fa075c05f027203ac0ff80bc81d704e400e805f017a02dc100805d0a3a0b4c07581a30b56046409580fa8233007402f80b703c203ac09c81a30b56033402e80bd0a3a08040f9820711b6057451d801902763552075c05f016e017409c801d03c20464075870e8233017c09c80bd030e071c103801d0b56090c08c413b86a21aa208cc1e1003a14a408c4019803239e208ec2690696047209cc20703c2007402f80bd016e017409c813b02ae08bc38741578272078402f801d040e02f405b813b02d2071c2d581d1164104ee29381b714d616ac6f681570f0607d400c8021051e08ec1a8834b0d4104e602f80b7019a078405e801d0a4e14a401f813b02720c4c24042078b5a00720fac3650ca60d8412b83348287096c42a884f06f2217207dc6a90d3e07d43c18e711925022623b82c8803b022400e805f03c217a410380fb0cd231cc12080690285090607d81e1017a02dc0fb8a4105a60d3c0a1c5af047903ee2f4814300ae327423b8409022203ec0e44143817a02dc10281f700ba290435286a90b92050c2074207924a080c47c80b883931a943548685198903ee08885e9040a081c7638d4105b9022600e80fb034606940f9808903c217a433486610a02185c1b28d7081f717a407d8089003a017c0f085010cd21984120805704fe279464e840903921cf412680b90cc207841b28057081209bc21c86690a02089430b849119260dc4125424d84fe033430b84911865090604480fb00be09a465b85af087204741a2834b06e2046207dc5e903c208ac07d41c98cd219841b28ebe81f7022400e805f03c202f405b80cd196e29ac0b484390b5e08f409580fb0ab102262f4808882b71cf4011415983720b22066c19d198102260f081c9003a02240d281a303fe07cc10086a90d4a04ac34287830cfe3b6c51d8240811307842d881c90072015c00e808902b20f7406681f900ae056c1158225045f1cf4204422b80ae00e4035415b9bda055c12680f682b302240f081c90072015c02f80b907de23e4742806a811307842d881c900ae10e400e805f0112024c40b815b025608ac11786a10d521a143c181fb02b215f40b4879d01f60b5c14881a110121f6c17187f28343068417382e50fa906863e982e90fe1056e02f801d039202240f0843902b605a40e381a1049704045d241c78f060f041b1415b902e37b40e386a50d0a1e0c74280f702b5071e6f681fb02b2055c2be836501ee1e741b0827f066902262d8805703c200e405c8089019b08bc035408991f207842d8808900ae1de4668873d044902260e387830b9e172c044815701ee03342b141c782b2056c0e382419d0a03da0e4c4390aad06860e487f50ffa0dcc3fb411982322e92080cbab08362e6a078c03f01923424693401d8bd20072063ca630d221a8200ec1e1018e03c402b819d05aa007401f805f017204dc08080eb0481040600e805f018e015c078819d05aa02e41008331081204042328611092d040606380570342102400e805f01e2067416a80b904020f7409b81e1007e04042be868f0c49068602f80c700ae03c40ce82d5017204dc0f0803f00d503c6063805703c2007401f81a101d603c4120cd2500d5068618581e1018e0684049805f065e09cc742803f0482083c16b824a865f00740d0820103fe078401f80c7012604dc02b805f0a020cbc13782d70812173c2be8e85099e12440e9432f8342078401f80c7063304dc149430b86de06860f0803f018e015c00e81a101921b6c684874906160684064843918a20d940ae430b803a06840f0803f018e0324684805700be02e46518cd4818f017c063819d198202da063c1e100be007419780c706320c4c0758d3d06160dec0d0422b845616c21bdc1e10a0202dc28e84090456355424888910b610c2e0ae822b1d99031e0f0805f087200fc185813906fe0dec63b80c710510dee00e837b06150dfe195820f023a09021bdc05f016e07fc100805d0a3a1a9c2e4871486df07cc00e436d85ae173a197c01d03e60c2a12dc5c110a60db442c41d38d5219fc34840c798ee2c6c0e9401d83c2140400e8319018e096c06586170d16173c1dd870514c5096e0f0801d04b6015c063819d198200fc02f8d25017204dc03542919726250c5b786d51359096e063819d1982017c05b40c7803a078401f831308720a44063825b026e36da113c77110462eaa0b9c1731749031e1898d3d063200fc1138e8502663a1c063811703ad096e02f80b903c2007421c829106260cbc01080c7066a3554742854704b50cbe0f0801d062610e41f4429180be00740f08313016e04ee0f083e9018e0cd46aa85470b990476199813b052100760f0803f00be00740ce811d065e04dc40f802100ae0f242048de515d90cbe194832f05222c6c16a80b6823b00740ce8329065e0cc40f0805f023a015c16a80b8833b0f2c1e385ce823b00fc14882410042067200ec439023a078401f8139103e03fc00e8021018e09040e9824d02ca182c204424d87da324c09dcc330499047621c81e1007e04ec18580571d0a) (ReplayFast.packedGroup 6 0x319412a41bd850a1c545208c0f0a8207040de88ad0cae330a124c8a9088e009c39c84e5086e092202cc24d167a2d2c00d805912b6006c4628447004e1ce412dc4e510f1095e27288d284ab111c61d80270d721ce4231873303c212e2126c6e1167909261aa88d28487119476b41038afa3a5c081423f830a08fa120c49b065a0c7211ac409193a15f412a824108ca08d46eb424184ea181a097c185025d08fe6f08c66847313d43398c60846b183c29741ff893a05ec273812e82570e840954059816e149463e81ff00b23342119c4530e561cb42698cfb11fd08be01d83ff19d63272116c9c303ae2fea115c0570af6102a112c06d132a272c1128d2e84530a84495410f821e0c84035422588a6346a107c29b0542247a104c2a104ca1bb2103c6131bad080600d8ea9177907fe29e8893080d07d617586f3024901662928c7d08ca125c1968331037a0b6402c41e184d6097416282a10cfa140c2c08537024a1d9c3b686b90d960e120edc5e30536144423041d9858a04920ebc2a10bb2162416284570cfa09ac62185190f02227470185bf049214e402583b70d5507566f98aec83a71b2c06741d180620a847368dca839304dc4d441c795f6258c3b18b7a836f115c6ae418d814225da0c4c9e10efa2a4a0b6c41b16c505ae01a8305018211ec0714163853a058a0b2c01d16a1058e4838ae082af00bc38041538ee6329a09dc293082504e600d8b1e825310ec4fd411d80e62ab208bc3490a99044e0b18c288213191c55840fb8bea1e1207bc4450ac103be2ec864481db111c161401180de0042075c33f02510366255877a80ab01540a940d1867603b2067c06f0e5d022e08b81da80bb017404540cd81ee03bc24240cb81ee207a045c95d11e205b4480401d803a192202ece1313fd016e5b989390b722dda00ec1e1003a016c2f3853d0792246428f8d190a021a5434986970b8e074c14082450922022a02dc01d0a7a2464341801d0bce078428f8dc70a7a246455783c9088235fc280867f016e14f402e805b081e15f4112857f0c8218fc19a84910c2d007e482816b11e9007621e81e1003a007c192405f80ae11dc61b806a803f0784293801f003a169c2d5805f0196156c16e868304ae03343218119110612dc09c40cd80be007c0f0801d0b4e16ac2ad832907c204641a981388197017c2d585a703c2149c06586431909032e0f0801d003e017c2ad85ab0882149c21c82b30a020cac1948e07061a0f841d183a901961d240c68ea481970ea41d18483142a067c26e846b1591017e00e80cb00be0f9c27b405f83c2149c02f801f0c86169c0658883007216ac34f80cf0cfe083c6ef833509223b5a02fc05f0197078400f80390b56169c2938439003a032c32180cd09ee1a843c880cf0cfe1a142418021041e377c6a18334819b078429380cb0c8616ac2d386a8819716ac0f0801d05660c341d48c5903c2169c00f827f0b560cac196803900ae0724035405f87c2007200fc44100be02f400e855b003d017e0f0801d064a007c22080d9003a16ac06583e505f217b40f082b3019a017c1198419075203440cf40cb83c217b415980eb0b9e082411980ca81d70f8c15982cf04020ea4270830d1d8103660f0801d003e036417c85ed0566140407585b11c9619d43338d3d03a903ae0f0801d003e036407583df05ee02d475e8a4081d7078406c82f90bda033402f8235045213e4089810909b503662f682b30a0203642d88e4b0cea199c30b848f0f3a136c1818c7a81b317b415985010a4e16ac06c8abb1c5a0d7c54a40d997620f8c06c83e30d1e1a241b48617074a123c0f984da81b3137426c85cb03e61cf4202870f0751017e2f681e105f21bfc066401f803a19c42f481e1003a0acc2d8801f061a08b411c805f072e220c69e8023019e095c32a8c890669017e0f0801d056616c400f8239045a0c3402f80cf8cfe1a146ef8d3d0046033c23486d880bf1c14350401f8882007c05e801d07ce00740f082b3075206241d1873b04021a9200fc1e1003a0acc2d8801f0882017c13c80d905f21bfc27c8d3d01a2033c089819f1bbe0bd41d383a90ca60bca06cc1e100be09e400e82b30b6208a411a80cb01b2173a065c3e307460f1432980ca81b30b3c7608d3d02121022065c3e30b39017e0f0801d05660efc220805f07ca033202fc1e105660f8c54683a3031208041b486530d49007e21c81e1003a0acc18a805f003e17b42d385a91aae1e941998269041e0cd41a7834b19a63a941d1401f803a032c0ca81e1062a0acc280801f0cea199c2d58d571b2a185c2048465189e104200fc441003a032c0ca81e100be0acc2d880bd08ee0784293803f0872110415982f908321bfc6f5801f081203341ef8089066a04440eb884a819b0b4474540cb83c2007418a82b301b20e9c1d483b9019617b42d38d570f4a0ccc1a58d4c8197078400e82b3062a03641d38439007e14042d880cd0a4e095c68480cb1591036600e81e1062a0acc2d580d8819b00740f08315056616c41d48527019a047407d40cd803a0784159831507520e9c1dc803f07be0dd202fc315007e1d5c064818d1952394c1e18d091caa184c0448ce119a2076200ec4410bd2078400e80eb019a017c4418925027103362f480eb03c2007429380cd0276312c10284770d4e1a1461b413b81d6))))) (q (q (q (ReplayFast.packedGroup 6 0x367c15b8018807b111c01e8039010709240688e64807b13d40c58ded0072178c01880770d7e1adc37b86c30116069c0dc803d0105022e0c58d9f0416228c674403d9d0a011c0354021967a2d2c090800f00a221ac01e8021033213d433983e70d4a0ad439d83a480430aec2f1882509ea20fc08d881518de07cc0fb81f90fd21ecc41a8021063606f406b882c804331bc01b8d1f004215f4045883d0796132c423411b803601bc22381b30992292c538870908362a0c6bf8a86807b00f41ae818b1bda248c33983e7047218a4243814702360ad40a84147806e04dc0648d9b1b6e320c267403d831637b42f182bb104a051c40a81fb037207e40fb82bb104a178c41a87e9003600f45728af3083606f402b8b05006e03243a641bd87120e04422882d0cd60c8a01ec8250bc60aec3f4801b0a22210c01e86330a6613ec14586150b0a125c70b840d105a0e045cf4147834e367c27a883f099a15f441e40db9c620f0c71e875681a30a0c14940078bc2001a01ec1470576210a007c051001e2f340078c0d001e01446dc8121001e274c0688b4b007a13940078281017635fc5608c1b04b21ffa068c03d001e2c9404f8b4b007a003c02880d10502015c01c84e50836305c141806b026e081410184831872216c42f82e9103503460078b4b007a01445b380bb1afe25d460d85dd04e502ee20d8c16807b2fe4007c00f004b0144595400f967a2d2c090800f004a02ec328899f0bc6006c5508b351bb235fc3988b590d8613f2012c00f167a009404f80d0801f2cf45f28b3d1696178c24e84e5004a003c1f88051013e095401e8d7f09ee1e842528b50807b015c2f184e5007a0fc422380db09ee1e8410c824b056220fc2cb859910c2218c29684fb1d3612a206dc5e3053e33cc3a3400f967a06f400780d1883a234a007c1bd02422cf45a580250bc6006c04f800f15ea266454c8dd90e621b0c20d84fd160a35fc585400f80c6178c223829b0a22106c14880d11afe096c6d8875f0e661cc44ed8ac718d21bac38f86c30e5623740d88dcd0b4a35a448d800f085616342c5861d05821d5426a83d90a4236f2068c511006a0a6c00d85e3156a26f42748dd911ba06c46e687330e621cdc007842b18d21bac38f872b0dd2087c11087550b4a35a413080d101b607ba148c5e3158a275c2748dd903623734230873108561e2461141bd837a2f9459e41bd967a2d2c0908051052209540de8d7f0bc612742238ddb0e661cc463486c30566356c1328ac2856726440088ad8837b13942f181471ada06f2148c09f004906f627b8860804b01445a58291167a009415982c9088e006c5dd88bb09ca06f2012cb3d052201445a582b3004a0b2600d8950804b178c22382a100362eec272849d1bb637c46ee87630e7208fc3998a9f142e2ba40128b990d7204dc18a8ecf00f205c453642b3967a2d2c1488249088e00c400d82170e71074e0e98780852324b41598291167a2d2c22382a1083600c457087390d7e1adc27286f70ed61b0c09082c9139a075c60742c99afe2d52159c05112520a4459e8b4b00a20acc59682a100da178c22384e5093a376c6f88ddd0ec61ce43998a9713e2002435c84a51c0201e45778ae302e20c3c52242b3965a0a842f1844709ca376c6f88ddd0e661ae403c8171056602e44fe82c386ee294a159c09315390a46435805112522d2c59e8051178e111c2728739004e2292147c5e50126277a097ce3308da0a0c292801b17d62584272849d1b52288409b8c9f0ef2005c18a8295025e2eb2140c01b17cd09e6353864f0796082a139c44709ca1d8c56b405180a22d3a137c057081215f40e4893316ae3774504426989ca3032003c29f000d09964ce84fd16a1096e2f184e509d22a645638c6d131d095600d8b328007000c00482188467006c10bc4e517c1014621d805082070e241c187fa80a324b40818b3d0bc62d2c22382a1003601441198a9f09d237c43b1843715e9016669786bf0dde1d8415085e304ca078c285800705de16941a0856e80a32cf40818059169608cc05c8a9f0bc6376439986b90b3e0a8436f844709d21ce40028217005a37c400d803b00a210dc50f8a730a1e2e82119c10301722cf45a58cd10916160c38a8537054201b42f1844709ca12746f88ddb0e721ccc39a873100121ae46d286f70e5608cc700858d09a230c40e083b7057a130c33d410396962cf408180588493006c4ad4103925a178c223801b0206095412482578ec62b3a12ac4370492006c59a824d8542111c6d887330d7201e439c802d049a04dc00d8e0102e229543ab8b1e849b006c4ff42498036096a081c5e3088e024c08182490ec608d46bf824d086e26640f08b0a849b111c39c80090bc61d8c036849d094a2b6211ac057007608d2081c249086e111c6d887330e7200b415086b900f2057c39886c30002024c02b803b140204dc1518ce70206267c3ac8a5a82070a842238db10e661ae403c815f1c0205c4528831502061022124c4e50b05016602c80bc837b009c39c40ed8a6e03b202ccb3d169601640de892c838333447518a40837b09240de8437054201b400d85e3088e095c3b18db10e72225444c8009093a129444f828518ca21d415e863c837b092421b8447004e1ce427284e318761afc37b87610542006c2f18be11602098c17582bd037a) (ReplayFast.packedGroup 6 0xf9c1408137032a082c0e281bf123a015c01b81431819049e09384f307ce04dc0ca820b027207140df891d00ae00dc0a184f3026e082c0e281bf123a255420d897a8273006c7028950824f049c27983e7026e065410581c5037e247402b80370272050e49182390e4201aa09cc4f3026e082c0e281bf123a0aca093c01b0126049c62389b4824f0a8409b84f3032a0f9c10581a70036112c6cc876b17c2090433986a50cf214647588bbe81ff00840268b3d024e12ac09b84f3032a0f9c10581c501fe0a02093c4ab004204dc279804d032a0f9c10581c5167a049c07f8248824f12ac010813709e601340ca83e70416071409380ff80ae03fc35384d70811049e1508b3d026e0084279804d032a0f9c10581a70036361c049810194e205c40a58005001a26ec2258d32809b2cf40108101086e361c09b8093003601340938bad17d62a2c4be89d9054605bc14e826104ba255c6124127809a2cf400d8021020210dc09b80930bc6049c4a588e912ba0a7c64e82a304c214dc12e897f058a07d2093c04d004204040938437026e0a8c12e8093139a09ac1308c0e824f040459e801b10f2013659e8101004201345d6843709e6361c09b828100ae3274151840904a2124c1308c931bca0a2c3ba82870c1a050a026cb3d020200840938949053e1974124809311ce09840268976824f2cf40108101026e039409c82a304ba024c4d8826b04c22eba072c5e30cba38040c28c950d7e1af421587610e8612fc0728ea0820300842798137167a077414881a1129200dc06a84c5175a0a842f1801b00c6049c08082ba83430a4459e8021056225d400d8be705822f3409b803701a20a746c38ae10d6e1b0c14d85e50eea0a3c6108a91195a065c0b781a703f22b9c0d082bd12350a6e14e829a85830a7400d8be7057613cc09b80d5098a077403181270bba179415fcc9d183614f460b42b38ca22f1a158c021167a178c14f8291053713cc09b80d5098a077403182b7024d075e0eb8bec824f20fc09387b282032e7c0688100852312ac2214279803626245368a75148e076c53b415b881237cc0ad41438d4a1aa46178705028503fe01b8137041606fc48e870501fe18a4240427795fa05c452442738a76150464988bd0cc509962798e2d03760454263426189e6096c23b847d186d096e6bf868300ae13cc151840908ee18942498c92845708ac62642598d6e1b0c35f876b0dee075c5ef424b812606d65d28185054206d403c4241806e1262111c2a11c7e2f5453c89c302de088a0e8c5e10a120742111c7190431088616285d9053a1b143648c690dee22b41c482ec836b06d45a341fb93ce28ac50d89871452127c1f981d283c706d403c41b9916e1bd20dac6b70d861afc3b086f513921e045ee4021813e00820c4c01b17c1036e06d8b8a8043003c21c892d0126003c21e8020830f28d44ea871d150d045e22589dc80432c545a58b3d001e007408b818700422f3c2ee81b4804300dc09b844700362f1c5dc8bcf09ca03442ee8020830f00740c48187036b111c50c865f178d061e00e8186831317742f28bd2830f26dc5e38bcb179e0b142f281e3119e0b0c5754117967a003c00e8187031204dc01b801b022e03445994117826e00dc018801b0442177408b81fb139a2f845808e2504ba0a4a08bc137006e33fc76781b9036a0a2c14981171b6d088609b8037003627545f48c0f16120a4c69782770d6e3b4c5438cff1d9e06e40da838a830f2cf4007801d030e06260c485dd1692111c2728ddd1401062651a8223181d061e0c3803104821e440c4841b04410906018816d0bba19440fdc44709ca1d8c23a4187826e00dc67f81871d9e1c140fc81fb04f108862ee8449044e01d472686b709ca1b0c5448d2d13ad06260188a3d00ea1adc0c4841b184d062620d8188843f272c53e8c011da6301210cc47900f106f61eb8b6a832705ec27484471be239346b785990005003e0078b1482a3006c49c414789ca111c6ee8a1080ab065409b85d1019209040aa8d9b00aa336c3ad82be82372e2c6bf8b8e82072aac4578123142103b600d8b7481b7105c5ba40d78ad62b82045c65d1add020e29b871480d31bdc3b586c303ad00960c980da801f003c0124051854235ea01ec0391d0a017a010c7631599007e6e086b710c9003e5a78b3d001e2f9200ccd5b13a9003e5a58121167a178c007801b1abe376439886c308362d345998d7f04c9003e41d8b3d169604840078051003e00640108121007a239c491846d07e20a8420d803107fa140c4e885b7050635fc2c080ed13a900f6491846d11ce0a841fe8511132d006600f8b3d02420064010c41d10ed006600f8b3d0242003c010812111ce13d401c85e30542106c018807700361afc3b089bb136227446bf80d113aa04dc0fe831f0032080c456861b02062022010c8e7104a106c018807700361afc3b089bb132e27446ad8d7f13a9007e4358021167a003c028801f124608e431489230036106c5998057007a3154204403d807204dc0688b4c803f008459e8b4b007a01a404180390bc6092473280d103fa07dc48289490366007c3e74083807204dc041406980360a8420d803100ee1adc034808b1afe07845a8408b950637045d5406994e237045cf403d80422cf45a5800f0ea600f400cc137031613d418f81f700d2)) (q (ReplayFast.packedGroup 6 0x3bc02c85d501ba17e45988acd11562cba06ec1dd0042192400c809f01de01643028bcd10fe037202cc01d1afe2f345668b2f1a5e016435f40ef96520066049801901af027c4964019804203f42fc80fd01ae2cf40188649006e027c01085d503860ad403b80ef0032264456c806915ad03be27a819912460f9c3398ed7193a119441983a90aee14ec31b8ac90d45035e59e8649006e027c01085d5003a35fc06b841b1609035e01881c300ee1afc3b084f508362d844d08d6d1cd2035c215818b032e07cc656876481bb027c11f88ef00ee1afc3b58c9d0a6e012e0ec8bce803300c403b86bf0ec213d4025801913a5012e01880770d761b3c35b86dd0d861afc37b876100c61e2c08a8595058a389444e8c43175a058c701825d04be003402583d1037a0c9c07786af060a05fc09680dc822b00c425581dd18362ebc2888e6901ae162c2c6815f0316065c543818701de05ac3a884ec82030a841fe40ff841e06844b54037813e024c01b40118896376c24e80110e6100de01b8b2a81c32fac6e580c18d6e1b0c35f876b0dee075c5f54037969224b401080fd0bf203f459e803107e200dc0608d7f13a62754150807708921afc35b87390ec2119a060c15b006f03f459e8031006e0774060821500720a0c3248d7f01a2047c0fe81f70406120c070836b01de0604676847110721f2c40287d7067218841838717073903be51980cb1469038608089eb175a30e414e82b70fc9032e150806900ed030659e844b01fa153c01085d5006e03046bf80cb07ce03846ee8ced1b2e138c2728503090603bc76b8c9d091e124c2bb85410a7619b435186810d0e185c19a83110c7103be60a8069182503866bf89f71466165451a40cb80620a5c57086b70d761b0c36780e1030211c408082bf160e032c5d640e1820228ca060c5d50062006c031888715c21e2c35f86b70d761af427184e50ec21bdc3b586dd0d9e1d0c2f78115030211c410080e101de030413c80ff1a9238b2060c471030200c406040e188e2060400d888715c21aec36786b70d8600c40708af901962fc2077c0ef1759045600d89f31446165451040fd8b1e2cf2065c305122102ee08a89bc806f2cf40108037049208fc59e8e65006f2cf405d8021019617e409b8791003a00dc0b640cb8176065409b8037167a008409d860501fa0c5414184810a46032a07ec021026e03f40de8ead193903f600d828101fa2bca09dc021167a17bc2c740fd910e03f208ac01b17da01ac57a40bb804202ec2fc892d0042175459e80bb003a386409b803702da0ddc368841b022a04ec113825d1bdd05b60b6841b0da201ac58240bb967a008400d80bb03b608fc5f041db817600840ed823f837a08e62bc8c9c83eb35bc4b841db967a006c01085d5173e0a0400d81e1049203860c2865d1c02076c07041e199622eb4150894681772cf4328822b00422cf42ea81f5017639940c28c9508560782115c75304e224ca0fac41b1755078632e81e1097e1d143608e011cc9078673281db87f6333a0dec037063101a635f80690d6d06ee35b86c30d7e1dac37b822d17f10686107829915fd066e24e8451009e0a840c2823f00f2086435f86b7099a1d8439284030aa23a820b7c4711401056e0268b3c80eb14ac697807515fa06044fa41439a5e09da09cc03b0455016637b86ad193a14dc02c411b862a032a07ecae10d76122435f86ef006e35a423680fc8043027c010404d803626ea010c04d087219240268b3d0042015c2798c9d0812124c24782730b1e2caa08ac16d179d01ae16285dd1a5e312435b825d0d8601ac0238c42809b2c5459e8021023601344ba828100ae10242498c9d012609846f281891be6268c3ba803b1836305c4558b0700463a1408a8ce8809b2cf408d804d004204e412487950126239c1308de500ae10242498c9d0a6e00ec4bb818903b21d9c0ad8c6904ca1bd44a4413980422cf4026811b1ac6095464e8537028605bc09c8050831315041458c37054505be1308a0b0cfa09ac0f08565086e28da0a1cc9d0a6e28046cb81398d7e1dac13080e383b22d42060c49f0182342c67284bf01be038c1be833b0e1a1b5c09640ef8542006c5d180ef1159046e59e80210522046c5e6828109e6015c606841b1bca305c76b840b0926123c09c411b80422cf408d895301263794473824900ae106c4b98ed71afe102c24989770a820a2c0ed8c3712420a4a08dcb3d00420a445958093023609546f28057083613cc204840b0926123c5a681398a8214ec6498cc3024f20dc6fd411b8ca206246bf89cd03c2303a080c2a10bc60fc457086bf0d6e1af435c87610e861ccc0cd8a35175e0604238853e81ff06ec263404d809a03fc21b8b87167a008407f804d020204dc27983e7032a082c0e281bf024e03b2080c04d171a01340108b3d01fe361c4138137127a006c5b2865d161e01e435f87610b422dd412d8b8e81ff01345c6804d167a24f40de8b6b026e00dc20d8b8b023603442ca8ade809b2cf4010804d01fe040400d813709e606541f3820b038a06fc21b81271669040609b84f3032a0f9c10581c5037e04040938280820304dc279819507ce082c0e281bf034e361c0498101024f015c151891d0812135c31241018036256c00d82a1020100160b8814b000a1ca207fcb3d009a008407f812709e6) (q (ReplayFast.packedGroup 6 0x7c008852500020a0c01e8b3d0bde006c02a8a1f005a038202acb3d0036001400f8b37167a004400c8005003e10e404f805d025d00f60ca80588023001400f809f00aa00440a880110032001421c809f00aa007c04480210126175400d805e802300640028439003e027c01085d50076024c044871300aa03b400d8011026e00f41198be2802301ac00880ba80d7006c06087631325004600d828100222fbc0358af68023006c10b8011038d0156002801f011200640498439013e015449d896b12b2259c4b488e512da0fcc24e81d280ab006400284390112024c00f806d00aa2dcc5c18add16fe2e145c08589005e0a9c2268db480ab006400284390112007c0458055138601d435b856d0d6e1b0c35f876b0dee08b4603408b97ba2bc44dc82591a5d015600c800508720004044801f07e601544e389c9138a12741124055813e03fc02a808b0d6e050c03c408b8d861e0410f40898276001202fc95f12ba238c4b0801112c5001600280d680b7006c02d4005804200143028439003100f600d80890ec62bd2002cb3d0042006400085d5000a10dc02f808b00ae102401e857d03922e1c0a38b888117006421b835b00bf2cf4002801d00420064000809f0baa192402b8409007a15f40e4805f0116304c223826904dd022e5a48b4b0542111c2728ddb1bba1ccc35c8d0113c5017e02b84090afa072401d812d01150176119824c800b00640008021003a10dc02f800501b62cf2002c093167a006c00e8887000200841f3809f0baa034426284f31c7e1a0c5f0800500ba01e435b86dd143a29c438c8d0a800b006c44380d5026e065410581a7000a34bc35b86dd056a29540b8814b029a1e8c3f787e70fc6031432680ea800b006c4c98a4708960012068c0f7169608cc00d82568113006c3b18ddd13e5017e64e85430b86015c20483e7007608d4279848f09ba19b423e80890eba0d4402f408b82aa017a000c09301a2007c0ad8000803f006421c8d7f0229000600c8021022e008400c80d1013e00045b285d5003a32742e180f5011604a401e80ef003e24f2077c057081215f423b812d054604f40fe8c52811732742e18477013e015c5b285d51c6e03bc08d801f127e25144a088270115007e5b280fd13562e54532801f172103f6138882700f21ae43998ddb163103d600e8019013e00045b2803b004217545bf8b8312761974587818501ea283c016847f19221afc35e842b0ec21d0c2d28e83097d03d60008b650032034404f893b003a2e0c4d38021193a170c23b80571c6e298400f8b81023603ba068c00101da2df4000c019000204ac000815b01ea034400c809f0042175400e8c9d0b8604d44d88129007a03f44734135826a046c07789b0826b027c4d8850701fb03f44e640f58032000407a812b8872045600c803b0042181411c82a3026a32742b8818907fe3b5c6f2861281eb034400c80010042175400e8c9d0b861714590809f022a04a4115803d056e04ac4ba896f0cba03d4096816903e904b613f8057081215f423b803b02b230b41ff82430a62125c1988eda81eb015c204803b0546017c102820303fa07dc3098275079a03d430786768257112c01d812b182627ac134862e825703945a44129993a015c20484771afe027c01d8235057613cc71f849309ba068c6f28c9300be0e2c09c837106ce1d7208ac09f00ae11dc6bf8e3701de046c49680fd022a2d5a08dc057026e327c5738ca0822b2d4c00f8a5a81df015c09b8c9f027211dc6bf8e37193a027c11a82bb1a560a3427984dd0eba0d140f9836706e103460ad80d081cb061414e80790d7e1af43b087430229034600c8439174a0064000809f00ae10041fc802100c60344302854f02520a5c15d8239054606f46fc820303fa04b43ef87d102561f8c1c1833908461fb439386990cee1dfc3f586190c7503465d28019013e00842ea80e517f203444b2403d80ae10242498de50079034614f812d01a103960008b4500ae006404f84771afe38dc0b98021174a1754495829f01a300ec03c86bf0d7a1d843a18115167d000600c84370032034407780010235030611989ce800310dc21c809f003607841408b9f0036256c00d80e501c22fb4060800100f2088462140ef803203bc0b184371389058e04f8019087203bc4e480d1049623920adc437003103be06880190872027c21b80ef17ba2f5c0da895881df006421b809f01a210e45d280ef12da259c0dc896a81df2e94077815b17fe301c0c281e282b703bc5d281b518021e04034822100f1046e08d809f0872239c00d89c101ca26f2068c0d1027717bc010411b803626ba068c0190042034408bc4390c09034608b80d1023504b604f81828237146c08bc01d0032045c21b801b163e006c5f3801b01ca2cd208bc019086e2cfc5d280210baa045c5fb89c317aa088c0cd8bf4822f00745fc4115830a3a84741853e80a301a402840fd81ca380435c87331bb62d7205dc01b0175006658a80191655034604f82488033024c00c4037888e045a00cc11505b62cf400c8039006e027c01080fd050609540688b1d037a08140fe8203193a15dc2b88c37023619cc49186a31dae1a1c309411b863e23ac11e4115967a006c3b740ef853a245206ec2291689016609b811a8033006402c809f125101660498019133600640ee80210c92) (ReplayFast.packedGroup 6 0x17e007801f004601d475a8e090106175435e86e709d605ec64e8c3f00ae102424784930b220a2464f811f03e20f3c02f891d018a03a411740c58b0e140c28a85a30d1a195c350405f803e015c1448c9f0812124c21d805e816f007c2ef85d50b22306464e8c3f00ae1b6c20484930512327c02fc05f0281020e70486b90e6613ac22d8425084e033a03ac43b004625da02fc289193a14ec2a080570812123c249832905be190411b8587057214543368681071d008e02f8023001e020c58b8075052a0a9c02a8ad280eb020c007802300be2c5c21d80751ba21ccc35c8d9300f22b4c127807180aa0aac590405f804610ec497402380e2008c02f843b001e164403b829500aa12ca03bc06d00ea374439987310d7231a403c80770b4212bc44540758bae112406040718bae008c02f8449003e015c64e800f02f613ac77385d31be200240178295093e0154035cc3f14861b6c4f7402380be10ec007859100d60a5402a848d001e017c03582950046015600f80570812124c64e843b0076116413d8d3f00aa13ec2928df30a9208ec19580e70281015602b8409091e00ec6eb8211047a03e42984023889216242eb801f193a14dc21d80b71ba21cd43b585bd0b7e0ed40118dd10e661d0406c88fb00e2164c02a4023803e327461f806b052a14dc2c485d7089210ec05b8dd10e6a1dac2df82bd0e6631a43a0805f00ae102424784930b2200ec36d802300ea375c2818e3509f60eb464f8acb07623aec3d54075852a164400f846d1b4e043c03a8acb07ca0312035c43b121a11242c485d7003e327429b843b016e374439a876b0b7a1ccc63485a10ebe140c6eb846d0cba195c33c874100be015c2048493007639d40358927187e008c47d86db0f5e043c1f2838f05fa03161d180d3075101ae6eb80570812123c64e843b007609ec066802309fe01ac493405f8876187c007c591003e116404a805f018a003a02fc08300be112406d405f803e025404180dd162e175c2c4801f0e2a14dc04a808d00ae017c6e887350e621dac2df82bd0f763bac0d380e1023a1e1c52740e1921e15d447e40dd8106036e00f8095171d020e04182e108b2035e21d80b8818b007c38a8cd100ae11643028ead0ae2081c64f4083803e023404185e3018a109421384491302307c55482a109d6033a062c01f011a020c06282a1003e020c046845905c203142f1859101ae2d4c55084e90ec6003c56988d50c09035e2f18df11552162455184e500061ce2062c92f0e2a14dc2f18a691b621cd4398876b0e5624d42c485bf018a24c2041cca50105033e00f803b1c1205ec4764083803e10ec64e85370bc6015c04182a1125e243449a8dfd0b121cd43b581d90b7e238415e87bb1dd6069c2ba88fa810710ec2f182e108b2030404180b8818302dc5a480bd9be22a7a05bc7d9125d020e26285e31b621ccc39a86b90e821dac0418d7b00f202dc5508a031092368c6f48a5a816f35ec2f1801f007603946f88d01153631ac4f64083803e10ec64e853700ae24bc48689350b121d7c2df8503057a375c775846d1cea23ea00fc8a908422d3400f892d0876030200fc07304aa2f9400f82e108b202dc04180d701820a140678be5003e30ec35c87330bc630546ed8437181d020e06b87150a6e033c5f2801f18761ae439986bf0ed61d842f1859105c211642248589010622b43ff85bd057a195c27186791482003c05e81f90929035e14280cf17ca007c170845911960af45a88083810630ea068c5d31691033e5a784390181031615e81c081832f9459540bb8246280205ace7b03d9027e22c81648133112c3bb407589d601d200fc01f1655024e30084ef07b6198a041c6bf0ed6020c092401f803e160a047ccdf0b01022e677831680bf13ac555401f803e2c52020c6c30081007e00f88a8807b2c9c01e40418362010401e400980da175c22484a500123932020c5bb1235007e595805f003e023c595805f08b2007c04c889700822a7a00fc43b003d01d66e88cc702f9007e03a8897003e24b203ac459016a01d44184089940e010c52f4075912e095449684ab00d626745688049004e175c2c483e308920a9c184878b192e1b0427184e5096a12c425686571a66033c0d38b4b0c021aa43cd879f0c7e31c423284da80bf017c5a8406b8a2e149413e8e33055622fc3c980170a62102431b8ccc80bf006c2108b330f1e2d3202ec45900b700745a740598086113a02ac589093e11246e884a50e661cc41fb83f50e82053c25e83590cb61964304403d893a24da010c5890bae325200fc0270bae220459040118bde003a002c019086e00060008005003e027c124851b000300440008b1280230004002801f01d90006002801f04aa0004002801f17a900060088093000a007c00c84390002027c01080550506149401e8b3f01ba17bc13281fb037633d202ac019000a10e403680110126000404f802101fe016402a805900ea1adc361878101122d1a02cc0110002065409b8019000a00ec1f384f3041606fc0e2828b1b6e33a46cd4055939227144c385ef04ca33d44e5898b0c5a1ada008c005003e027c59e8249167a0004008800505060064292803d1c6611b400f809f00b6008400c80050126007c59e80f7000200441418525007a175400d8055018226f46ee898480ab008400280190872)))) (q (q (ReplayFast.packedGroup 6 0x3e0008b3c801700045f9400980022df2002c001156d000e4b2800188b2000c00e8b510082011c018800b089200042ee85d300250006000801f012a2c52000c99d00061104005800103ba3542000c00b03ba007c000803900fe1164001801d04f60284156800f00aa19bc28f8aaf0e1617ec00b81050b0e34fc320869b0d3a0d0c157830119022c8400482531a2a087470a8e5701e5000601d80010bba2c54000804707e2001400580130b6a2d2a009c03d1691001600085d50016176c01e800f008e007c001844b169a0a2400d8b331692015c6d08ed708161adc249848f0a76150436186dd07b600843bb868714b2031c0e6863f0ae61374047869b0045000601d80350016112c01e8041000200c42e9800500262e1a002c0410896002c00080310ba600f45804001808200f401a800b08960004002802f0026174c5b6404180061104496401382ae34bc14c86bf0d6e1bdc36180128077027c0014035808e002c225803d007600d4068800e8077002c01e803b0896011c01885d3160100f621e8002807728e400f4021803e0a2402b80031dae102c249848f0a760f6c19a86410b0e144c063400b80162a7a001c003169d00660d889088007011c00f84590dfa000c4ce4013858a22740f482ec8007000c03f8073003e1164010803d04aa000c02380550032203c00f8d7f00ae2a7c039807f08b234fc099803108962d442eb85d31692004c5a5884d031e2962009c01f00ae3b5c205848f0a8214ec00940198006095401e804700aa007c75c8d7f00ae01cc03f8459101e34fc13d8ed7081604440a0832900760d1c1a98b2100320aa40bc8503039e2d4201ec01f04aa000c023858f1afe2b442ca8b5080270f6c30084ef024e024a002c00115d5000e0078459007a01540018121003e0014009805904aa015c6bf840b0a6e26742f1844b1bfa1cd43b580e28027003c58a4005801e004a001c01f00a6000c22c801f000a013402e805f0082015c6bf840b0a6e012c0008cf9003d012e000844b1b621cd43b5804a80bf1164010801e80bb116400f8005009a000400d8b6900ae35fc2058b710a6e374439a876b10d1016601e8b4880271164009801e8007023400140558b1e011a029c001178d01360008ab2808f0004595403d887e00f2020c01b00022ee201ec00f00162f04001403b84f602541ef8e4b0ae20b7c745401984620bf411e400b803e000422c80ab003100261988e208007254c000c00308b2016c00040038012007c0018459000a160c01d800b153d00ee0018b148013007c5ed8008806f00140f34021800a02e2009c005153d002600f84590006001406b4003800201740018021003e025400080091afe2682004c01f012a0134001c01f04aa015c0008409001209ec1518111091602ac6bf8013055600dc010800f00762a940bd84eb000625e40448a5f16b60354247814101160c341a686650aa90026010801f000200246bf8b4c801300dc0048a9f001e1164000801d00362cec70480830d6e05ec35e8743007a112c36186dd0eee17546b084ab0042004c00f8b3914aa2cdc1f280410a06011c32b85a2808f0004341801f00760a2422c8119199615cc68680fb05963b046db821302150106144803b0b0e16043208c3f1976014c76040378042007c00082551afe0cda010c01f012a267400f80ab153e003c01080130b06112c2ef86271dce28040218a5880430084225801f0156177c00780bd0042112c00f84590002007412a8057193a02ac2ef800f00ea0a9c3138ee700d5008600f8437001e02ac2ef802080470d8432a4021889601cc569802f054e03043c540138b06007c00780ab1642007c37d8a9e8007112c00f849f02ce004c0d486e30005003e00f80a11259000621b80008017178c1508082801302ac00f400180020952001c1ef008e345a000c0010006225a000c01f08b202ac0004003801e116406b800316b2000c00f80a10046003c02b8459001234fc08f80550a0624bc55085d70b122d4c2748dd91b9a1ccc0f586b9133e31fc0898a030086296a004c0090006008c02f801f00ae0a2464f80550a060b3456940098006337400f4003801e008c0018aa90016007c00488d516be00dc5b1400b80122aa40058021054e2c3458280378bbe064a010c17b1c12020c35b86bd0bbe1d0c613803d13c1002e00f80570512327c08f84eb02f63ad470486bd0dce07bc5af81b1134900260c6801e8007003c0118037001601040048099001200842eb85891ba2377439986b915362a8c4f6800300b1002601085d702f6064c2758ee700122ea424f8a5d00862812020c01f0046003c050890d14d2374402087308017007c0508023001601c42c884b300ed01c62eb819301060a9c56a400b8046003c038800b00bd02662728aa280eb0284246400b8bae007c02b82890142327c48b8a6911be242c02a849d1bb6140c398875f0d86002c14a82a51d86253a038c00f004600dc2eb8dfd0e62007c050804192620104470405f803e015c01d8c9d03aa102202ac0571191008e0118c0f00be10ec00784590172008c561800f00aa0a5403a80230556042403c86bd0e86007c04185df00e21bec5db407189d6003c719846d02fa01c202fc43b001e116405c8023158601d40118eb50876003c70486b70d861b7404185df016e017c549809913c1) (ReplayFast.packedGroup 6 0x4c0988155082a03c4599401b962a001e0038b4a802b2d241c68a58800f001c00080391692009c024845710062a7a000cb4b0072005401380490d62000200ac015034e06cc0d8801b00a638c436980348037002c01d8bb31421005600a80178016280200ac03902a60054590801b087a115c62e815f00fe105400e801717ce226c0c7401d8b6600f436286b902a60a9c54f8ad100fe009400e401585520006218843d0001002e01188a90016007c0048b2a8017012c011800b00e601fc059800f0042011c091801f01aa008c005813f0c0610c42418015084a115c5e78c1b181e11c467687c30b3600ba00ac00f00b6180c028804f01aa007c2188483008e048c024802d0d761ad403386cf0d6e1b0c011800b027e05d40398c5f17b20af400a805d164206943d187a705520bfa02ec0470246012401686bb0d6a019c12e86b70d862f6415e800f0c0601cc005817501aa008c09f86cf0862007c241804f18be3adc00ac1e9034e0974091804901aa01bc17d81df0f2e1ee40cf81a507320e7c745815d0f7e02fc25880151601013e00784310042011c0918049005a1aec35a806704ba1af43a186e70d6e1b0c00f80d50046002c09f817500e61ea43e3805d03e206946e98bd9079e0cf415e830107320e6c1cf87b70f6a013c3e4405d884a115c5e784310976303a02dcc7f008d014622e800e809f05241d5404d885e2caa025c433001d008e007802316a2003c219800f015e2c540288b4e808f002c54f400d8b120aa4620400b801e02c4006800b009200b4020c0390d622c52006c4311692002c6cb86b70d8602c4219842f171a00346e1403d98be1c6c22b8c14807300845a8402f83022532005c00b1151008e217800c8043003400fc42f001d00660588a9e801b2cac002c00500b610cc00640179582304c4268a84801b2d3c002c07f000a003c0068061015a005a006c005001e11dc03f801905c200342f9868300d60db2006c00d006200646e586b7001e001454f8b4b086236445a4401980322c5400780af002d00660068073000a01fc3c78070801b001403f800d001e029c056886d083e01844b9400d801e10d40064017801222a2006c00d002e0b8402f400596562ccc00280188037203c58a4005800a002e056800e800f02c40074005800a006c5998a9f1c22007a002c04b169e2a7c599801b001e001c5958431000a00c4005804f164205e401e804c8017013c2288ca9034e3b446994007801e002c00384331581001e005801b001e10c40108bb917ce2f8c0038be08043003c011803108660082011c4331799008602784511826200c606401f9ace1b1435c8b2b003b34dc52c400b953e003c218801b003a0a84005801f03622d2a005c00f17722f8c5f085f30015007e10c8d6702f61b146908bc6803b003c218801b169200745dc8be316ea17dc005401d88a2013c5958b4b0062200a00bc0171629006e5998b2b125a003c0518019882a22a200bc00f015224b2009cda1153d002e136872b0d86004a003c4e70362127400e8da0800b012c5958b4f140200140038009883e2d32002c005000e0124004800b002e00f46cb40178102002a008c4151665002e003800900e6018c005880f10d5002e003800900e6018c6a34009801e005c0078007001210d403b4009800e003c05480630f1e011a002ca0100ae001c004800b000a004467685091821004620f8c1c800b001c0058009000a018c008847119da27a42818eb3160614f44618821048a1a1464c40118012015c604400b8012001400580a712e1002e0038057000a002401c8c0908e2018c2418b8912e22af409f812302ee10a43d38a81032201f402e8ba8801300241d98057169100260028017000e015c002800909be2a7a004c43512dd001601d800900ae001c002880f00160044017400b8766002a004c03b000e002420f801f05c20042004c0050012029400140058042015c003841500360064203800b1082001200dc063083e17f401180750081006654f801b0246006203bc06300bf01fc05940578862003a01cc0a912e1001e45480071401004e22a81b109ce12743158d76800f004c00380ad153d001e0038b33001a004c01c804f18fe00f635b86c300bd00e6027842d1695004e0038648801b01dc007400791522cac5a7800f015a28046bf800d1ada01ec00780af0862020c009878d0542040467686bf08e611bc60587610dee1bbc10481d11c5e001c106858d0d65004e5808ced13ed00364548b2b002602b45a7805700263b5c6bf807b007a02042558083010e124c500878d0d761b3c35b86c3006200e4238818100be01ac0068e851ab2037a043ca9f169601d4500408394222e2c555888502ea1424391408188622d22009c07b007a004c01bc073006d01ee00788a900ef028c49640759b221cfa01ece61001d00be01e841f005d018605885f10a7a018464640719afe02ca00ec6b708aa0074361872b0c56021a035c68f08be11740ce84dc80bf13c43418cbd0102137202ec29f0f61016608381e480ab018c081401d8bd60072029c1a71c621302026c2a900f5012e219801c808f21b44a9841512b500060008bf8808300045fe403d80022f0a01dc001144900d60008a56805f0004601402380022ae2010c0011681007e0008b42803700045eb4017814e24b2009c001114d)) (q (ReplayFast.packedGroup 5 0x13403485ff002e000c005801300b230e405d841502de015c5168c0917c205d40238005181d004e02b802303ba004c0108bc5054200da009c02303ba00643e1801300ae008c6068a2d00720a84080859b02ea0f543d887c50f4e0e7c5d340138056008c6d0817b002a1aec500803d0d6a1b3c06f82e91ad5002e02680690066008c018802507aa28040ee802500261aec36786b502f611c41c8800b17520214581403180ae01340348017004600cc01883d5007100c602b842f174e10540428be10062016c0284069809a2d3420f803280cf17fc27884930cc5018e02b8c0e80c3015c596405f8f7a019440c40058b12001202ec2a104cd016e29d8052808b04340a24041809a003a014c007000600a415080248053010470780038052000a018c063008900062f98000803722a4018800e8003006c0004055816a0002010c02100a90166010888480a71c54000405182c20002027ccd1000101265208000808f0a14000404380423862020c021171900f60108b888077072c000403980422e1a01bccd7024607fc517400580020a8436686bd0dce1afc37b87610d6e0fc40368453187a176400284a30e0e141428680b509420f5435940358f5a1f040f487b88067000404b88a88063025c000402f8542192a00dc4f1003500b600780298002024449640258002003c04e8b148047007454f4021801e0274000401d8002026c007401b8d06231a00cc063027d005e0488000801700cc13181231ad6002a00ac86f1cbd002e014800a800300044ce400585420012006c5ff0c82161a005c12301bd001e21a800e8003003c21a892d001e10cc02b8000800b01e461a88ac8003003c00380b1000e0014000800b002a005c43d88d9115e00346c382a1018601e200bc015000a001c01c80010016009c00b8a33171a361c681881d1509005e01380490081005601c800511a630342a28b86801b00e40028069115d001e00288a916922a7c5a7803908ae362c35b86c317b20b1c0bd8c5d035e06b40d386bb0d6a1afc3888027009210bc00b800b1656003420f8e4919520d5c59080070cba0aa41c9839507a6016438180670de2086c123400d94b206dc54f40078552202c0064005801e02bc0078433000e00541fc800516a100560038b15169e00c40654007809a00da000c8a90002001c01c8b4f194e1adc3618049169634e401386b1001e006458a4001969600042ae8001165600e40038017004e012400a801b169e1ac41548b2100862c5200dce5b169d001e21c8b2b0003002c5008001000e2d2c00ac0270029001e00380010072115c064801b1a060b1436286f90d720a6470c8b4915a2) (q (ReplayFast.packedGroup 4 0x14005802d187605ec35f86f7002e0194010400d801a00b2004c009001617640238b50801300240054005800e000c0128005001b002c0078b4c800b007c00680130009003600585910052011c003801d0006018c000c00b0bb2014c2a0804f002a30ec01786bf0a061bdc00b801904ba0af40068049008a39141de80008027105400940018002017a007c00100b90036006800e8043000402a401f80ae00e200cc00105d9005e00082ee802b17fc0074013803e0182005c04b169d0006000800e801317845a6400580ae2f82000c025085e2cac01183d5164200cc0048057169200cc00b8003002600640108ad100562b8435e86e70d6e1b741f8806d079e00045a78b3316a2002c6948b4a8003001401980170006009c0118047002a00045f14015862a00fc273801508da394c0d58a70804300cc00980208057010c014802195a202140044019882a00ca009c04d006610545998033083e2d340238b51002e000c14c8ae10d7e1d842198d5b169d002e0298541009e016c247866d00cd001602b8017006610bc01181dd079e120c00c800509e2280405d800302ea002c01a87a70076067a005c0570046013400280331402105427880690bfe10bc1e7805908e20f545d38be100b6013c029848f09261504178400580ae008c019842f0906) (ReplayFast.packedGroup 1 0x6c0208011004a002c002800d008e001c00e80030542000456140058016001437286b9187600b2002c0050016164401440058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20343 : (runProg 6 (evenMask 217) (s20343,get4 s20343 0) p20343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s20343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5131,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u72 Z818 72),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1765,Z7806,Z1765,Z1765⟩,(R u128 Z2903 128)⟩,⟨⟨(R Z321 u8 8),(R (R Z6766 u21 21) u85 85),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1030,(R (R Z7378 u44 44) u108 108),Z1030,Z1030⟩,(R Z2164 u108 108),(R u128 Z3240 128)⟩,⟨⟨Z509,Z6923,Z509,Z509⟩,⟨Z1249,(R (R Z7546 u44 44) u108 108),Z1249,Z1249⟩,(R (R Z2537 u97 97) u117 117),Z3570⟩,⟨⟨Z689,Z7029,Z689,Z689⟩,⟨Z1512,Z7662,Z1512,Z1512⟩,(R Z2696 u100 100),Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5405,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z7262,Z908,Z908⟩,⟨(R u36 Z1837 36),Z7837,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u72 Z391 72),(R (R Z6806 u21 21) u85 85),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1111,(R (R Z7417 u21 21) u85 85),Z1111,Z1111⟩,(R u37 Z2287 37),(R u128 Z3312 128)⟩,⟨⟨Z566,(R (R Z6952 u44 44) u108 108),Z566,Z566⟩,⟨(R Z1357 u89 89),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2581,Z3635⟩,⟨⟨Z721,(R (R Z7103 u21 21) u85 85),Z721,Z721⟩,⟨Z1547,Z7699,Z1547,Z1547⟩,(R Z2777 u38 38),Z4657⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z7301,Z933,Z933⟩,(R u102 (R u101 Z1941 101) 102),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z411 1),Z6843,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1156,(R (R Z7471 u44 44) u108 108),Z1156,Z1156⟩,(R Z2355 u38 38),Z3380⟩,⟨⟨(R Z614 u108 108),Z6977,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1401 27),(R (R Z7607 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2630,Z3743⟩,⟨⟨Z758,Z7142,Z758,Z758⟩,⟨(R u91 Z1590 91),(R (R Z7741 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2830,Z5022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5839,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z7335,Z1000,Z1000⟩,(R u57 Z2067 57),(R u128 Z3186 128)⟩,⟨⟨Z482,(R (R Z6888 u21 21) u85 85),Z482,Z482⟩,⟨Z1201,Z7509,Z1201,Z1201⟩,(R (R Z2434 u103 103) u109 109),Z3446⟩,⟨⟨Z672,Z7006,Z672,Z672⟩,⟨Z1489,(R (R Z7627 u21 21) u85 85),Z1489,Z1489⟩,(R u36 Z2661 36),Z3816⟩,⟨⟨Z780,Z7168,Z780,Z780⟩,⟨(R u128 Z1645 128),(R (R Z7776 u44 44) u108 108),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2872,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5144,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u72 Z823 72),(R (R Z7224 u21 21) u85 85),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7818 u44 44) u108 108),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u72 Z334 72),(R (R Z6772 u44 44) u108 108),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1034,Z7384,Z1034,Z1034⟩,(R Z2169 u108 108),Z3251⟩,⟨⟨(R u27 Z522 27),Z6928,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1330 u25 25),(R (R Z7550 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2553,Z3578⟩,⟨⟨Z700,Z7059,Z700,Z700⟩,⟨Z1516,(R (R Z7668 u44 44) u108 108),Z1516,Z1516⟩,(R u37 Z2703 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5431,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z913,Z7269,Z913,Z913⟩,⟨(R u37 Z1881 37),Z7849,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u72 Z395 72),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1115,(R (R Z7421 u21 21) u85 85),Z1115,Z1115⟩,Z2299,(R u128 Z3316 128)⟩,⟨⟨(R Z588 u44 44),(R (R Z6961 u21 21) u85 85),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z7589 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2586,Z3661⟩,⟨⟨Z726,(R (R Z7111 u44 44) u108 108),Z726,Z726⟩,⟨Z1552,(R (R Z7713 u44 44) u108 108),Z1552,Z1552⟩,(R u102 Z2793 102),Z4914⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5587,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z7312,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z437 65),Z6851,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1180,(R (R Z7489 u21 21) u85 85),Z1180,Z1180⟩,Z2386,Z3388⟩,⟨⟨Z618,(R (R Z6985 u44 44) u108 108),Z618,Z618⟩,⟨(R u91 Z1424 91),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2642 u123 123),Z3752⟩,⟨⟨Z764,Z7149,Z764,Z764⟩,⟨(R u91 Z1597 91),(R (R Z7749 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2850,Z5040⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z6718 u21 21) u85 85),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1011,Z7347,Z1011,Z1011⟩,(R u121 Z2106 121),(R u128 Z3195 128)⟩,⟨⟨Z489,Z6895,Z489,Z489⟩,⟨Z1219,Z7522,Z1219,Z1219⟩,Z2444,Z3475⟩,⟨⟨Z676,Z7011,Z676,Z676⟩,⟨(R (R Z1499 u85 85) u89 89),Z7643,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2665,Z3823⟩,⟨⟨Z787,(R (R Z7181 u44 44) u108 108),Z787,Z787⟩,⟨Z1649,(R (R Z7780 u44 44) u108 108),Z1649,Z1649⟩,(R u128 Z2887 128),Z5098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5180,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z866 65),(R (R Z7231 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u36 Z1819 36),(R (R Z7823 u44 44) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 Z383 72),Z6787,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1040,Z7392,Z1040,Z1040⟩,Z2211,(R Z3263 u123 123)⟩,⟨⟨(R u91 Z548 91),Z6935,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1346,(R (R Z7568 u21 21) u85 85),Z1346,Z1346⟩,Z2560,Z3603⟩,⟨⟨Z705,(R (R Z7082 u21 21) u85 85),Z705,Z705⟩,⟨Z1520,Z7673,Z1520,Z1520⟩,Z2753,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5443,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,(R (R Z7274 u44 44) u108 108),Z921,Z921⟩,(R u102 (R u101 Z1933 101) 102),(R u121 Z2979 121)⟩,⟨⟨(R u72 Z399 72),Z6824,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1138,Z7442,Z1138,Z1138⟩,Z2341,Z3339⟩,⟨⟨Z592,(R (R Z6966 u21 21) u85 85),Z592,Z592⟩,⟨(R u91 Z1388 91),(R (R Z7595 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2590,Z3689⟩,⟨⟨Z733,(R (R Z7121 u44 44) u108 108),Z733,Z733⟩,⟨(R u27 Z1560 27),Z7718,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2801 u117 117),Z4957⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5606,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),(R (R Z7321 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1971 37),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),Z6859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1184,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1184,Z1184⟩,Z2403,Z3417⟩,⟨⟨Z647,Z6992,Z647,Z647⟩,⟨(R u91 Z1429 91),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u36 Z2650 36),Z3759⟩,⟨⟨Z770,(R (R Z7154 u44 44) u108 108),Z770,Z770⟩,⟨Z1608,Z7759,Z1608,Z1608⟩,(R Z2857 u103 103),Z5073⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6726,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1019,(R (R Z7363 u44 44) u108 108),Z1019,Z1019⟩,Z2135,(R u128 Z3199 128)⟩,⟨⟨Z497,Z6908,Z497,Z497⟩,⟨(R u72 Z1230 72),Z7531,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u128 Z2469 128),Z3508⟩,⟨⟨Z680,(R (R Z7017 u44 44) u108 108),Z680,Z680⟩,⟨Z1503,Z7650,Z1503,Z1503⟩,Z2674,Z3833⟩,⟨⟨(R Z803 u8 8),Z7205,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7794,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2891,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5369,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,(R (R Z7250 u44 44) u108 108),Z892,Z892⟩,⟨(R u36 Z1825 36),(R (R Z7828 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2946⟩,⟨⟨(R u72 Z387 72),Z6800,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1107,Z7405,Z1107,Z1107⟩,(R (R Z2220 u108 108) u123 123),(R u128 Z3301 128)⟩,⟨⟨(R u91 Z557 91),Z6942,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1353,(R (R Z7573 u21 21) u85 85),Z1353,Z1353⟩,Z2574,Z3616⟩,⟨⟨Z713,Z7089,Z713,Z713⟩,⟨Z1534,Z7688,Z1534,Z1534⟩,Z2762,Z4107⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5474,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,Z7280,Z929,Z929⟩,(R u102 (R u101 Z1937 101) 102),Z2998⟩,⟨⟨(R u72 Z403 72),Z6835,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R Z1146 u85 85),Z7464,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2350 u38 38),Z3373⟩,⟨⟨Z603,Z6973,Z603,Z603⟩,⟨(R u27 Z1396 27),(R (R Z7601 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2618 u59 59),Z3713⟩,⟨⟨Z753,Z7137,Z753,Z753⟩,⟨(R u91 Z1580 91),(R (R Z7734 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2815,Z5003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5703,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2011,Z3166⟩,⟨⟨Z475,(R (R Z6866 u44 44) u108 108),Z475,Z475⟩,⟨(R Z1196 u85 85),(R (R Z7499 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R (R Z2429 u103 103) u109 109),Z3437⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7001,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7621 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u36 Z2657 36),Z3789⟩,⟨⟨Z775,Z7160,Z775,Z775⟩,⟨(R Z1629 u64 64),Z7771,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2863,Z5082⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6751 u21 21) u85 85),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1026,(R (R Z7370 u44 44) u108 108),Z1026,Z1026⟩,Z2150,Z3211⟩,⟨⟨Z501,Z6917,Z501,Z501⟩,⟨(R u72 Z1237 72),Z7536,(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u57 Z2490 57),Z3551⟩,⟨⟨Z685,Z7022,Z685,Z685⟩,⟨Z1507,Z7655,Z1507,Z1507⟩,Z2680,Z3854⟩,⟨⟨(R u72 Z811 72),(R (R Z7215 u21 21) u85 85),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1712,(R (R Z7800 u44 44) u108 108),Z1712,Z1712⟩,(R u128 Z2896 128),Z5120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5136,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u72 Z820 72),(R (R Z7221 u21 21) u85 85),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1791,Z7808,Z1791,Z1791⟩,Z2904⟩,⟨⟨(R Z322 u8 8),Z6768,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1031,(R (R Z7379 u44 44) u108 108),Z1031,Z1031⟩,(R Z2165 u108 108),(R u128 Z3245 128)⟩,⟨⟨Z510,Z6924,Z510,Z510⟩,⟨Z1307,(R (R Z7547 u44 44) u108 108),Z1307,Z1307⟩,Z2541,Z3572⟩,⟨⟨Z690,(R (R Z7040 u21 21) u85 85),Z690,Z690⟩,⟨Z1513,Z7664,Z1513,Z1513⟩,(R Z2697 u100 100),Z3868⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5408,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z909,Z7263,Z909,Z909⟩,⟨(R u36 Z1841 36),Z7838,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u72 Z392 72),(R (R Z6807 u21 21) u85 85),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1112,(R (R Z7418 u21 21) u85 85),Z1112,Z1112⟩,(R u37 Z2290 37),(R u128 Z3313 128)⟩,⟨⟨Z576,Z6956,Z576,Z576⟩,⟨(R Z1358 u89 89),(R (R Z7582 u21 21) u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2582,Z3641⟩,⟨⟨Z722,(R (R Z7104 u21 21) u85 85),Z722,Z722⟩,⟨Z1548,Z7703,Z1548,Z1548⟩,(R Z2778 u38 38),Z4906⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,(R (R Z7307 u21 21) u85 85),Z934,Z934⟩,(R u102 Z1957 102),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u1 Z415 1),Z6848,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1157,(R (R Z7472 u44 44) u108 108),Z1157,Z1157⟩,(R Z2378 u109 109),Z3382⟩,⟨⟨(R Z615 u108 108),Z6978,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),(R (R Z7608 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2632,Z3746⟩,⟨⟨Z759,(R (R Z7145 u44 44) u108 108),Z759,Z759⟩,⟨(R u91 Z1591 91),Z7743,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2837,Z5025⟩⟩,⟨⟨⟨Z141,Z5848,Z141,Z141⟩,⟨Z1001,(R (R Z7336 u44 44) u108 108),Z1001,Z1001⟩,(R u57 Z2070 57),(R u128 Z3187 128)⟩,⟨⟨Z484,Z6892,Z484,Z484⟩,⟨Z1206,Z7512,Z1206,Z1206⟩,Z2435,Z3469⟩,⟨⟨Z673,Z7007,Z673,Z673⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7628 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2662,Z3817⟩,⟨⟨Z781,(R (R Z7175 u21 21) u85 85),Z781,Z781⟩,⟨Z1646,(R (R Z7777 u44 44) u108 108),Z1646,Z1646⟩,Z2875,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z826,(R (R Z7225 u21 21) u85 85),Z826,Z826⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7819 u44 44) u108 108),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6773,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1035,Z7385,Z1035,Z1035⟩,Z2170,Z3252⟩,⟨⟨(R u91 Z541 91),Z6932,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1331 u25 25),Z7555,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2554,Z3589⟩,⟨⟨Z701,Z7060,Z701,Z701⟩,⟨Z1517,(R (R Z7669 u44 44) u108 108),Z1517,Z1517⟩,(R u37 Z2706 37),Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z914,Z7270,Z914,Z914⟩,(R u37 Z1885 37),(R u121 Z2976 121)⟩,⟨⟨(R u72 Z396 72),(R (R Z6812 u21 21) u85 85),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1132,(R (R Z7427 u44 44) u108 108),Z1132,Z1132⟩,Z2329,Z3317⟩,⟨⟨(R Z589 u44 44),(R (R Z6963 u21 21) u85 85),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2587,Z3663⟩,⟨⟨Z728,Z7112,Z728,Z728⟩,⟨(R u27 Z1554 27),(R (R Z7714 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u102 Z2796 102),Z4917⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),(R (R Z7313 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1962 37),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z441 65),Z6852,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,(R (R Z7490 u21 21) u85 85),Z1181,Z1181⟩,Z2388,Z3390⟩,⟨⟨Z640,Z6986,Z640,Z640⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2644 u123 123),Z3754⟩,⟨⟨Z765,Z7150,Z765,Z765⟩,⟨(R u91 Z1598 91),(R (R Z7750 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2853 u103 103) u117 117),Z5064⟩⟩,⟨⟨⟨(R Z191 u100 100),Z6721,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1013,Z7351,Z1013,Z1013⟩,(R (R Z2112 u97 97) u109 109),(R u128 Z3196 128)⟩,⟨⟨Z491,Z6901,Z491,Z491⟩,⟨(R Z1224 u8 8),(R (R Z7524 u44 44) u108 108),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2450,Z3489⟩,⟨⟨Z677,Z7013,Z677,Z677⟩,⟨Z1500,(R (R Z7645 u44 44) u108 108),Z1500,Z1500⟩,(R u36 Z2666 36),Z3824⟩,⟨⟨Z796,Z7182,Z796,Z796⟩,⟨(R u128 Z1650 128),Z7784,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2888,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5187,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z7242,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u36 Z1821 36),(R (R Z7824 u44 44) u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 Z384 72),Z6796,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1041,Z7393,Z1041,Z1041⟩,Z2214,(R u128 Z3291 128)⟩,⟨⟨(R u91 Z550 91),(R (R Z6939 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1347,(R (R Z7570 u21 21) u85 85),Z1347,Z1347⟩,Z2568,Z3613⟩,⟨⟨Z707,Z7086,Z707,Z707⟩,⟨Z1524,Z7674,Z1524,Z1524⟩,Z2755,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,(R (R Z7275 u44 44) u108 108),Z924,Z924⟩,(R u102 (R u101 Z1934 101) 102),(R u121 Z2980 121)⟩,⟨⟨(R u72 Z400 72),Z6829,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1139,(R (R Z7446 u44 44) u108 108),Z1139,Z1139⟩,Z2342,Z3341⟩,⟨⟨Z593,(R (R Z6968 u21 21) u85 85),Z593,Z593⟩,⟨(R u91 Z1390 91),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2592,Z3690⟩,⟨⟨Z739,Z7124,Z739,Z739⟩,⟨(R u27 Z1565 27),Z7720,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2806,Z4962⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R (R Z7322 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1972 37),(R u121 Z3144 121)⟩,⟨⟨(R Z455 u89 89),(R (R Z6863 u44 44) u108 108),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1193,(R (R Z7495 u21 21) u85 85),Z1193,Z1193⟩,Z2404,Z3432⟩,⟨⟨Z650,(R (R Z6994 u44 44) u108 108),Z650,Z650⟩,⟨(R u91 Z1430 91),(R (R Z7618 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2651,Z3763⟩,⟨⟨Z772,(R (R Z7155 u44 44) u108 108),Z772,Z772⟩,⟨Z1618,Z7764,Z1618,Z1618⟩,(R (R Z2858 u103 103) u117 117),Z5074⟩⟩,⟨⟨⟨Z247,Z6727,Z247,Z247⟩,⟨Z1021,Z7364,Z1021,Z1021⟩,Z2137,(R u128 Z3200 128)⟩,⟨⟨Z498,Z6909,Z498,Z498⟩,⟨Z1232,(R (R Z7532 u44 44) u108 108),Z1232,Z1232⟩,(R u128 Z2471 128),Z3545⟩,⟨⟨Z681,(R (R Z7018 u44 44) u108 108),Z681,Z681⟩,⟨Z1504,Z7652,Z1504,Z1504⟩,Z2675,Z3835⟩,⟨⟨(R u72 Z805 72),Z7206,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7797 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u128 Z2893 128),Z5111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5383,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z7257,Z898,Z898⟩,⟨(R u36 Z1830 36),(R (R Z7830 u44 44) u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z388 72),Z6801,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1108,(R (R Z7412 u21 21) u85 85),Z1108,Z1108⟩,(R (R Z2221 u108 108) u123 123),(R u128 Z3302 128)⟩,⟨⟨(R u91 Z558 91),Z6948,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1354 u89 89),(R (R Z7575 u21 21) u85 85),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2577,Z3619⟩,⟨⟨Z716,(R (R Z7097 u21 21) u85 85),Z716,Z716⟩,⟨Z1543,(R (R Z7690 u44 44) u108 108),Z1543,Z1543⟩,Z2764,Z4175⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5479,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z930,(R (R Z7294 u21 21) u85 85),Z930,Z930⟩,(R u102 (R u101 Z1938 101) 102),(R (R Z3074 u59 59) u64 64)⟩,⟨⟨(R u72 Z404 72),Z6839,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1147,(R (R Z7468 u44 44) u108 108),Z1147,Z1147⟩,(R Z2351 u38 38),Z3375⟩,⟨⟨Z605,Z6974,Z605,Z605⟩,⟨(R u27 Z1397 27),(R (R Z7602 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2623,Z3716⟩,⟨⟨Z754,(R (R Z7138 u44 44) u108 108),Z754,Z754⟩,⟨(R u91 Z1584 91),Z7735,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2821,Z5005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,(R (R Z7326 u21 21) u85 85),Z985,Z985⟩,(R (R Z2035 u8 8) u38 38),Z3175⟩,⟨⟨Z478,(R (R Z6867 u44 44) u108 108),Z478,Z478⟩,⟨(R Z1197 u85 85),Z7502,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2430 u103 103) u109 109),Z3439⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7002 u44 44) u108 108),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1470 u25 25),(R (R Z7623 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2658,Z3799⟩,⟨⟨Z776,Z7161,Z776,Z776⟩,⟨(R u128 Z1641 128),Z7772,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2865,Z5084⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6757 u44 44) u108 108),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1027,Z7371,Z1027,Z1027⟩,Z2152,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z506,(R (R Z6919 u21 21) u85 85),Z506,Z506⟩,⟨(R u72 Z1241 72),Z7537,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u121 Z2516 121),Z3564⟩,⟨⟨Z686,Z7023,Z686,Z686⟩,⟨Z1508,Z7658,Z1508,Z1508⟩,Z2682,Z3860⟩,⟨⟨(R u72 Z812 72),(R (R Z7216 u21 21) u85 85),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u36 Z1726 36),(R (R Z7801 u44 44) u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2898,Z5123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5139,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z821 72),(R (R Z7222 u21 21) u85 85),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1811,Z7810,Z1811,Z1811⟩,Z2908⟩,⟨⟨(R Z323 u8 8),Z6769,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1032,(R (R Z7380 u44 44) u108 108),Z1032,Z1032⟩,(R Z2166 u108 108),(R u128 Z3246 128)⟩,⟨⟨Z511,(R (R Z6925 u44 44) u108 108),Z511,Z511⟩,⟨Z1324,(R (R Z7548 u44 44) u108 108),Z1324,Z1324⟩,Z2547,Z3575⟩,⟨⟨Z691,Z7044,Z691,Z691⟩,⟨Z1514,Z7665,Z1514,Z1514⟩,(R Z2698 u100 100),Z3873⟩⟩,⟨⟨⟨Z35,Z5409,Z35,Z35⟩,⟨Z910,(R (R Z7265 u44 44) u108 108),Z910,Z910⟩,⟨(R u37 Z1879 37),Z7840,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u72 Z393 72),(R (R Z6808 u21 21) u85 85),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1113,(R (R Z7419 u21 21) u85 85),Z1113,Z1113⟩,(R u37 Z2291 37),(R u128 Z3314 128)⟩,⟨⟨Z577,(R (R Z6959 u21 21) u85 85),Z577,Z577⟩,⟨(R u27 Z1365 27),(R (R Z7584 u21 21) u85 85),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2583,Z3642⟩,⟨⟨Z723,(R (R Z7105 u21 21) u85 85),Z723,Z723⟩,⟨Z1550,(R (R Z7705 u44 44) u108 108),Z1550,Z1550⟩,(R Z2779 u38 38),Z4910⟩⟩,⟨⟨⟨Z87,Z5504,Z87,Z87⟩,⟨Z935,Z7310,Z935,Z935⟩,(R u37 Z1959 37),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z6849 u44 44) u108 108),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1158,Z7475,Z1158,Z1158⟩,Z2382,Z3384⟩,⟨⟨(R Z616 u108 108),Z6979,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R (R Z7609 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2636,Z3749⟩,⟨⟨Z760,Z7146,Z760,Z760⟩,⟨(R u91 Z1592 91),Z7744,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2839,Z5027⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5857,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1002,Z7337,Z1002,Z1002⟩,(R u121 Z2093 121),(R u128 Z3188 128)⟩,⟨⟨Z485,Z6893,Z485,Z485⟩,⟨Z1208,(R (R Z7515 u44 44) u108 108),Z1208,Z1208⟩,Z2437,Z3470⟩,⟨⟨Z674,(R (R Z7009 u44 44) u108 108),Z674,Z674⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7636 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u36 Z2663 36),Z3818⟩,⟨⟨Z783,Z7177,Z783,Z783⟩,⟨(R u128 Z1647 128),(R (R Z7778 u44 44) u108 108),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2878,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5158,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z840 1),Z7229,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7820 u44 44) u108 108),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u72 Z380 72),Z6774,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1037,Z7386,Z1037,Z1037⟩,(R (R Z2194 u44 44) u59 59),Z3253⟩,⟨⟨(R u91 Z544 91),(R (R Z6933 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,Z7559,Z1344,Z1344⟩,Z2558,Z3593⟩,⟨⟨Z703,Z7062,Z703,Z703⟩,⟨Z1518,(R (R Z7670 u44 44) u108 108),Z1518,Z1518⟩,(R u37 Z2708 37),Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z918,(R (R Z7272 u44 44) u108 108),Z918,Z918⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2977 121)⟩,⟨⟨(R u72 Z397 72),(R (R Z6813 u21 21) u85 85),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1134,Z7428,Z1134,Z1134⟩,Z2332,Z3326⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z7591 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2588,Z3668⟩,⟨⟨Z729,Z7114,Z729,Z729⟩,⟨(R u27 Z1558 27),(R (R Z7715 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u102 Z2798 102),Z4928⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),Z7314,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),Z6854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1182,(R (R Z7491 u21 21) u85 85),Z1182,Z1182⟩,Z2389,Z3412⟩,⟨⟨Z642,Z6988,Z642,Z642⟩,⟨(R u91 Z1426 91),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2646 u123 123),Z3756⟩,⟨⟨Z766,(R (R Z7152 u44 44) u108 108),Z766,Z766⟩,⟨Z1603,(R (R Z7751 u44 44) u108 108),Z1603,Z1603⟩,(R (R Z2855 u103 103) u117 117),Z5066⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6724 u44 44) u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1016,Z7353,Z1016,Z1016⟩,Z2117,(R u128 Z3197 128)⟩,⟨⟨Z492,Z6906,Z492,Z492⟩,⟨(R Z1225 u8 8),Z7526,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R Z2458 u44 44) u64 64),Z3491⟩,⟨⟨Z678,Z7014,Z678,Z678⟩,⟨Z1501,Z7646,Z1501,Z1501⟩,(R u36 Z2667 36),Z3825⟩,⟨⟨(R Z798 u8 8),(R (R Z7189 u21 21) u85 85),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u128 Z1651 128),Z7785,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2889,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5218,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z7245,Z883,Z883⟩,⟨(R u36 Z1822 36),(R (R Z7825 u44 44) u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 Z385 72),Z6797,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1095,(R (R Z7398 u21 21) u85 85),Z1095,Z1095⟩,(R (R Z2217 u108 108) u123 123),(R u128 Z3293 128)⟩,⟨⟨(R u91 Z554 91),Z6940,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1350,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1350,Z1350⟩,Z2570,Z3614⟩,⟨⟨Z709,Z7087,Z709,Z709⟩,⟨Z1525,Z7675,Z1525,Z1525⟩,Z2758,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z925,(R (R Z7276 u44 44) u108 108),Z925,Z925⟩,(R u102 (R u101 Z1935 101) 102),(R u121 Z2981 121)⟩,⟨⟨(R u72 Z401 72),Z6830,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1144 u85 85),Z7455,(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2345,Z3353⟩,⟨⟨Z596,(R (R Z6969 u21 21) u85 85),Z596,Z596⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7599 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2593,Z3694⟩,⟨⟨Z751,Z7128,Z751,Z751⟩,⟨(R u27 Z1571 27),Z7721,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2808,Z4984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5659,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R (R Z7323 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1973 37),(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z459,(R (R Z6864 u44 44) u108 108),Z459,Z459⟩,⟨Z1194,(R (R Z7496 u21 21) u85 85),Z1194,Z1194⟩,Z2406,Z3433⟩,⟨⟨(R Z665 u69 69),Z6995,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1446,(R (R Z7619 u21 21) u85 85),Z1446,Z1446⟩,(R u36 Z2653 36),Z3764⟩,⟨⟨Z773,(R (R Z7156 u44 44) u108 108),Z773,Z773⟩,⟨Z1620,(R (R Z7769 u44 44) u108 108),Z1620,Z1620⟩,Z2859,Z5077⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6734,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1022,Z7367,Z1022,Z1022⟩,(R Z2138 u44 44),Z3202⟩,⟨⟨Z499,(R (R Z6910 u44 44) u108 108),Z499,Z499⟩,⟨(R u72 Z1233 72),Z7533,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u128 Z2477 128),Z3546⟩,⟨⟨Z682,(R (R Z7019 u44 44) u108 108),Z682,Z682⟩,⟨Z1505,(R (R Z7653 u44 44) u108 108),Z1505,Z1505⟩,Z2677,Z3840⟩,⟨⟨Z806,Z7207,Z806,Z806⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7798 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u128 Z2894 128),Z5115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5399,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R (R Z7258 u44 44) u108 108),Z905,Z905⟩,⟨(R u36 Z1831 36),Z7833,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u72 Z389 72),Z6802,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1109,(R (R Z7413 u21 21) u85 85),Z1109,Z1109⟩,(R u37 Z2278 37),(R u128 Z3303 128)⟩,⟨⟨Z560,Z6949,Z560,Z560⟩,⟨(R Z1355 u89 89),(R (R Z7578 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2578,Z3620⟩,⟨⟨Z718,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z718,Z718⟩,⟨Z1545,Z7693,Z1545,Z1545⟩,(R Z2774 u38 38),Z4539⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5484,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,Z7296,Z931,Z931⟩,(R u102 (R u101 Z1939 101) 102),(R (R (R Z3075 u44 44) u59 59) u64 64)⟩,⟨⟨(R u72 Z405 72),(R (R Z6841 u44 44) u108 108),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1148,(R (R Z7469 u44 44) u108 108),Z1148,Z1148⟩,(R Z2353 u38 38),Z3376⟩,⟨⟨Z608,(R (R Z6975 u44 44) u108 108),Z608,Z608⟩,⟨(R u27 Z1399 27),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2626,Z3739⟩,⟨⟨Z755,Z7139,Z755,Z755⟩,⟨(R u91 Z1585 91),Z7736,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2827,Z5008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5748,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R (R Z7327 u21 21) u85 85),Z989,Z989⟩,(R u102 (R u72 Z2052 72) 102),Z3178⟩,⟨⟨Z480,Z6874,Z480,Z480⟩,⟨(R Z1198 u85 85),Z7504,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2432 u103 103) u109 109),Z3441⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7003,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1476,(R (R Z7624 u21 21) u85 85),Z1476,Z1476⟩,(R u36 Z2659 36),Z3810⟩,⟨⟨Z777,Z7165,Z777,Z777⟩,⟨(R u128 Z1642 128),Z7773,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2869,Z5085⟩⟩,⟨⟨⟨(R u72 Z287 72),Z6764,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1028,Z7375,Z1028,Z1028⟩,Z2161,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z507,Z6920,Z507,Z507⟩,⟨(R u72 Z1243 72),Z7540,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u121 Z2523 121),Z3566⟩,⟨⟨Z687,Z7024,Z687,Z687⟩,⟨Z1509,(R (R Z7660 u44 44) u108 108),Z1509,Z1509⟩,Z2688,Z3861⟩,⟨⟨(R u72 Z814 72),(R (R Z7217 u21 21) u85 85),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1737 u38 38),Z7804,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u128 Z2900 128),Z5125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5141,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z822,(R (R Z7223 u21 21) u85 85),Z822,Z822⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z7815,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z324 u8 8),Z6770,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1033,(R (R Z7381 u44 44) u108 108),Z1033,Z1033⟩,(R Z2167 u108 108),(R u128 Z3247 128)⟩,⟨⟨(R u27 Z518 27),Z6926,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1329 u25 25),(R (R Z7549 u44 44) u108 108),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2548,Z3577⟩,⟨⟨Z698,Z7045,Z698,Z698⟩,⟨Z1515,(R (R Z7667 u44 44) u108 108),Z1515,Z1515⟩,(R Z2699 u100 100),Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z911,Z7266,Z911,Z911⟩,⟨(R u37 Z1880 37),Z7844,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u72 Z394 72),(R (R Z6810 u21 21) u85 85),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1114,(R (R Z7420 u21 21) u85 85),Z1114,Z1114⟩,(R u37 Z2294 37),(R u128 Z3315 128)⟩,⟨⟨(R Z587 u44 44),(R (R Z6960 u21 21) u85 85),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7585 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2585,Z3658⟩,⟨⟨Z724,Z7110,Z724,Z724⟩,⟨Z1551,(R (R Z7712 u44 44) u108 108),Z1551,Z1551⟩,(R u102 Z2791 102),Z4912⟩⟩,⟨⟨⟨Z88,Z5505,Z88,Z88⟩,⟨(R u27 Z941 27),Z7311,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z434 65),Z6850,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1167,Z7477,Z1167,Z1167⟩,Z2385,Z3386⟩,⟨⟨(R Z617 u108 108),Z6983,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2639,Z3750⟩,⟨⟨Z761,Z7147,Z761,Z761⟩,⟨(R u91 Z1596 91),(R (R Z7748 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2841,Z5038⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1008,Z7339,Z1008,Z1008⟩,(R u121 Z2100 121),Z3193⟩,⟨⟨Z488,(R (R Z6894 u44 44) u108 108),Z488,Z488⟩,⟨Z1210,Z7519,Z1210,Z1210⟩,Z2439,Z3472⟩,⟨⟨Z675,Z7010,Z675,Z675⟩,⟨(R Z1496 u89 89),Z7640,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u36 Z2664 36),Z3820⟩,⟨⟨Z784,Z7180,Z784,Z784⟩,⟨(R u128 Z1648 128),(R (R Z7779 u44 44) u108 108),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2886,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5179,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z7230,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7821 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z382 72),(R (R Z6786 u44 44) u108 108),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1038,Z7388,Z1038,Z1038⟩,Z2207,Z3257⟩,⟨⟨(R u91 Z546 91),Z6934,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1345,(R (R Z7567 u21 21) u85 85),Z1345,Z1345⟩,Z2559,Z3596⟩,⟨⟨Z704,Z7076,Z704,Z704⟩,⟨Z1519,(R (R Z7671 u44 44) u108 108),Z1519,Z1519⟩,(R u37 Z2714 37),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5441,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R (R Z7273 u44 44) u108 108),Z920,Z920⟩,(R u102 (R u101 Z1932 101) 102),(R u121 Z2978 121)⟩,⟨⟨(R u72 Z398 72),(R (R Z6822 u44 44) u108 108),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1136,Z7438,Z1136,Z1136⟩,Z2339,Z3337⟩,⟨⟨(R Z591 u44 44),(R (R Z6965 u21 21) u85 85),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1387 91),(R (R Z7593 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2589,Z3670⟩,⟨⟨Z732,Z7119,Z732,Z732⟩,⟨(R u27 Z1559 27),(R (R Z7716 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u102 Z2799 102),Z4933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5604,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),(R (R Z7320 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z6856 u44 44) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1183,(R (R Z7492 u21 21) u85 85),Z1183,Z1183⟩,Z2398,Z3415⟩,⟨⟨Z643,Z6989,Z643,Z643⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2647,Z3757⟩,⟨⟨Z768,(R (R Z7153 u44 44) u108 108),Z768,Z768⟩,⟨Z1606,(R (R Z7752 u44 44) u108 108),Z1606,Z1606⟩,(R (R Z2856 u103 103) u117 117),Z5069⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6725,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1018,(R (R Z7355 u44 44) u108 108),Z1018,Z1018⟩,Z2126,(R u128 Z3198 128)⟩,⟨⟨Z495,Z6907,Z495,Z495⟩,⟨(R Z1227 u8 8),Z7529,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u128 Z2464 128),Z3495⟩,⟨⟨Z679,(R (R Z7016 u44 44) u108 108),Z679,Z679⟩,⟨Z1502,Z7648,Z1502,Z1502⟩,Z2669,Z3830⟩,⟨⟨(R Z799 u8 8),(R (R Z7202 u21 21) u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1653,Z7789,Z1653,Z1653⟩,(R u128 Z2890 128),Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,Z7248,Z885,Z885⟩,⟨(R u36 Z1824 36),(R (R Z7827 u44 44) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u72 Z386 72),(R (R Z6799 u44 44) u108 108),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1106,Z7401,Z1106,Z1106⟩,(R (R Z2219 u108 108) u123 123),(R u128 Z3294 128)⟩,⟨⟨(R u91 Z555 91),Z6941,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,(R (R Z7572 u21 21) u85 85),Z1351,Z1351⟩,Z2571,Z3615⟩,⟨⟨Z710,(R (R Z7088 u44 44) u108 108),Z710,Z710⟩,⟨Z1527,Z7678,Z1527,Z1527⟩,Z2760,Z4079⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5462,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,Z7279,Z926,Z926⟩,(R u102 (R u101 Z1936 101) 102),(R u121 Z2982 121)⟩,⟨⟨(R u72 Z402 72),Z6833,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1145 u85 85),(R (R Z7461 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2348,Z3372⟩,⟨⟨Z602,Z6972,Z602,Z602⟩,⟨Z1394,(R (R Z7600 u21 21) u85 85),Z1394,Z1394⟩,Z2594,Z3696⟩,⟨⟨Z752,(R (R Z7130 u44 44) u108 108),Z752,Z752⟩,⟨(R u27 Z1572 27),Z7728,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2810,Z4995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),(R (R Z7324 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1974 37),Z3158⟩,⟨⟨Z471,(R (R Z6865 u44 44) u108 108),Z471,Z471⟩,⟨(R Z1195 u85 85),(R (R Z7498 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2427,Z3434⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6997,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1447,(R (R Z7620 u21 21) u85 85),Z1447,Z1447⟩,(R u36 Z2655 36),Z3786⟩,⟨⟨Z774,Z7159,Z774,Z774⟩,⟨(R Z1628 u64 64),Z7770,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2862,Z5079⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z6741 u44 44) u108 108),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1025,Z7368,Z1025,Z1025⟩,(R Z2140 u44 44),Z3209⟩,⟨⟨Z500,Z6911,Z500,Z500⟩,⟨(R u72 Z1235 72),Z7534,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R Z2483 u108 108),Z3550⟩,⟨⟨Z684,(R (R Z7020 u44 44) u108 108),Z684,Z684⟩,⟨Z1506,Z7654,Z1506,Z1506⟩,Z2678,Z3841⟩,⟨⟨(R u72 Z808 72),(R (R Z7208 u44 44) u108 108),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7799 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2895,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5404,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z7259,Z906,Z906⟩,⟨(R u36 Z1834 36),Z7835,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u72 Z390 72),Z6804,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1110,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z1110,Z1110⟩,(R u37 Z2285 37),(R u128 Z3311 128)⟩,⟨⟨Z565,Z6951,Z565,Z565⟩,⟨(R Z1356 u89 89),(R (R Z7579 u21 21) u85 85),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2580,Z3633⟩,⟨⟨Z719,(R (R Z7101 u21 21) u85 85),Z719,Z719⟩,⟨Z1546,(R (R Z7698 u44 44) u108 108),Z1546,Z1546⟩,(R Z2776 u38 38),Z4607⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5490,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R (R Z7300 u44 44) u108 108),Z932,Z932⟩,(R u102 (R u101 Z1940 101) 102),(R u128 Z3089 128)⟩,⟨⟨Z406,Z6842,Z406,Z406⟩,⟨Z1155,(R (R Z7470 u44 44) u108 108),Z1155,Z1155⟩,(R Z2354 u38 38),Z3378⟩,⟨⟨(R Z613 u108 108),Z6976,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1400 27),(R (R Z7606 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2627,Z3742⟩,⟨⟨Z757,Z7140,Z757,Z757⟩,⟨(R u91 Z1586 91),Z7739,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2829,Z5010⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5798,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,(R (R Z7328 u21 21) u85 85),Z990,Z990⟩,(R u102 (R u72 Z2053 72) 102),(R Z3181 u64 64)⟩,⟨⟨Z481,Z6886,Z481,Z481⟩,⟨(R Z1200 u85 85),(R (R Z7505 u44 44) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2433 u103 103),Z3443⟩,⟨⟨Z671,Z7004,Z671,Z671⟩,⟨Z1483,(R (R Z7625 u21 21) u85 85),Z1483,Z1483⟩,Z2660,Z3811⟩,⟨⟨Z778,Z7167,Z778,Z778⟩,⟨Z1643,Z7774,Z1643,Z1643⟩,Z2871,Z5089⟩⟩,⟨⟨⟨Z300,Z6765,Z300,Z300⟩,⟨Z1029,(R (R Z7377 u44 44) u108 108),Z1029,Z1029⟩,Z2163,(R u128 Z3239 128)⟩,⟨⟨Z508,Z6921,Z508,Z508⟩,⟨(R u72 Z1247 72),Z7543,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u121 Z2529 121),Z3569⟩,⟨⟨Z688,Z7025,Z688,Z688⟩,⟨Z1511,Z7661,Z1511,Z1511⟩,Z2695,Z3863⟩,⟨⟨(R u72 Z817 72),(R (R Z7218 u21 21) u85 85),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R (R Z1762 u97 97) u100 100),Z7805,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u128 Z2902 128),Z5127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20343 ok20343)
