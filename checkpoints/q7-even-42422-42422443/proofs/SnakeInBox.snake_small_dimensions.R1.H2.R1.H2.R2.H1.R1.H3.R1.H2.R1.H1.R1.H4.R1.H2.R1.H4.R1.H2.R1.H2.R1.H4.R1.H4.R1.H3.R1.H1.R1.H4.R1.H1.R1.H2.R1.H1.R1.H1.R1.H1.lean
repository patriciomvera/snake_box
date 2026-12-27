import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249018049) (lf 990879885126402080) (lf 90117)) (node (lf 8412526040113556504708) (lf 138551552737404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 864793394579767354) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003056068993060733092) (lf 11006197796) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044522893318) (lf 3506485) (lf 8707908145663846449220) (lf 81605370723245044522893318)) (node (lf 434227) (lf 1008923977362178134) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 9372081002112122585152) (lf 1744981) (lf 1744981)) (node (lf 200118431989860) (lf 127558113624156) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 101715631349909) (lf 3342687) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638710399003) (lf 125355869110300) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1112467182681440268) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 7231790287708884205582) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 954870333587488792) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 7822176178857304195102) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329681) (lf 9395896332) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419804) (lf 7305757411287486660628) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1204359) (lf 3260685) (lf 8781532974780047196196) (lf 1204359)) (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 1135017068803883080) (lf 1794253) (lf 1794253)) (node (lf 131407143526567) (lf 655402) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5436219425) (lf 3326269) (lf 999920069864292432) (lf 5436219425)) (node (lf 134702591025301) (lf 1135032463510175844) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482325) (lf 9372081013107238862932) (lf 16443482325) (lf 16443482325)) (node (lf 1957999) (lf 5903624713299868942348) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952621706) (lf 3195245) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738222026805) (lf 963869282075574300) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 806234503185203220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 882783596853985294) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830105) (lf 109964249595932) (lf 2214830105) (lf 2214830105)) (node (lf 141300197695649) (lf 9371783745845017919518) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821469) (lf 9530114062) (lf 17248821469) (lf 17248821469)) (node (lf 139104664395965) (lf 8191345242015231868948) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3162395) (lf 127550328799274) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 1135014320964337722) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15906611405) (lf 1144052855360962684) (lf 15906611405) (lf 15906611405)) (node (lf 57731139051561) (lf 17180917808) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 83418980840616371454885892) (lf 3162443) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 94568603435036) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 12013748250) (lf 14430134471) (lf 14430134471)) (node (lf 9372022478413690945710) (lf 7305631306099873546252) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477261) (lf 3473779) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665325) (lf 1144019866924613660) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811344076) (lf 16576544810) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 13872528070710259417144) (lf 999877188910710798) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 123158188531870) (lf 900827138461597726) (lf 123158188531870) (lf 123158188531870)) (node (lf 11953940565910847266882) (lf 1008900885806055464) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 55531981545509) (lf 120956211920916) (lf 55531981545509) (lf 55531981545509)) (node (lf 140204578824383) (lf 84667764441114) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 891803995751956615) (lf 3457321) (lf 127550328799280) (lf 891803995751956615)) (node (lf 26941189316623) (lf 963880284506996808) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 8486457139288823463994) (lf 13893165199) (lf 13893165199)) (node (lf 15638012073) (lf 130855037943876) (lf 15638012073) (lf 15638012073))) (node (node (lf 14429659287) (lf 3408215) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 954855485616750620) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 16577495108) (lf 15101239497) (lf 15101239497)) (node (lf 2023669) (lf 8191246158425383026700) (lf 2023669) (lf 2023669))) (node (node (lf 86440483642843358226989070) (lf 3441021) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592287) (lf 1144031961552699420) (lf 4362592287) (lf 4362592287)) (node (lf 123710025195679) (lf 120958292295760) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599003) (lf 6936696429023057936404) (lf 16980599003) (lf 16980599003))) (node (node (lf 95119098552483) (lf 1026927928699289640) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 8265096200508301541416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681093) (lf 129752707727386) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926620958785) (lf 8191345245313766752282) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 1071944679627030560) (lf 286727)) (node (lf 6912548903) (lf 878307492130979886) (lf 6912548903) (lf 6912548903)) (node (lf 15638012101) (lf 1116994973712973882) (lf 15638012101) (lf 15638012101)) (node (lf 57731273482279) (lf 108862657576996) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 927837190347636870) (lf 3424567) (lf 1062958370958999622) (lf 927837190347636870)) (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 9371954905720602493000) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980484331) (lf 127558247841886) (lf 16980484331) (lf 16980484331))) (node (node (lf 828750302635278484) (lf 3514795) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 67623924883483) (lf 139649520484380) (lf 67623924883483) (lf 67623924883483)) (node (lf 6107586587) (lf 1112479277309526028) (lf 6107586587) (lf 6107586587)) (node (lf 8389566517) (lf 693632411162066958) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104910) (lf 1116999920173121560) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862567473) (lf 963864888861179934) (lf 70922862567473) (lf 70922862567473)) (node (lf 53332555735073) (lf 129751768203276) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224768221) (lf 8117450179329202356244) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1335435) (lf 3211535) (lf 107756703318058) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 1035935128759353396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794255) (lf 1117009267364134996) (lf 1794255) (lf 1794255)) (node (lf 9076843046387410583718) (lf 15838576682) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3506497) (lf 1153042459476590672) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1144040762276560998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416725) (lf 9150621013826612281444) (lf 16443416725) (lf 16443416725)) (node (lf 13503584176538449985582) (lf 8117234002149041668108) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143888236557) (lf 3342701) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 864793387331960860) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1112511163684077588) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 1044913185855242254) (lf 1040503) (lf 1040503))) (node (node (lf 6509830173) (lf 125357412614172) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151776) (lf 9150539910550412492830) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214564941984) (lf 129751902421006) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345000124) (lf 8707908119275567382548) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3293467) (lf 882808885621522480) (lf 11074183301)) (node (lf 103915460010125) (lf 963877535526600768) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 7822257255745224917044) (lf 5436465223) (lf 5436465223)) (node (lf 15638257893) (lf 120958896275516) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136316053) (lf 3293515) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564823) (lf 954849988058529820) (lf 1564823) (lf 1564823)) (node (lf 122609976631495) (lf 10738393120) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248919785) (lf 76971182997516) (lf 17248919785) (lf 17248919785))) (node (node (lf 51129237020685) (lf 3375481) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 1035937872303685660) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135028616763703500) (lf 135805256138800) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17249018089) (lf 1152999578523009038) (lf 17249018089) (lf 17249018089))) (node (node (lf 2885984291) (lf 1116999920575774750) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342661) (lf 7379535391378320605224) (lf 112713432342661) (lf 112713432342661)) (node (lf 64328745918533) (lf 130851816718356) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881518900173848766) (lf 7231970438291049119770) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 352267) (lf 3195179) (lf 7305793462074738245692) (lf 352267)) (node (lf 131403384938639) (lf 1117002671837872200) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 8265105217603160948794) (lf 6510223439) (lf 6510223439)) (node (lf 7315742763) (lf 122059079008326) (lf 7315742763) (lf 7315742763))) (node (node (lf 14429708439) (lf 3490139) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1035920280117379100) (lf 12953526453) (lf 12953526453)) (node (lf 14295834777) (lf 655411) (lf 14295834777) (lf 14295834777)) (node (lf 2007219) (lf 9445624755439914237964) (lf 2007219) (lf 2007219))) (node (node (lf 88521357615247) (lf 3383707) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 1135030259721961500) (lf 8523341883) (lf 8523341883)) (node (lf 122610245099679) (lf 1112511168515915868) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816699) (lf 8117288049742616723476) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413531813) (lf 1144021519011135528) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 8486511172588747358248) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307766132933) (lf 10737762336) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304359002337) (lf 882793492458635296) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 882795691481841700) (lf 548899)) (node (lf 11342766215) (lf 1026927929101942830) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 1116998272247857216) (lf 876623) (lf 876623)) (node (lf 108203214755541699262988326) (lf 127554355527716) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288457229) (lf 3359035) (lf 8707854103567829532742) (lf 3288457229)) (node (lf 33538661720085) (lf 1117015862219309152) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509764628) (lf 9150620998433449492552) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 15906676941) (lf 129757942218856) (lf 15906676941) (lf 15906676941))) (node (node (lf 85231410240267290920763402) (lf 3539301) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 1008901980485435420) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853203) (lf 1112510063635562508) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 8117261024846317568014) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022470681) (lf 92368305192988) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268288241696) (lf 1144008873956327454) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450596896) (lf 84671925010446) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067049149) (lf 8191246162823429537812) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597603) (lf 3277077) (lf 882808885621522474) (lf 1597603)) (node (lf 10920940896786848227364) (lf 878307492936286266) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1925315) (lf 1117010366875762774) (lf 1925315) (lf 1925315)) (node (lf 66527500755045) (lf 13153894448) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 1071986461069115472) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1144050657881211000) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 16577036300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040911023) (lf 6936669403027247153164) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537051025429) (lf 3260783) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 1026922976333217820) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 135800423841824) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 882783597659455502) (lf 2089207) (lf 2089207))) (node (node (lf 6510092321) (lf 136352529055772) (lf 6510092321) (lf 6510092321)) (node (lf 565315) (lf 9298185920734395400222) (lf 565315) (lf 565315)) (node (lf 15772459235) (lf 87970862596116) (lf 15772459235) (lf 15772459235)) (node (lf 2089087) (lf 7305631313796454940698) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3408159) (lf 990899676335603760) (lf 1105927)) (node (lf 103365704188044) (lf 1035935129564659776) (lf 103365704188044) (lf 103365704188044)) (node (lf 6375989319) (lf 9371810779537410097204) (lf 6375989319) (lf 6375989319)) (node (lf 15638257865) (lf 130854501072956) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 1116979577059786780) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868629) (lf 2023466) (lf 16711868629) (lf 16711868629)) (node (lf 17181819116) (lf 990868890009862156) (lf 17181819116) (lf 17181819116))) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9298023808194401697964) (lf 1008922871206674460) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825498701911) (lf 1112519962998456388) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 693635709696950292) (lf 2056315) (lf 2056315))) (node (node (lf 1017911383462019235) (lf 878297596123529256) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8412634141899923931268) (lf 9371783751342576058408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 10335158298) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841377) (lf 8117459189826991996954) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1155085) (lf 3326251) (lf 8560181066288524214332) (lf 1155085)) (node (lf 130853629116558) (lf 1144024269602144328) (lf 130853629116558) (lf 130853629116558)) (node (lf 6107603027) (lf 9150593969139103825978) (lf 6107603027) (lf 6107603027)) (node (lf 16040960235) (lf 140750776959046) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261025489527685140) (lf 3277149) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526441) (lf 95669054717980) (lf 12953526441) (lf 12953526441)) (node (lf 16711950489) (lf 14765416540) (lf 16711950489) (lf 16711950489)) (node (lf 2056403) (lf 1062926485121794060) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326807) (lf 3277185) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 1135032458745249820) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194654) (lf 84671790792716) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 81367082024980) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 107215270019136) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 8486529186987256873000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 108862389141536) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067233) (lf 7231970441589584003104) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 7231970443788607258660) (lf 1204357)) (node (lf 11745419399) (lf 1144021519413788718) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 1008916279237279816) (lf 876635) (lf 876635)) (node (lf 131407277777095) (lf 393258) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219407) (lf 3522875) (lf 8707863110767084290118) (lf 5436219407)) (node (lf 103916265447589) (lf 1144037459983581280) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785989) (lf 9150593983432754987092) (lf 121510330785989) (lf 121510330785989)) (node (lf 15906480301) (lf 7305550241306580729868) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897410068490) (lf 3457383) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 1144009971319816220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846151899) (lf 882803942785318926) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 8117288046444081840142) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749209) (lf 107214463729692) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 7896044219945569435678) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 9529851918) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653501) (lf 1044916484390387732) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 999907975236206634) (lf 2483134469)) (node (lf 1044936279962468516) (lf 1008908580441292858) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8634058124478226382986) (lf 1135030262943416416) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 66527500754985) (lf 14898937904) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 9298023787849274884120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 16577052686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 131407411994799) (lf 8191048000041778364428) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384569883) (lf 3482023) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658900736126696718364) (lf 900825483422728220) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12839492372788973043740) (lf 98417297195044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872528070710259515496) (lf 8117459183229922230286) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 123708011454617) (lf 107213927727134) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 837764099965665320) (lf 1728707) (lf 1728707)) (node (lf 8634112179769926238370) (lf 103364025614356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634747966) (lf 7231862351899992031258) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 108857020432432) (lf 11208351879)) (node (lf 1062952877763625100) (lf 1135014321366990912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989263) (lf 9298059835337991585850) (lf 6375989263) (lf 6375989263)) (node (lf 15638241449) (lf 120959433146436) (lf 15638241449) (lf 15638241449))) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 783718697226534940) (lf 3825639449) (lf 3825639449)) (node (lf 15101255833) (lf 2023472) (lf 15101255833) (lf 15101255833)) (node (lf 958547) (lf 8117450174931155845132) (lf 958547) (lf 958547))) (node (node (lf 52229017165847) (lf 3219847) (lf 52229017165847) (lf 52229017165847)) (node (lf 1135012671898681516) (lf 1144030862041055260) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 69825364418591) (lf 1112511167039520838) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833435) (lf 693635711844433940) (lf 8523833435) (lf 8523833435))) (node (node (lf 10773348927599102173218) (lf 900827139132686376) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 43435608825863) (lf 8486403086197690269736) (lf 43435608825863) (lf 43435608825863)) (node (lf 107598678076773038304034852) (lf 10335420442) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023611969) (lf 999883785980477466) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 918828891447050372) (lf 3375413) (lf 990899676335702084) (lf 918828891447050372)) (node (lf 3288719401) (lf 1035944475614822484) (lf 3288719401) (lf 3288719401)) (node (lf 14698602707) (lf 9372062984415078187066) (lf 14698602707) (lf 14698602707)) (node (lf 16846282987) (lf 15838576720) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261038684137005076) (lf 3211615) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 16711622825) (lf 109962706092060) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227672) (lf 15570722920) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9224480056518695862450) (lf 9445723834631716569100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421577519247) (lf 107213927677976) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 1144050653250650140) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 9395634188) (lf 1843297) (lf 1843297)) (node (lf 70926889492541) (lf 81369229557780) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6641602578041397330052) (lf 123158389948512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1008901985586118702) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 127554087092256) (lf 134705543946405) (lf 134705543946405)) (node (lf 17249050849) (lf 8117459193125526880288) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 141303956119745) (lf 999887084515360800) (lf 155653)) (node (lf 8412526040113757855876) (lf 139651064365182) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 900822191598796858) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 11006246948) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 96217938911367) (lf 3522869) (lf 9445777908613570691140) (lf 96217938911367)) (node (lf 483379) (lf 1026938375871692886) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 9298113886230101524552) (lf 51132995625029) (lf 51132995625029)) (node (lf 200119438647402) (lf 129757136912476) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 10805780629) (lf 3375457) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 126455380754460) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376104027) (lf 806229005090111500) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 666610815545278478) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 1008913529116033048) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 9297915704756752678942) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 120955675049996) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419772) (lf 8117414150532183326740) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335431) (lf 3293453) (lf 990882084149657636) (lf 1335431)) (node (lf 57727112241189) (lf 963877534721294388) (lf 57727112241189) (lf 57727112241189)) (node (lf 1925325) (lf 1144024268058640456) (lf 1925325) (lf 1925325)) (node (lf 131407143297191) (lf 14764703786) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3350935) (lf 1044956066809086032) (lf 1204243)) (node (lf 103915996881045) (lf 1144039662764933220) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803989) (lf 9150621006130030886998) (lf 14832803989) (lf 14832803989)) (node (lf 69826438291503) (lf 6936642381429482881036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981886983751221386) (lf 3244397) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738222026781) (lf 1116991671687872540) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 1112479277846396948) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 891790796242944014) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342732825) (lf 116561319460892) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305118368) (lf 9298059819944828796958) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101304993) (lf 120955809267726) (lf 15101304993) (lf 15101304993)) (node (lf 139104127525053) (lf 8560280123490093989908) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000375941) (lf 3195163) (lf 129749620490282) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 1144021520219095098) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832738445) (lf 8264979110216524578862) (lf 14832738445) (lf 14832738445)) (node (lf 66527500509225) (lf 107764756545596) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 83418980840616371656237060) (lf 3195211) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023609) (lf 783713199668314140) (lf 2023609) (lf 2023609)) (node (lf 14967038151) (lf 10335739930) (lf 14967038151) (lf 14967038151)) (node (lf 16040960233) (lf 720652911562194956) (lf 16040960233) (lf 16040960233))) (node (node (lf 51129505521677) (lf 3506547) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021045) (lf 954873077803057180) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008927827197329612) (lf 107764152565808) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17249018101) (lf 1044913185855504398) (lf 17249018101) (lf 17249018101))) (node (node (lf 1008911880453079192) (lf 954870333990141982) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953868501719538221060) (lf 1135001675372658728) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 59930430971973) (lf 122055723565076) (lf 59930430971973) (lf 59930430971973)) (node (lf 140203773386943) (lf 990876586591256602) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 106507) (lf 3506473) (lf 129749620490288) (lf 106507)) (node (lf 61026184060943) (lf 1008916280780783688) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 9150539925943575281722) (lf 16040845519) (lf 16040845519)) (node (lf 9150634525732254580904) (lf 140750642741316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671546515) (lf 3424599) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 963862685005709340) (lf 3825541145) (lf 3825541145)) (node (lf 16711950549) (lf 13288128563) (lf 16711950549) (lf 16711950549)) (node (lf 2056437) (lf 8560181039900245147660) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 1026943867054456860) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862871) (lf 135804450734160) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598971) (lf 7231844334202947633172) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517145063587) (lf 1035935127954047016) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 8486457129393218813992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681061) (lf 130852219371546) (lf 130307497681061) (lf 130307497681061)) (node (lf 14167680481138641207360) (lf 9445777885523826507802) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 1153009474127659040) (lf 548871)) (node (lf 6912598055) (lf 900827139535339566) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325892) (lf 1135009372222488634) (lf 127556839325892) (lf 127556839325892)) (node (lf 61029942616135) (lf 11006509092) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 927837191354310794) (lf 3473719) (lf 1153030364848586822) (lf 927837191354310794)) (node (lf 1466515) (lf 1144031966183538774) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879364) (lf 8486529204579442917448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 15906726061) (lf 129757271130206) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 837765192095219740) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8255135771) (lf 135799081664524) (lf 8255135771) (lf 8255135771)) (node (lf 7852564565) (lf 6936669404126758780942) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843072142) (lf 1135014318682636312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862567457) (lf 1008900885134966814) (lf 70922862567457) (lf 70922862567457)) (node (lf 70925010313249) (lf 130851279847436) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768189) (lf 8707745989688981749780) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597579) (lf 3178773) (lf 5369102378) (lf 1597579)) (node (lf 10920940892388331929636) (lf 1116999922052169780) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925327) (lf 1135023665873649748) (lf 1925327) (lf 1925327)) (node (lf 9076870068535266164902) (lf 15972810794) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3522881) (lf 1044957166320730192) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135043454868357240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 9395658764) (lf 134705007206597) (lf 134705007206597)) (node (lf 13503584176538181550126) (lf 8707529812508821061644) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 33537319477275) (lf 3162479) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 900822184887795740) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 1062947928283119636) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 7231970431693979353102) (lf 974951) (lf 974951))) (node (node (lf 4362346521) (lf 126453166161948) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119008) (lf 9298113863140357341214) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040483) (lf 130851414065166) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513899808129212) (lf 720660605996105754) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3326235) (lf 999902477677985840) (lf 13221666949)) (node (lf 130304812884133) (lf 1008911878976176192) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376005711) (lf 7379562419573154644020) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 122058407919676) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 810731505810817156) (lf 3342667) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2023615) (lf 963857187447488540) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 12013830180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753462198504) (lf 999876089398771724) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 51131384569877) (lf 3408249) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 1117002666804314140) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135030266232471756) (lf 1112496872717058108) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249018041) (lf 8191345238716696985614) (lf 17249018041) (lf 17249018041))) (node (node (lf 2886000675) (lf 1135014319085289502) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 7822257249148155150376) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162274341) (lf 87971265249306) (lf 59930162274341) (lf 59930162274341)) (node (lf 9408965512754617893054) (lf 8117414153830718210074) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155211) (lf 3244331) (lf 8117450201319434911804) (lf 1155211)) (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 9371909862027747311674) (lf 6510223433) (lf 6510223433)) (node (lf 7449960547) (lf 127556637229126) (lf 7449960547) (lf 7449960547))) (node (node (lf 7895918115861830975622) (lf 3178845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 1116985074618007580) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 1466448) (lf 16711852185) (lf 16711852185)) (node (lf 2056439) (lf 990868890010124300) (lf 2056439) (lf 2056439))) (node (node (lf 105014166282395) (lf 3408255) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 1144037459110920220) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 1153057309057876060) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 738671705970737172) (lf 16846250171) (lf 16846250171))) (node (node (lf 95119098552453) (lf 107214062059566) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 9150593959243499175976) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307766132901) (lf 10737811488) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002305) (lf 87966299324448) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 90165322530852) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1035935128356700206) (lf 15503532199) (lf 15503532199)) (node (lf 647179) (lf 1135012670757371968) (lf 647179) (lf 647179)) (node (lf 108203214782563847118569510) (lf 129753378816036) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5435940877) (lf 3391803) (lf 8781641079862801956934) (lf 5435940877)) (node (lf 93091568025198314593337380) (lf 1117015865977405536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 9371981927318366765128) (lf 14832804051) (lf 14832804051)) (node (lf 15906676909) (lf 130857722298476) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590831888008332066826) (lf 3359079) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138001394393243) (lf 1026916379263352860) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846135515) (lf 1112511163147206668) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 8781343811501069385742) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214846493) (lf 107213658325020) (lf 2214846493) (lf 2214846493)) (node (lf 96718788228421268019740704) (lf 7084387480700872769566) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 12987084341976316379168) (lf 87970459942926) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224719069) (lf 8560181044298291658772) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 107757508788266) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 900827140340645946) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 1135024765385277526) (lf 1925339) (lf 1925339)) (node (lf 57731273498697) (lf 13288128560) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3227973) (lf 1153051255569743952) (lf 1220629)) (node (lf 466983) (lf 1144052856904466556) (lf 466983) (lf 466983)) (node (lf 1761367) (lf 9529876494) (lf 1761367) (lf 1761367)) (node (lf 17114718415) (lf 7231817308207136849932) (lf 17114718415) (lf 17114718415))) (node (node (lf 51129237069845) (lf 3285391) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810909) (lf 1116994970222805020) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492374438441861204) (lf 1112492472791433248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 8117450176030667472910) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910169) (lf 138551552344092) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 9298275992726942973982) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 90169885884436) (lf 15772475619) (lf 15772475619)) (node (lf 70927023726687) (lf 720660608143589402) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 1044942872669356080) (lf 4764852231)) (node (lf 129754989961380) (lf 1116998270033264704) (lf 129754989961380) (lf 129754989961380)) (node (lf 7449731143) (lf 9298059832039456702516) (lf 7449731143) (lf 7449731143)) (node (lf 15638257833) (lf 140750105870396) (lf 15638257833) (lf 15638257833))) (node (node (lf 954862087049461892) (lf 3260753) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 1134993975837704220) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 417840) (lf 14430150809) (lf 14430150809)) (node (lf 17181819112) (lf 7231970430594467725324) (lf 17181819112) (lf 17181819112))) (node (node (lf 85837127663781805736280076) (lf 3506553) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730676) (lf 1026937269984591900) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332690001951) (lf 108863664291910) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523849851) (lf 6936669407425293664276) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 878300894658461736) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 7379562412976084877352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598382910851810972958756) (lf 103364428267546) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023841345) (lf 8191246166121964421146) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1206980094170578948) (lf 3440943) (lf 8117459212916736180292) (lf 1206980094170578948)) (node (lf 130854635823246) (lf 963886881576763476) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430150867) (lf 9298167921729048674362) (lf 14430150867) (lf 14430150867)) (node (lf 15906726115) (lf 14764703824) (lf 15906726115) (lf 15906726115))) (node (node (lf 10330428900450345598996) (lf 3293533) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 98967589650460) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 16577691740) (lf 16711753881) (lf 16711753881)) (node (lf 2056371) (lf 1071933684510752780) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282383) (lf 107215269134347) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 1144039658134208540) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 87970325725196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889607277) (lf 81369229508628) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 99517413499013) (lf 109964250415176) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 9150611973642008690728) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081079493) (lf 10738073632) (lf 134706081079493) (lf 134706081079493)) (node (lf 17249067201) (lf 8117414157129253093408) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 7305793448880598712356) (lf 1335429)) (node (lf 15503581351) (lf 878304193998700596) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 1026930677746794568) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 131407277777063) (lf 12616957994) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604685) (lf 3178813) (lf 9445777909713082318918) (lf 3288604685)) (node (lf 103916265447573) (lf 1144037463741677664) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 9298167936022699835476) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127590573) (lf 639588118269378572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120409073901723) (lf 3539303) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126003273486450842) (lf 837768490630152220) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070875) (lf 98415820800014) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 8560009904213916385294) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793625) (lf 107214866432028) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171361) (lf 8264979101420431556638) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821471) (lf 103363622961166) (lf 17248821471) (lf 17248821471)) (node (lf 141304224522429) (lf 1062930883168305172) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 1044943972181000234) (lf 4630618117)) (node (lf 127554691580068) (lf 1008913531397734458) (lf 127554691580068) (lf 127554691580068)) (node (lf 14832738501) (lf 1144037462198173792) (lf 14832738501) (lf 14832738501)) (node (lf 57731273269289) (lf 15570108464) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515699) (lf 8265042148516679974936) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 12013699092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773485231) (lf 9445426597056309575692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143888187405) (lf 3359091) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187765) (lf 1008911876090232860) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441811996) (lf 135800692539428) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643749955258445950943288) (lf 8191246159524894654478) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105563922088088) (lf 878300893987373086) (lf 105563922088088) (lf 105563922088088)) (node (lf 1859779) (lf 900814494748966952) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634616894) (lf 738675006653104154) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 1044943972181000240) (lf 13355835527)) (node (lf 1433647) (lf 1144019867797536832) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 9371846811632964010042) (lf 7449731087) (lf 7449731087)) (node (lf 136904835899561) (lf 122058944790596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838675991) (lf 3490133) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 837761893560287260) (lf 8120639541) (lf 8120639541)) (node (lf 16711868617) (lf 12617932860) (lf 16711868617) (lf 16711868617)) (node (lf 1007699) (lf 8781532961585907662860) (lf 1007699) (lf 1007699))) (node (node (lf 52228882915351) (lf 3375485) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 1008923970718318620) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186958) (lf 1112516664597741638) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 8117261028144852451348) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348921001831055364) (lf 954870334661230632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687899719) (lf 9150485872852442087464) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132963) (lf 120956614574106) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590881) (lf 1044919782925271066) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 112161729912970) (lf 3391797) (lf 1044942872669454404) (lf 112161729912970)) (node (lf 4362477615) (lf 1117009268907638868) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 9298059838636526469184) (lf 14430134419) (lf 14430134419)) (node (lf 1941613) (lf 15972810832) (lf 1941613) (lf 1941613))) (node (node (lf 88520954929301) (lf 3277151) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 116559775957020) (lf 16711622809) (lf 16711622809)) (node (lf 1117010369560772760) (lf 16577790056) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2007157) (lf 5682263785514463297550) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 878300893584719896) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 1144052852273938460) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 103363488743436) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889361469) (lf 990873288056373268) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8412526040113757855906) (lf 125357413204068) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 837768498280611892) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229124) (lf 129753110380576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249050817) (lf 8560181050895361425440) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 286725) (lf 17248821441) (lf 1044923081460154400) (lf 286725)) (node (lf 1368103) (lf 878300895061114926) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 954865387127341114) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 103365099356196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 3359031) (lf 990900775847329862) (lf 783713206178758790)) (node (lf 1482931) (lf 1035945575126450262) (lf 1482931) (lf 1482931)) (node (lf 46734814781461) (lf 9371900862525073948744) (lf 46734814781461) (lf 46734814781461)) (node (lf 1639378441399517284) (lf 130856648556636) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 12416393365) (lf 3440993) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232283) (lf 136350985551900) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869851) (lf 1112473779751305228) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 1026927927625547800) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 900814494077878302) (lf 1581121) (lf 1581121)) (node (lf 70925010329633) (lf 122055186694156) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658288700) (lf 8560136008302017871892) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3326221) (lf 999889283538616356) (lf 1597575)) (node (lf 57727649128485) (lf 1008913530995081268) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679499) (lf 963886880033259604) (lf 1679499) (lf 1679499)) (node (lf 9076870068535266394310) (lf 14898937898) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812111379) (lf 3408193) (lf 1062970465587003472) (lf 1812111379)) (node (lf 134702859460757) (lf 1117019164512288870) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416773) (lf 9298185957018279116896) (lf 16443416773) (lf 16443416773)) (node (lf 13503584176538450182222) (lf 7231790286609372577804) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 8043618172539877081226) (lf 3260781) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311931) (lf 1135006070465789980) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 882803943187972116) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298276040562678857908) (lf 990869989521489934) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528777241) (lf 117660831105052) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151800) (lf 9371846796239801221150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474209) (lf 122055320911886) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131228) (lf 8707854076080038838292) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3244315) (lf 130849266335786) (lf 11074117765)) (node (lf 10994736881380318601226) (lf 900827140743299136) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 15906480269) (lf 9371846805035894243374) (lf 15906480269) (lf 15906480269)) (node (lf 13282128667113555558440) (lf 108864268189756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 837756396002066460) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 10737836064) (lf 14967038103) (lf 14967038103)) (node (lf 17248936173) (lf 8117288045344570212364) (lf 17248936173) (lf 17248936173))) (node (node (lf 51131384602653) (lf 3539315) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 1008916274136809500) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520916) (lf 135802839924784) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712114409) (lf 1062927584633421838) (lf 16712114409) (lf 16712114409))) (node (node (lf 123158188531864) (lf 1008913529518686238) (lf 123158188531864) (lf 123158188531864)) (node (lf 11953940559313576148996) (lf 1144008874627416104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930430971941) (lf 127553281785876) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099734106302) (lf 999883785980215322) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122891) (lf 3522857) (lf 130849266335792) (lf 122891)) (node (lf 61026049810447) (lf 1026930679290298440) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966972559) (lf 9298113878533520130106) (lf 14966972559) (lf 14966972559)) (node (lf 1925227) (lf 13288210502) (lf 1925227) (lf 1925227))) (node (node (lf 14429642899) (lf 3490135) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 1008898681950502940) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 13289021510) (lf 15101239449) (lf 15101239449)) (node (lf 2007267) (lf 8707754992490189996044) (lf 2007267) (lf 2007267))) (node (node (lf 86441664369572614550765582) (lf 3539325) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 1035951066443415580) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162911) (lf 129754385449040) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816747) (lf 7305631310497920057364) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517413499043) (lf 1116999921246863400) (lf 99517413499043) (lf 99517413499043)) (node (lf 113812943986823) (lf 9298113868637915480104) (lf 113812943986823) (lf 113812943986823)) (node (lf 125909316706469) (lf 140747824168986) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002361) (lf 6936714450018637217824) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 286739) (lf 3260675) (lf 8191345248612301635616) (lf 286739)) (node (lf 11342766243) (lf 954870335063883822) (lf 11342766243) (lf 11342766243)) (node (lf 647235) (lf 1144016571477246010) (lf 647235) (lf 647235)) (node (lf 61029808365639) (lf 120957285662756) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7600842271574514024582) (lf 3506487) (lf 8191345269503022563398) (lf 7600842271574514024582)) (node (lf 1482805) (lf 1026943873429831776) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 9150611991234194735176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104127639781) (lf 130856782774366) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 32437673631771) (lf 3391845) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 954858784151683100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1112496869495832588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564533) (lf 7231817309306648477710) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140077751713934) (lf 1144021517937393688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862469153) (lf 1116987276192055326) (lf 70922862469153) (lf 70922862469153)) (node (lf 12987084341976450695248) (lf 140746884644876) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139105067180253) (lf 891794095449096212) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335443) (lf 3195157) (lf 120952453464106) (lf 1335443)) (node (lf 10920940896786378440740) (lf 1135014320561684532) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695883) (lf 1144030865128407124) (lf 1695883) (lf 1695883)) (node (lf 9076870067985174806694) (lf 17180917802) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3547567) (lf 1062971565098647632) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1135043458626453624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 12013633548) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040943847) (lf 9445399575458545303564) (lf 16040943847) (lf 16040943847))) (node (node (lf 51129505521691) (lf 3211631) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977629) (lf 954865381221548060) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 1112518860265586708) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 7305757407988951777294) (lf 974935) (lf 974935))) (node (node (lf 6509830169) (lf 126456924258332) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620096901280) (lf 9298122870339612098590) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7181475939) (lf 140747018862606) (lf 7181475939) (lf 7181475939)) (node (lf 9335178535360133824700) (lf 6936696432321592819738) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 891820483057057840) (lf 13221798021)) (node (lf 130303739076749) (lf 1008913531800387648) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 9150449850652492824628) (lf 7449747535) (lf 7449747535)) (node (lf 128108608659657) (lf 127555966140476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 954846693886673028) (lf 3178833) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1368215) (lf 1008893184392282140) (lf 1368215) (lf 1368215)) (node (lf 15101255893) (lf 16577232932) (lf 15101255893) (lf 15101255893)) (node (lf 140753462198504) (lf 882782497342357516) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 51131384569869) (lf 3424633) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 1135017065582231580) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826911) (lf 107764152664132) (lf 1826911) (lf 1826911)) (node (lf 16712016057) (lf 9445723835731228196878) (lf 16712016057) (lf 16712016057))) (node (node (lf 11208532131) (lf 1144021518340046878) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 8264979106917989695528) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 64328208785445) (lf 90170288537626) (lf 64328208785445) (lf 64328208785445)) (node (lf 2105473) (lf 882790194729222170) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171595) (lf 3260715) (lf 9445615774628938547260) (lf 1171595)) (node (lf 104465350049934) (lf 1144024264971190283) (lf 104465350049934) (lf 104465350049934)) (node (lf 1513262256791076936) (lf 8412724206189379584058) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8255299691) (lf 129755660517446) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253401) (lf 3195229) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1134999473395925020) (lf 12416622745) (lf 12416622745)) (node (lf 16711950537) (lf 974928) (lf 16711950537) (lf 16711950537)) (node (lf 2023651) (lf 999876089399083020) (lf 2023651) (lf 2023651))) (node (node (lf 122606352326811) (lf 3441023) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 1035953265466703900) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194702) (lf 78074720927756) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 738671708118220820) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905692598437) (lf 107214464712756) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 9298167911833444024360) (lf 127008023044231) (lf 127008023044231)) (node (lf 134705812644037) (lf 103364830920736) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249067257) (lf 990879885126139936) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 882795691481890852) (lf 1106053)) (node (lf 11745419427) (lf 1116999921649516590) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 1144019870012129344) (lf 745539) (lf 745539)) (node (lf 131407277777123) (lf 130852890460196) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288604687) (lf 3440955) (lf 9445723866517553774662) (lf 3288604687)) (node (lf 93091568025198314593337364) (lf 1135030260728823904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 9372081006510169096264) (lf 14295916741) (lf 14295916741)) (node (lf 16980484301) (lf 5682236762817187397644) (lf 16980484301) (lf 16980484301))) (node (node (lf 85232590957989897477251082) (lf 3408231) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221082) (lf 1116988373152940060) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853147) (lf 1112516660705427468) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 6936696425724523053070) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342749213) (lf 13087637532) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421857) (lf 7379535385880762466334) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321437) (lf 90169483231246) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719037) (lf 990873288056635412) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3375385) (lf 990899676335603754) (lf 1089541)) (node (lf 128105521160357) (lf 954865384912748602) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 1144031964640034902) (lf 1794187) (lf 1794187)) (node (lf 57731273498665) (lf 655408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 3260741) (lf 8781650099156684619868) (lf 29139004497941)) (node (lf 466967) (lf 94568200765464) (lf 466967) (lf 466967)) (node (lf 52232641470535) (lf 12013649934) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114718383) (lf 693631313797922828) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025421) (lf 3309935) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658630518499585720348) (lf 1135009369000722460) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 12839366271999406669852) (lf 135800424103968) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 8781532962685419290638) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954585) (lf 139651063988252) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 9372080983420424912926) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 9932455956) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726655) (lf 8117288053041151606810) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 1062957271447273520) (lf 4765048839)) (node (lf 129753983254668) (lf 1116999922857476160) (lf 129753983254668) (lf 129753983254668)) (node (lf 5302181903) (lf 9371846808334429126708) (lf 5302181903) (lf 5302181903)) (node (lf 16712016101) (lf 108864805060676) (lf 16712016101) (lf 16712016101))) (node (node (lf 954862087250813060) (lf 3293521) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 1144001175226662940) (lf 4362543157) (lf 4362543157)) (node (lf 15101255881) (lf 1466416) (lf 15101255881) (lf 15101255881)) (node (lf 17181802728) (lf 8117414146134136815628) (lf 17181802728) (lf 17181802728))) (node (node (lf 1302559) (lf 3539321) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730668) (lf 1117009263874179100) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 69825498701855) (lf 990900781685899334) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615723) (lf 7231817312605183361044) (lf 8389615723) (lf 8389615723))) (node (node (lf 55528894308389) (lf 878304193193394216) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 8265006128515753967656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678058756990325784612) (lf 107762474844186) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023808609) (lf 8560181047596826542106) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 94567463469188) (lf 3178801) (lf 8560181070686570725444) (lf 94567463469188)) (node (lf 1071961176664227982) (lf 1008922877850550356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 9371954898024021098554) (lf 14698586323) (lf 14698586323)) (node (lf 16846266603) (lf 14898937936) (lf 16846266603) (lf 16846266603))) (node (node (lf 1261038683667218452) (lf 3342685) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711688377) (lf 102266124582940) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 14899634270) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859795) (lf 1152998479011381260) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326799) (lf 107212584484888) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 1117019159478976540) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918370892693662) (lf 90169349013516) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889558109) (lf 990873288056324116) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 125906229502117) (lf 116561320181844) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9150620980841263448104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081079461) (lf 120957017227296) (lf 134706081079461) (lf 134706081079461)) (node (lf 17249050873) (lf 882793493264105504) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 882795692287361060) (lf 1597573)) (node (lf 15503515783) (lf 878307492533633076) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 1035937877001551944) (lf 1695949) (lf 1695949)) (node (lf 128108608413863) (lf 13153894442) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088333) (lf 3244349) (lf 8781713137456840015942) (lf 5436088333)) (node (lf 101716973625493) (lf 1035953271707844708) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 9298185950421209350228) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127393965) (lf 8117206980551277395980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 837756402512576650) (lf 3309929) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 864790088797028380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14698569883) (lf 135799216144398) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 882783596853936142) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362346527) (lf 107215269134364) (lf 4362346527) (lf 4362346527)) (node (lf 141300197728441) (lf 9150422816960100646942) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321377) (lf 107761669537806) (lf 15101321377) (lf 15101321377)) (node (lf 139104664527069) (lf 1071938082557263892) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 120952453726250) (lf 2483200005)) (node (lf 127555698237606) (lf 1026927929907249210) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906480325) (lf 1135043457082949752) (lf 15906480325) (lf 15906480325)) (node (lf 66527500738633) (lf 15838576688) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564857) (lf 9371846792941266337816) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248573974) (lf 16577101844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140203773452463) (lf 6936696424625011425292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537319477269) (lf 3391859) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187757) (lf 1116998268757737500) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053766869) (lf 107764152565802) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872528070710259515448) (lf 8707754993589701623822) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123156108132504) (lf 878304192522305566) (lf 123156108132504) (lf 123156108132504)) (node (lf 1613893) (lf 954857690277511208) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 108861583835156) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358887647) (lf 1071941381091835930) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 120952453726256) (lf 13355901063)) (node (lf 26941189349391) (lf 1144021520621748288) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966972615) (lf 8265096210403906191418) (lf 14966972615) (lf 14966972615)) (node (lf 16712016073) (lf 127556503011396) (lf 16712016073) (lf 16712016073))) (node (node (lf 5838725143) (lf 3539285) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 864783491727163420) (lf 4362543145) (lf 4362543145)) (node (lf 14430052505) (lf 16577429564) (lf 14430052505) (lf 14430052505)) (node (lf 811091) (lf 891789697402585100) (lf 811091) (lf 811091))) (node (node (lf 52228882915343) (lf 3391869) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 1026938369496236060) (lf 4362592315) (lf 4362592315)) (node (lf 105784551419033653416149022) (lf 1062958375723958342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 8559982885914686996500) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348927598900822020) (lf 963877533915988008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687948871) (lf 9298059825442386935848) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474425541) (lf 122056126218266) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889590849) (lf 1062934181703188506) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1171471) (lf 3424565) (lf 8707854102468317904964) (lf 1171471)) (node (lf 4362477609) (lf 1135023667417153620) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 9371846814931498893376) (lf 14698569875) (lf 14698569875)) (node (lf 68726792478821) (lf 17180917840) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10268893333) (lf 3293535) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405299277976) (lf 117659287601180) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253129368) (lf 15839158380) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389599349) (lf 666610813397794830) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 878307490654584856) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 774711505487986718) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329693) (lf 107761535320076) (lf 70925010329693) (lf 70925010329693)) (node (lf 68727329235005) (lf 1071938082557001748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8412490009117514285188) (lf 126456924831846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 864790096044884020) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 130852622024736) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224555201) (lf 8707755003485306273824) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171569856) (lf 1062937480238071840) (lf 548869)) (node (lf 3154452519) (lf 878304193596047406) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 1008908582655885370) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 107763145932836) (lf 1892455) (lf 1892455))) (node (node (lf 927828394254614662) (lf 3408183) (lf 1044943972181082182) (lf 927828394254614662)) (node (lf 1532083) (lf 1117010368419266646) (lf 1532083) (lf 1532083)) (node (lf 64327672045637) (lf 9371909869724328706120) (lf 64327672045637) (lf 64327672045637)) (node (lf 200119438647396) (lf 140752253354076) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 12416458905) (lf 3490145) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 138550008840220) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087579) (lf 1112477078286237708) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 5903651735997144842254) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 1035935126880305176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221944865) (lf 954857689606422558) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010313297) (lf 127552744914956) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852565098911132447113276) (lf 882786896194338836) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204363) (lf 3162383) (lf 1071946878650286116) (lf 1204363)) (node (lf 57728185999397) (lf 1026927929504596020) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695939) (lf 1008922876307046484) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266394278) (lf 15570108458) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3440961) (lf 1071977664975962192) (lf 10134659219)) (node (lf 134702322458773) (lf 1135033563021803622) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295802005) (lf 9298276029010826690656) (lf 14295802005) (lf 14295802005)) (node (lf 13503516619794991923246) (lf 666609716033650700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143888236565) (lf 3309933) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504349) (lf 1144013269854748700) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 1112496870032703508) (lf 68725718605909) (lf 68725718605909)) (node (lf 991351) (lf 999877188910448654) (lf 991351) (lf 991351))) (node (node (lf 4362346525) (lf 123158389325852) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933595545760) (lf 8265096195010743402526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17248821409) (lf 127552879132686) (lf 17248821409) (lf 17248821409)) (node (lf 9445872513900345131196) (lf 9445723839029763080212) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 1153049056546455594) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 954870336271843392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 7379535397975390371892) (lf 1695823) (lf 1695823)) (node (lf 13282196222757367775272) (lf 12617121852) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 99516071190661) (lf 3260747) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564839) (lf 900806791724777500) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 12013797408) (lf 14430036119) (lf 14430036119)) (node (lf 17248936169) (lf 882782497342308364) (lf 17248936169) (lf 17248936169))) (node (node (lf 33537050976269) (lf 3252619) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138605) (lf 1026930672914726940) (lf 106115557138605) (lf 106115557138605)) (node (lf 1135030266232520908) (lf 16576544816) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16712114361) (lf 1071934784022380558) (lf 16712114361) (lf 16712114361))) (node (node (lf 1335331) (lf 1026927928028200990) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 7379481348182792060968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731139018789) (lf 129752305074196) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099733975230) (lf 1071941381091885082) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 221195) (lf 3162411) (lf 1071978764487606320) (lf 221195)) (node (lf 91276186993368266130636814) (lf 1035937878545055816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040714383) (lf 9371900854828492554298) (lf 16040714383) (lf 16040714383)) (node (lf 7449976939) (lf 120959567364166) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 3539287) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 1026913080728420380) (lf 8120639513) (lf 8120639513)) (node (lf 16711852233) (lf 16577511494) (lf 16711852233) (lf 16711852233)) (node (lf 2007251) (lf 8781541968785162420236) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615255) (lf 3359103) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 1117015860944044060) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 135805524607056) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 720657309608706068) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 1135014319756378152) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 8412724196293774934056) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081112293) (lf 90170691190816) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249067261) (lf 87966299275296) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 90163175047204) (lf 548883)) (node (lf 11745435815) (lf 1008913530592428078) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 900825490133680192) (lf 745551) (lf 745551)) (node (lf 108203214782563847118798886) (lf 122056797306916) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214715405) (lf 3522871) (lf 8560280150977884684358) (lf 2214715405)) (node (lf 31339638464533) (lf 1035951072684589152) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 9371972920119112007752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980484325) (lf 140752387571806) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 963865983540641820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967087323) (lf 135799081926668) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 693632413309550606) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 107212987154460) (lf 1318945) (lf 1318945)) (node (lf 96716463925156082222497824) (lf 1135001674701570078) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 12987084341976450695200) (lf 81373390077966) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 8117459186528457113620) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597587) (lf 3227925) (lf 122052099309610) (lf 1597587)) (node (lf 10920940896786848227366) (lf 1144021519816441908) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794243) (lf 1008923975818674262) (lf 1794243) (lf 1794243)) (node (lf 1908841) (lf 12616958000) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3178821) (lf 1153049056546455632) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1144050654123114616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 9396215820) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718439) (lf 5903651734897633214476) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944730714125) (lf 3244399) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311925) (lf 1008908577555300380) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 1112496870435356698) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 8117414147233648443406) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293657) (lf 136348770959388) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 9298167906335885885470) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 84672327663636) (lf 15504023779) (lf 15504023779)) (node (lf 9445872510601273245884) (lf 7231844337501482516506) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 882795696851353733) (lf 3359007) (lf 107757508788272) (lf 882795696851353733)) (node (lf 130304812884109) (lf 1026927930309902400) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 9298023803242437673012) (lf 5436465167) (lf 5436465167)) (node (lf 16712016103) (lf 129754989428796) (lf 16712016103) (lf 16712016103))) (node (node (lf 954862087250813074) (lf 3211601) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2023591) (lf 1026907583170199580) (lf 2023591) (lf 2023591)) (node (lf 14430150857) (lf 1466410) (lf 14430150857) (lf 14430150857)) (node (lf 15973843176) (lf 891789696731316236) (lf 15973843176) (lf 15973843176))) (node (node (lf 85835946946058649289785356) (lf 3449251) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 864795044787683500) (lf 1144024264971190300) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825498701915) (lf 135802840023108) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445854497302812360888) (lf 5903651739295679725588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235063971) (lf 107213927809064) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 9297996775047603634216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280644) (lf 10335109146) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841401) (lf 8117450182627737239578) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1269899) (lf 3309867) (lf 8191246184813662093372) (lf 1269899)) (node (lf 130854635823270) (lf 1144024264971190339) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839167571) (lf 8486511182484352008250) (lf 5839167571) (lf 5839167571)) (node (lf 7449960491) (lf 130855172161606) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330428900450345598996) (lf 3244381) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 1144006672784883740) (lf 16711622837) (lf 16711622837)) (node (lf 15101141145) (lf 2023504) (lf 15101141145) (lf 15101141145)) (node (lf 2056419) (lf 1044912086343876620) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 3506559) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 1117018059967332380) (lf 8523341855) (lf 8523341855)) (node (lf 8265145767599913156766) (lf 81373255860236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 8117306064141126238228) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 99517145063557) (lf 107214867365946) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489772093634) (lf 9371954888128416448552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134705812644005) (lf 107762877497376) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358969537) (lf 1044923081459892256) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 90165322580004) (lf 1138821)) (node (lf 15503515811) (lf 1135014320159031342) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 963880282963492936) (lf 876611) (lf 876611)) (node (lf 128108608643271) (lf 140748495257636) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436088335) (lf 3506491) (lf 8560289158177139441734) (lf 5436088335)) (node (lf 93091568007182266614972436) (lf 1135030264486920288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916693) (lf 8412724220483030745172) (lf 14295916693) (lf 14295916693)) (node (lf 16980484269) (lf 7231763265011608305676) (lf 16980484269) (lf 16980484269))) (node (node (lf 85232590957988797898440714) (lf 3424615) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004373065261234) (lf 1135002771930857500) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070931) (lf 135799215882254) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 720654011073822734) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793629) (lf 107214061027356) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744829) (lf 7822257243650597011486) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345490653) (lf 9529802766) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224653533) (lf 999880487445594132) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1071964470836232234) (lf 1409392645)) (node (lf 101166412513444) (lf 954870335869190202) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925259) (lf 1117015864433901664) (lf 1925259) (lf 1925259)) (node (lf 66527500755017) (lf 14764703792) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190542357) (lf 3293509) (lf 46731190542357) (lf 46731190542357)) (node (lf 319511) (lf 1035911484024258584) (lf 319511) (lf 319511)) (node (lf 52232641372183) (lf 9530433550) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773485287) (lf 8117261023746805940236) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129237069837) (lf 3342703) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900736126696767516) (lf 1144016568389681180) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 12839492374438441861148) (lf 1112496871106445348) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 891790796914212878) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 878294296917508126) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 810742502201393192) (lf 1630403) (lf 1630403)) (node (lf 15772442787) (lf 9932505108) (lf 15772442787) (lf 15772442787)) (node (lf 70927023595583) (lf 738675004505620506) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 1071964470836232240) (lf 10134610055)) (node (lf 129754989961356) (lf 1135012668542779456) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449862223) (lf 9298023806540972556346) (lf 7449862223) (lf 7449862223)) (node (lf 15638241481) (lf 13153992772) (lf 15638241481) (lf 15638241481))) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 94569274605596) (lf 3825639465) (lf 3825639465)) (node (lf 16711950551) (lf 974896) (lf 16711950551) (lf 16711950551)) (node (lf 958563) (lf 882782498147827724) (lf 958563) (lf 958563))) (node (node (lf 52229017165851) (lf 3187075) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135011022429913260) (lf 1135023662652096540) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451415) (lf 1112510067527876678) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389615675) (lf 7305604288900155785236) (lf 8389615675) (lf 8389615675))) (node (node (lf 10773132748219717271556) (lf 878307491728326696) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 8412616109902717845544) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 108861986488346) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 70927023808577) (lf 990876586591518746) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 112159649513604) (lf 3309873) (lf 8707755023276515573828) (lf 112159649513604)) (node (lf 35737416622121) (lf 1026937276360065108) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 9298276008120105762874) (lf 14295916691) (lf 14295916691)) (node (lf 16040943843) (lf 15570108496) (lf 16040943843) (lf 16040943843))) (node (node (lf 1261038684137005078) (lf 3162463) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416524441) (lf 105564659515420) (lf 12416524441) (lf 12416524441)) (node (lf 1008923978503880856) (lf 16577708126) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1728691) (lf 8191345237617185357836) (lf 1728691) (lf 1728691))) (node (node (lf 122608365609119) (lf 878294296514854936) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 1135043453861691420) (lf 17114341567) (lf 17114341567)) (node (lf 9371950412022486253726) (lf 9395585036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492573) (lf 882786895388868628) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125906229436549) (lf 117660831809622) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 9298194933431208296488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 122056528871456) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751809) (lf 8117450185926272122912) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 8117450188125295378468) (lf 1138823)) (node (lf 8486285992611741450374) (lf 900827139937992756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 1117002670294368328) (lf 1679555) (lf 1679555)) (node (lf 131407143526599) (lf 13288128554) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219405) (lf 3277117) (lf 9445795924111591833670) (lf 5436219405)) (node (lf 134702591025317) (lf 1117018065000661092) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804037) (lf 9298276022413756923988) (lf 14832804037) (lf 14832804037)) (node (lf 9298226494919463764140) (lf 5682263784414951669772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981871590588432522) (lf 3178861) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1548349) (lf 900818886352863260) (lf 1548349) (lf 1548349)) (node (lf 16846119067) (lf 1112477078823108628) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 78070694625294) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509830175) (lf 109960491499548) (lf 6509830175) (lf 6509830175)) (node (lf 141300197728417) (lf 9297996769550045495326) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345490593) (lf 108861181181966) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664527037) (lf 1153002877057892372) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 122052099571754) (lf 4630683653)) (node (lf 127555698237604) (lf 1116999922454822970) (lf 127555698237604) (lf 127555698237604)) (node (lf 13758931085) (lf 1144050656337707128) (lf 13758931085) (lf 13758931085)) (node (lf 66527500738601) (lf 15972810800) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980732527781374738436) (lf 3227975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515687) (lf 756691601501437980) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 10335182874) (lf 14967038163) (lf 14967038163)) (node (lf 140203773255855) (lf 7231844329804901122060) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129505521685) (lf 3424627) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472891) (lf 1135012667535654940) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218709) (lf 12013142058) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872496543863466164280) (lf 990869989521752078) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1008911880453079192) (lf 878307491057238046) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 963864889532268584) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520133) (lf 9932767252) (lf 59930162520133) (lf 59930162520133)) (node (lf 140204578824415) (lf 882790193923751962) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 122052099571760) (lf 13356032135)) (node (lf 61026184060971) (lf 954873085252239432) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040714439) (lf 8412670162993851039802) (lf 16040714439) (lf 16040714439)) (node (lf 16712016041) (lf 129755526299716) (lf 16712016041) (lf 16712016041))) (node (node (lf 10671562903) (lf 3359063) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 900812289282998300) (lf 4362543129) (lf 4362543129)) (node (lf 16711868569) (lf 13154803780) (lf 16711868569) (lf 16711868569)) (node (lf 111830139851395718072385586) (lf 8117459182130410602508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030431771) (lf 3416479) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362592303) (lf 1117010363385823260) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424664121374) (lf 1112518863621029958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 8707556838504631844884) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927599102173188) (lf 1008913530189774888) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98531217821735768226848834) (lf 9371846801737359360040) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108474425509) (lf 127553684439066) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889394241) (lf 1071941381092147226) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 3154370575) (lf 3473717) (lf 8560289157077627813956) (lf 3154370575)) (node (lf 1369129474381430824) (lf 1144030866671910996) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8043744303020015894674) (lf 9150593972437638709312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1639378441399517284) (lf 122060555403356) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10805780631) (lf 3318163) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 123156845821980) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 16577822828) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8121131109) (lf 6936642382528994508814) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 900827138058944536) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 6862945487022662680606) (lf 12819226783) (lf 12819226783)) (node (lf 53332690051105) (lf 108861046964236) (lf 53332690051105) (lf 53332690051105)) (node (lf 68726792364093) (lf 7231970434992514236436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526037914533249156) (lf 136352529481848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 1135006073687605300) (lf 57729796874311) (lf 57729796874311)) (node (lf 8707908163813707907236) (lf 140748226822176) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249018081) (lf 8781541979780278698016) (lf 17249018081) (lf 17249018081)))))))
set_option maxRecDepth 524288 in
private def p35234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36f408080cca42f1c6c3d3521581521eba909c0a90a36047a908c4110d064262907c44300da01da906c7350e6215b2905c6990d2a0d62423c933108d482614f81fea40f1ef42b9478b8f161e5437c52058206129c054804b0199480e34191ef11e548061cc83a105a147fe1458289006547f68688682a3f723fc4938682a3f3186420283f290ef23fc43b51f782ea15ba8fac04b087612b41e751f382de05cc16851f1841242e28f7c8ff124d15d602683d28ae315d42148570a2a710ac219856e95571cc41be91528f8f1cc43e34a91868a1d8c3d34a5785f208f218ac2870629294e5298a5715562a428f6c5a30a8d47ae037806d23d30b0415e818ca31b16642a348cb9196106a825c8b1119d235e41288a311ad0c561bd8314a05f412c7e28303205d259e8c689669243256449051e78e2a46a28f2c3770fe60eaa186c283021a0c328f1c283061947864b4896694a7295c52951df8e5e0be43a751dd8a0e057408951db85920eaa8ecc0a5022522c64ac88b0a3af044c8ead0d51035474e41288a31171474647b8957119922ae45588ad12c921f64a7887ca39f02e414a489192d222428e6ce571afa024c6ce51cb826e3d528e4c6530425416e09b8dcaa0a7418482d83fb20a5471e175823c8427084c31451b586e646d28e2c3a7059204228e1cf631d4a04a47aa45db8bb61be28e0c0dd08de12ea54aca950529450639782f9228146fe39885630f8e0b2426551bd816a457e8af82948cb71cbc32d874ea35746ac1d551bb8e5e45028dcc2bd058e08f2166c2c1059a08f28dbc4930df146d6107826ca2e31c9c16d9170a367040c06551b187021ad413ac20f04e946be32f9160a34f128c2a151738e5e0be438891a6955f1c648b94a4b94962aba8d6c3a523570b1c11b51a98e5e0be48d3c65f0e9d469617891a386ee0e928d0c0c90a85467e393870121921cfc46fd18d11bd296e1af838e9497292c52d519d8262051c8c5c14b1d6d220e1be918a902f205c441429585020a528cdc95f11b13b067608ebf07f63b0a8ccc149025e376a8cbc20722f546568c080f4a327009c00b80caa3230a141a482e90e3a0ab28c7c62f0da5221615c873f110a46364b48948a2f70b94393917a90c324e4430518b80de462614387690639461e0c780f6a30b0ba40ff4a998d2e1eaa52dca5b0fc22a624a6c94f1299460e03f8d92a30320544a942b1850a0ac2525c7d50fae292a8bfc6b504e145961439164a2fb1d743d3517b845e1cfc8bcc861127225428bbc28505d20ab28bac69303fd45ce34787a6a2e31cfc1498a9590f6252a52bca57152a1f745254a578fb61f8452b5137813a44da0c4c383030506160c282c9031145be0998eaea2db0ddc1d5516b89d2032a7a9cf53026e3e0a8b4c71d0f51459e2d785faa287450c07b4839929e20e28b2c3710629206615c8885103220d407b4919927224628b1c72f0e26455c15f874ea2c31cbc38b82ef0e9d457e8ac80f2a2bb257c41b493b903224ec36f515b886a10942a1515990f620da8abc5af0c51455631d83db1cd521ee4af887aa2a71da43e351519032221415c491392d2244a8a7c1d50c8238428a6c0b91b65452e6e28dbb22930ff46de514781e6436615c90d91069451610d86b10c55450e41c894f114d4506388874ea27f39941fe8e769e9f050c7a7513d8606391a379c6f305a144ee171822f01ee218449c883aa2731c8415751378126364a89ace351c660fec718483d826e04a47b44815902a20f2899ce0b07f6381a898c2870e621da437c42ab850a0aaa157c285055d415682a877720a144be3ab830b85060c2a555c7df155544ae12a834703fd449e036806b224e44bc04f912aa25f01b40358d99225b024c6bc512b813235b2894c3db1ca9449e036806b1b4244966c080911c69448e3348682a24325a446f511f8eba1f12139cd811afa0fec6bf427184e20b1c139511d8b46446e08181c4a22f445c05f5119839a087a88bc8b5106324cc41847af8a2a047a154c28505511eae3d786e30f55181614383148bff1ccc10b85b50c4d0eb62ff86e50c090ea61d682bd075144562568542a227011c03b51118e3e17ea887c2f7047944060359100923b130c1f8481190222472886c06b049a11140228078a217248c884c9471165441e178823d220b0b1c1d244bd8e5a12f2881c4432203010c03b50bf808e42fa439c2b910e6253c44443f3876e0fca87fc06b008e10fc03c4aaf955e2a443ec8a52847f0bc417b81c2847708ec15f823ea1fb01b404450fb80d2090a87cc95710cd43de2e18680a1eb0ba41d350f38a6e43c641090ef926623c2876c3b10b9601041e2486f902221ba875c671087143a647f88b6a1cf01041d883c503ba439645b885b91fe216a434c95910d1434e8698868a1c7146c21c50e18cde097c12150df808208942e381daa1bb257c49e48bb92ae22ea86dc6690d0143664b48884a1af219c4ab881aa18f0e0c3ae90c6904f255c41350d592ae2102869c9591051434649388ff1045433e40f8859928e2162866c5c50d01432e29587070f09241e4848906a19311bc25c50c78e62159c3f487c6a18b1ccc10982d0a1870df43b48318a183119c04650bf887e0f4235ec7310d7a42f610d862ca177084c3134ca38e561cb465150b98b56183a85bc1e103d600ca39cc7270e71) (ReplayFast.packedGroup 6 0x11247fa82fb08aa11246f988b301363a6a459c2fb089237cc76182fb089202bc6f98411116605540be8ab50efe3b2255ac09b1dd522ce17d8449015e37cc1c382571166166c1d487ab18261de43bf90a890ab242442a48b38892114c6f98ef3088e3ce412b826b156a0e1c4594ab58282051477548b395ee2b0457f83a303360bcc55a40af85f611442248e750b2a02ba2cbc06b220502be17d845508a211242088597075222cc03584431dea3d047a28f171e92143c1c387790d062494499889f015e04ac09e85470a863c3c781871b01521e9c3b18122815f114422484551e82143c2298f471a363474221806b088e0cdc17f8f9b015e3c3a7cdc44908aa3c7e1818f1e9deb11442248ef51ce902be59f899d0246150c21c80af0e363b9277acef51e7b112473c4ef58a1e22cc221806b08a6112422384111e7a3e6c341891f124a255c4998841113e3bd40aa817d1fba440c84c4fdd870e01ac22483372206425277ac06b0ae63f740438ef51cf53f76035808a9f3711243bc8e7c9e7b22cc03584530892111c208900b20121de4341891f12ae210479e815502fa3ecc88190909e7b143c221806b0ae6022c0438ef58d7641ba459c4550892421480184490a1e37cc4598ec381363bc2459c449082222cc0aa817d1d861de4764c683123e255c4208ec89d87026c77a48b3888e3ce42b986b52089165e17d845308aa11442248447116642b47a290b1200e48641c3815502fa3f74095809b1de2110c91385971f361dc48ec884112ae410c44d923c91670bec229845508a21124223841111661a0c48f892512ae24cc420889f1d8601ac22190931a3a346c7a08f471e2e143c90c838702aa489c781813d23b20cdc78782ff0246151c01780af0f263cf2849d0930892114473a509388221a0c4928933113e247c4ab884108a611242239093070e39ec90c815502fa489c84c8337212b42546ec5099825604f47ac5095a3b20c0c7b9509388a611242239009243205540be8fb3244e42467b3813123b13b0e17d8455089242147619002a10b11442248ff49d870bec20888b30d06411448f895710821124223921902aa05f47618ec98826103c04d8eb5025604541818ec89d873b0c7d9813524654116229844921093bce04d8ef291670bec22a845108921dc44598443208a3d04846c50f0a8d4116459877105f611442248e750886114c22484470b2e39ea773d21d208922ce3b882fb08a611542288449116642347a08e9b1e8e3c5c28781410a821b1c24f8f431dce3cc2846c2fb11661dc4229845108923fd42238597210b421477945978b2e05f490c48b388aa112445990039d36026c78b48b388a211244598ff59dda026c80148b38876114c224844708261044207840d1fea3b0c7798ed7243205540be86c71d6a3bbc09583fd0b8643dc48f892312ae251c42088b30226000c1e24ff58876114c2248447210a48640be86c701363fd47d99005026a3b9a842c09b20110bee17d8e44a0df009421c4ffd8a6a3cee47688ce8b2f01b490c81810b2d3b8621d8ee0905b25644164ee1876a3b842a04ee78826104401d90f721a201ca770c4ab09323cf2417c947105d357e4a689049abb21046abc957115d355687b85c3124e43a41e048e3929e238a17dc2fb1cc911a6221806b20dd0bee7708469088e113c226844b1e763b9c84682fb01423ff217dd08500d61dc40ba808b010e016402b8d550efe357c6ae909d05f6427a6aac1751aaa355c849909505f74804135859f0f7a201c0e182fb05a14236846877f21313ff67fe877f1ff13cee225844f1dc201ac2348771088648a48ae8f3b20df41bc9074f3d9dca10e22cbc50f0b2e1ef42a0856d0e6a11cc26884a1100e0e8c15d8ee508720eec37c86050edd3b9633c86770df13b862348ee11dca027c79e508982ea481a842c7790ef6424279ed0890efe421279cc06d01153b9e79e877f1e713b96772877f1dbd3b86234922b1dce45f4770518da43a0c0c4368847022945f63b8915d8a1e4632773cee71dc339942258ee09dcf48ac7328ee7013e3b92773c44f1dce027c74c4ee788d21de42268421088e05d404f8ee9240e3b9a46cd15d11b13cde287921922fa15ca76ecedd01223cda922c02f0871481e2cf9206a4871f0c2b9511588764452920c763062d48fe1dd86f8a47b0c0c19b5211a42201da91dd21d245a1a0a91cc107038511a62348e64a46f15f429b5235895a0332121c243000a01ca919c413081e247c493895711fe21044118113000601ca90ec41308224872918c38104dd48be90081c2a45b43e448f522b9be2026c6bf52118842047a8ecc413081e4762837c07b008a094a81cc925066e3f4e499889e904b228c4124469889e11a46cf4f91893e150a234c46902aa112c914817502d241bc9088fd3123e255c4208f911dc3027c7704f9180da104c2079039022a04e4098908d22063e4281cc303207148a60508df0a44f143c2218597234d4896433895710e923b64ac88eca4471cd40e184df020e201c16886e90f594886036920f002a021a90fc92521de14da90ec3030489486e2878572a433143c3de85970ae511a6226844f082239b43418925126623c4234809f014237c46cf8447081e01b4043808b0042005402c80571afe39bc6728e4519ce483c1358e6705a214cc29b814b0902)) (q (ReplayFast.packedGroup 6 0x202e4a3880a917f251c45f488b92ae222a404c957101123de4ab892a91d3255c47b46df928a1b7a464c9430dbd231e49f86de918b250436f450d91d2143220dc8c70835230e462841a9183230c20d488d9192106a445c8c108350ae644682b89113222c15c488791120ae2406c8870571004e40680129027204c009480f901e004a405c80b002520264048012a12301dc210811e84271ccc10950898e66472232dc731223d0be617c865a8aeb0ed42ba50858e664512325c64b22c542063999156a0df1fcc8d247af80de1eba090c06f02410476037811c824701bc091412580de04921fbc3b707ed0fbe1db83ee810b01b4042506d80da4302046c06d01190c76143831c86370a1c18d47cb8e621f2a3e2c7310f89047e037811e88ff0ee423f407b80d601ea03ac06b00e91d3e397874e879f0ed41e747c98e621f22058c28b01610ab614282ac8c531ccc314506b8e6642f2316c7330c5918963998624a08b1ccc85d46278e66189a315c7330c550fd61db83f487e30edc1f845b9877616e21e6c3b507990f561da83d487a70ed41e943d1876a0f420e8c28903a1021e036808680f301ac03c407780d601da265c73509953f861da8fe08113119c0445043876a47d23fac7f522e5328e3938ca2a07f0ed485f50098d52157c803c93111f724cc47d500380c604bc05291d700e53fd616881011fcf0a740654fe1809a10ec25585f907a93f7e2d18d549fbb117c21c4efb8a263bea7c8c3b7080647d26aac43b1f2124d60368d5491ff107421485428bdb23fc49a45dd8bba17b437c4fd988760ed424f83d49f671ecc3544fad88ca143c2cc91f69f5301240fe4f9b80d6110c03b4f498cce1aa27a3c3c51e8b442c3404f4188763cfe03591129e7b1dfc29b4f1f85721b7c86e88869e2339d42288e648827104c207918c840708d416841fb8406006c0fd408980da016413480889e1f0ba417980ca82f305e41684efb8a221be277bc86f1091223e15c88ad111d3bb63a484fe908725644214ee79dce04e40a28fb29dcf40040958fd69acb01b428d817d1ac93b267648ebd1d6204b476a4ec99d9204a40a18fca9d933fcc09b8fac903b256440e41ed83da08ea761c3b908713ae61da804d07a13ad6835877720d93abe757813902963bea757cf0502623c42753c06f24253a6e14390c29acf293452e87d514a9103601f840f081a122429c83c311e323c449988b49acb3b0c08f4d579aae3bdc09c8eb89aaf04d40a68fe09aab05a490a47678ece1f1a493c77f0d0522ce7d484892101219e6ab8866908316ec0ff4319850e0dec18c446988d2050409581451d6d11a6234814d02723aba234cec5026a3ed2223c411081e1dfc74d4317850e0c6217dc287062d090e208840d1aa9022e17d84491c8e0bec22a844901163682057c1030379022e05782fb08a211241218447011605d40b48fd908d204e48504447815e090c17d84510892104c208840f011605540ba8169215a3f6423490a10efe1a0c48f8957108222cc08a408b815e090c03682fb08a61144224844708224884043808b0042005412d9211124e359c6b28e791bb248ec7104d67882242b48508fd9207e1dfc91d4d6580da022c135808700ae016475a8d651ace4294168877b1d4e0e848594eb580da021c02b80590ef21dfc6b18d6121524804036808b04d6021c02b80590b3e1ef484485710a32488a753c06d011609ac043805700b235946b390b305a2167c91c4917929e245a493c06d088e021c00a80212422022c12d9221082242c48538fdf0efe1a0c48f895710ce3b9a121c0af05f61144224824302ea39d2121c2fb015e3c3c03684510892090c4938ea7214205347764ea79d923bac09c814b1d6a484c7534ec9826a051c0a68ec8924f01b44938eed026a051c7ec92151f2d249e22385990a1e4864921889f838206f417983a48487111c05782fb08923c3c03684510826104478f8d811cea39e444f8e730efe1a0c48f89270116255c47f825b10ce208c1218e20913f111c03684130822486473e87790d062494493893311fe227c411833900e60a3401a8037010e36fc01091b29e3f02bc17d844908a20e141c48e751cfa167c0e04f0f88a6112473d4ab58b2a469a057c2fb015e2ad274dd21f0d052ad62248e46927b24f436f40af85f6114422480af1ce922ce181903e815f0bec79e88b3015e0bec22a8449156a3a6c6d04f03808602a40694e9b9d3611240be8f03025605147eb4f039d3605f47814e9b870e01ac22984550892111c208840f1e823a6c79f8f470efe1a0c4928933113e23c419b85370af2162c7a487bd0ae6146c78f8f0e9e8304ac09e81451d933f5c9098f949d37111c1c3806b08223c0c28d8e9b0d062494499889f066e0bfc7644f03870e11242088e9b0d062494499889f066e3bd67108ef38606376274dc4490efe39ca68dc02303f92ad605782fb08aa11242098411081e400478b877f0d06247c492895712662104433889f11e2346c0aa817d1f6604e455a81149a370bec22484551e2e02bc80088b300d6111c74d8d1b066e0bfc7f383031f66146c764c1251d8700840434e9b8272052c7d992131ecd346e17d844908a640241c4900b0f7a02bc8008447081e14dc2bc85730a3611247d984130822103c55a8117001a091c7f34ab586063f9a459c2fb08a2) (ReplayFast.packedGroup 6 0x14540915309820e03fc168530782da06f28fac46323e94c1620d90ef0a654c0e0b690bca60305a40de525f8a36497a97fc063039201cc405881ea5fb11940ba8086a5f7096c79c52f982da070224cc4990df14bde44588cc90270294282881290bb217449452f58f7a15c27ecc5f71fb14bce0e481daa5e311942b752ef8a0a2302976c59d0add4876052921ca5d705a43d7521f82ea487a974c5151fbd4b9e02085c721be43941e24f4787623d1a972c51b03154a3694684389d4f05f475352cd8e424b32971c0a705a14346868888ca447488c08b52e1894e10241e752c180824b0296fc66725aa4aa2963c0670cd2232c4258871258d4b7687281daa4b3114c92c52db82fe021a963d2c702254b6628c851725654b5e334868125ab47bc44652d388ca021a968c0410b960f1a967c6691115131e26383f0956b143c55a52cd83ea0aaa965c66911814ab625392aca59319a487d52c7801a43ea962c489246623c490a52c385b61cea960d23b21ca437a7a3c5c31e8d219e43383c4a57f130c95c862707ed4af62a385430e361d7c37c52bb880e400a35bc50f098616541fb86b70ad94ae61db840712394ade3b4837d0f8948ce01f9232a56b147c28e92b38bc217cc37c52b1a1de106a957c49f255b100c1e752ab88ae1a9a954c5cb25494a9e2ca8540a54b199c34045fd8e3217f2951c66921ed4a8622b888aa53f11fc37c529d85da0ab2931d26300e54a6e41988f4a533066c05f529784d209ac1685295903622ec411886f217e00244a0529382fe0604168529182aa021a90ac57f24294a3e0548122a51b048c3b582faa517028c00680d3051a0772944c1e700654a1e0e682d0a50b19bc87d528388ce021a940c05700b20b4285fc453217d05e60bd8178a4ff498421c527d88de12e4246919b11c149ee1be876905f549e60259277887a129c1e75275804607fa939c10501fa0b42935c3b724d549c602f82d0a4df12fc23f50e38ce201bc871526d841e09ba801c45f20053c7e2f4903e861318741374307860e0c2478f526b8ce23f721fac61d07e949a6065872301990c663b18318a4cf128c06752658b4a151a1efc4530c160f7a931d1d30789498633a86730df1497e0b6811ea4bb3bec37c86750871496e337888aa4b319bc46052578c7a2baa92ac5bb0789494e46088f8a4a30ed421e8438a49f130423f4eb9887a3ae2926c02d03f93ae62fb8eb89f533ea415640d589660f82067c0d50032033a925c5130a2a0c5a924c1070389491e3c686f88d1b05a404643cb887a17842f983cb1df615243468438a487147437c4ec38f3a1e3477d8ec30df149060b490bca47b118487e523b87fa48e21f1c00907c548e62e383c4a46712241e145e7809a17dc1ea45db8bce176a915c5af0c4d23162e8890f118948a6043805705a1489e25383d4a447211c20d521f88ca15ca90ec5071196212c0895219892a129437c52158a0614d2909c43d0be61a7c38d83d4a4231c6c3d45207890202fa8e0d1c123e147e602180d2a3ef172c0e48685245a43ea8fac7bd0ad93bb62d38eeca3e3029409981129187172c05283b100ce19a40e4841b1196230c423885d2212044c0ee80bb078d47b63b6831881cf038c0738032a3bb05ac091893923d9434e04090d321f54766221807aa3af169c0de51c98eee1a1a8e0cd5d21b9469e0e490fa8c3318641f751a5915e141444550e388c6438a8c6c03d03be03042dd848107a945f63bb8682a2e7130c1f7517190d20194334825d1182004487d48138cd2072440988caa2af455c87d516391d614d28abc87111953cfe21f8f3ea28b101c1f945df839e177a88fc1cd0065444e2828114a2070524874c03700e5438602583d48bf317942fc86f892b3146c4ac50dd89120f1a294c921118214a43414ff580923fd2868c5ed0d4d43262408534a1871414860c0a5022d42fe30583e2a17b02a408f50bb8876012c25683d4a173141c4af50b381f6040416850b188be0fc22efc5df0c2a16e2856c4671e71429e230805b0119428605480cca13f144428985e50df14276334909984ba091284ac66704c61aa2849c5990a1e118c2b950038c320fca79bc05b118d3596004808092e3118402d808692d3118c79b495f806e400a4aec70322e12566231920692af118c921494f8e5a47024a3c06723b9251639591f0907b04bc41e491d88ba2472120c0690481091e034824692871cac85c46118e561842309c72b0c25183e395860e87870ec41e1424580d209124a0c06921c10f1e1d883c687830ec41e043c587620f12187c283061d12e639684b8927f1cb4864473d8e4e1cf23a0c7270e811cee393873a8e7f1c9c39f44bb8e5a12ea3ddc7290f751ee639487b88233019c08c411180ce044208bc067022d0456033811487bf0ecc1ef43e387660f8a089c06702250a4e1408292852f0a0414b408180ca02021f0c3b307c101ce031807292730a1c920490988ca3592463c45f23f122b62319218913322b444c4865915a219241fc8ad107d228e4a788c6910f253c44348139146204a450c8a3114121c6451887090bb228c42e484b9146212a419c8a3106523064ac88c08a1b242428648e59212239246dc90911b52136484884c921f24e4487493d92be24f2499c95f12b924364af890c9127257c449484f92d2213a495c93312e1))) (q (q (ReplayFast.packedGroup 6 0x179e21e85e6a55f10ec95751ed88864c4208dc11b23d94b7696e83c4a88f130c27b54458a064a82911c067060619bc91153cb8af64dc447593caa23f02a408e4c91876e017c88f46bf898a15ba35dc6bb0d7e10e2455c75311563242a21c7570f093b26386829488d311a476442b58aa60ad2a20c0bb0a5a4eb2a1fc72301924a72a1ec6ff0c7e50ee172873aa873128c156541986d25062a1bc0db01ed450e4a6873c9917036416f9143191550d627580caa867036c079543190b6203aa17c709052950b617086fd064a1d5c1c888ab91561e0aa15c2e928531c7415553bd8e064ef2a13c75723c550961c087c8a8471d4c3dd4813807a204aa10d0f921aa09141208419001a045aa0fc73d0f0a24cc4a549ab8c7226aa91ac017004e48d2a0ec75b0f75506e175872103e20abaa0cc75b0aaa1eeaa0bc2ef0559505617787170555504e1a68548a823433c0eb540f8392439a8d1c2f50fde468a848c169212201dc010841d010d503626f897ca00f1aac803855aa817141418193eb1dee4cfaa04c2a326e9501e0e48940a80b1e8437c540380b600ca9ffc04527fd4bee282830327d6003497d540188621b029ffc24900f14dbe1db936e882b0e2420a533f8cde4cfa9fec1551e714fee230805b12e20fc40aa84b30ab94886232817524414f8e17682a8a1f719bc0e486a7126e43ea352c05b11aa4f8c2f684190d4945ce22e9172a7f304440cc8334a7ef10c401952f7a5ee11b268dc0151a354fd601185ff07e524de4388936a7e716bc31253f181da15e40e144158ef60cda007c415001e105c9f5830327df21249f6c86f048d4fae1818139022d4fa615181f8a7cf016c80153e58bea178c37c5009810e43f40aa825b20114f8e23088d5119a17b4474855f0ab60554259808d07ee096c30386aaa7c30b6c14b53df889a412e919904b26494f761418367111d4f6e1048610a7b307347fa46118b5618429ebc46700b6187c1f9524580de147c1899244918b199c33688c4a7ab19c4220932b0ece10e29e9c0670cd20c0c20d888d108e21bc08b800d26a94f46222824f00f54f3e282812d02254f360a2857f2797140c79e52fba1aa43e408a824102aa4bea9e4c03b07854e7e204849f273d4f1e22084330d1215229e2c0870386015c02c9200a7874c240e153c182d225c29dfc17512e12f6e1db84031239124616c8bda856b037449f40f98a561c1c24840f181f20ad407853bd85b61cf21fac05f07e949c602e9270a77710fc1e753b992aa1cfa9dbc50f08ba15b29dac04707a94ece11493b1a2f21cfa9d7c63d0e7d4eb6237848ca7574c6c14b4fdd876e3f729d4c05b08c20fc29d3c0dd24f9186622f8618a74b1cfc486894aa48b49140915275802a49d28e2c2f323894e8e21d83d4a74300b40ff539f88760f329cec7010e794e6e2b3939987061f229cbc44300f12ff639382e701b2221a5fdc5f9009a0f5257bcbfb17fa2bcc1908af697fb2fec191832717f947560528037022e47540394bfb95ea2fec1968c0097ff4e5c6098bff0642302a9cbd39718020ca45fe5397864a0cbc5fd52d780d24b5a9cac55324f94e0e06493829a3b36fc4af8dd89a03347468080991a1d3476048809f1a3947e6142828b23f14dee9bd8e56a7271e6c2a25391908e234a9c7c5c308020f129c6ced701323a5a872d0e503bd4e2e42d882300e54e261128dc4a68b1cd439784f8a25b4d14892d12d22494e1e30f83f6a70b1ccc39886c0a7071c8c1574d9d9b3a0264718538189423bea9bfc8170dbd240e8f08902a6fb014c22a8080a6f710041ff8e5498b30ccc1938c58a25b02648964f3181223cc29bcc03f07854b0e38192c2a6ef22444ad53758092032a971c049019e033414292e2a6e7132c1f384fea6e3199c226888aa6df016c48e536d826e141408952cb8a06112c460454b80d24b2a2a2c5450842152a9b5c51500ee151c00c931782464c5c08f5369803201da8fed1fd00e54d9e86180c1065214e29b2c77f0a7147c628291f0a6c723c429c53618b4e0e7c0e248f5909623d29afc303119621c4122535d903601ca9adc3c311e214d29acc445220147768ee811ea6af0a6c06553558cd2091a1bdc0150042145409187af00f2151c1bd834512714d4e104863504594d460fc81fd0caa45829a7c6ff0e714d36358934b8436189a8bdc64322f51b6606d82d901e620d441b912110f612e436c8294a693146c09051ff806647fc10a82d0a4ef03640cd80f68ebf1d7c3b084388f73012c201927686db0db43dc53478c62250a9a2cd6d1b32027c6d05343802a008c100534184d605cc79c533f84be091299ec50311191fa63ae87e90f494cee381873ea6731d6c8f153378e0e14c43c2523d80b648f299ac7530f714cce38382df065e473a998c7e707021ad432d4c918fa60d8c1c84c8d8d5e1f22645c36107212f6e05c80f297b3322c5ed8bd90c622f5a645cc8d0c7e18e46454c8d992218d4646532f889611b48e8855aa65b1d743e352378a0648da995c50f08c610e2994cefb0f1a15027ecc04d1fb14c9e2bd846ca64b161c23653238b464c7a990c7710a814c7e2a1854b0a021dc498ec88b123e1a0a8a9c42b22a615b41c187c4a637218443f53198246152498bc37b12714c560ba81c2a627143c97853118a2a150a987c4330a854c360218078a617) (ReplayFast.packedGroup 6 0x43bc4a0853b001a06b405f524da49a14ec47991ef22fa53e473e524d8af2162c2b987bd1cf902b628d82492692047c18880ad040649320eec51b0b2a51f4a6f927b0ae505e61de83b102f2077473291331cea37642e584511c423c0e28392d683bb38d41de83b11cca44cc73a804125a2172c22884812a1636fc781828d263239cc2818e2100d219a40e4888b10ae077298ccf0308861454a3f94132631542e24085cb0082122473984430a2a15243b88687123e248c87c88591c420724964827925e554268b18e20aa0f01147cd5505a406391aa7fc04529ef092403a54c5894651f498c41799c6a0ec40bc8e651be639d47108dd908a201a4334850729562234465916311d621bc425947d0492531473983bf0afe04b429a51639c8e022ca744179808a0ec40bc8e651be639d4710845100d219a47cd8e730a0651348b1888d119623ac6df886f10964f347238249054653142dd934282f339946f98e751c4201a433495052a0636fc082817927fe391ca7f94f71ce5541602295051b7e02a49ba829d02f201daa82ce210cd201a4a81ce751be601148b195019f3639caa6ed4dd0b421e243c991b723d953fe251931882f302a4022806d083e108401990bd039a05e2a7ec0670a0e4b7aa7dc26b030241b2a7cc7bd0b3615caa76c66929d94b7e1d892dea9ef513447593cca2c75134281857f027e12248b154f5a9ae0fec0bf54f3a6e22332a78c59529df110c2878542a7d309249f442038466080aa76d4ed29a505fe0bf80a11c65446622194688c37186c88c54d984be5362a76d22d234d53ae22b86670762382c6ec92a92956247a901d3cd0efe480aa74c12b27a5539e449880ca9cb1d2440354e381524dd2a70c2492925537e28a8120a9bb110c2d09380a957019ca5554db88c2016c1f9861d28c95366942922d2551535ea688ffaa9ab02846fd54d38b961a02a68c46107f2016c1f9861d27ce5192a67d2bd087151964b894652479533612d923ca94f48b44a0505384be1a9a7fdd4a708c244fc1de84011ff6028482954a7a94e532e89f840107f639aaa53d4a7298639dc7a794c11c6a072433490f710ba437aa53d4a72986360470594c9808a01d2a62c04528fa39cc281857f21ba36fc15194c5090252a4069815701464f3aa62c3c70a6600143b8935505fe0d5aa53c3f900b60fcc1f88971247a03a410d837f04de1ae4a628257294e530e20094c3298f028471d54a780da391ca538e75030e51dc73b83b11e9e5304a618e730b860514281857f088e4b5aa3bc44328ed5316a6284011b0e092470854c59b02092470547a1a702150c3d08efaa703151c9c08544a98737cc2008df8a98338842008e269e9f39e42008e90907b20f47a7813b02923ed27a7c83d1e9e3d6a944c1f72511493600c924ca97f0a141448200a97b43c403952db80ae4b6aa52d4a51ce515de398873502ea15daa5dc7330e6a016c1fb53c782d204827f9c441278e1a7a7b0cff3029a05247b04ff39fe6051c7b454b9826a051c6d75475807604d4181947500e552de28285031bb935769198d5d23e142d6226844b216952d622684491cdd3a3e2bd85871d1d474e91991d3220552ce6ff85871be93ffe22684491ffd05fe1fd8df081d7015c0bf84c5014e03f407552dd8b8e072496e54b18e660fda7fdc40107f63fea942c1c925094976220925ca42b050c90a54af889a11b2a56c44b2957141c44554a99b7e526c6ec54a787f239dc1fe936f1cc952967108e751cf64a86281866f2541528e28381570229528614582870245038e07180df26e9527e232817d010d1ebe0b487af293b0084043538b80764e2c86f549b8152012415180d2a487147c92154998842525e219869ea92b11940ba8f38a9270a640fd442b883a10ac34f54918e420aaaa47c6e30dde1802a46d48b07ed48a68f99228a9171cd407482d0a91342cc0dd548788821e8c8ae4fb388ae3ecaa42d0d70481520ea2688cca5bb010496e48ab8fa622aa97fc03925fd470601f91c0a8831c3ca204c8b8332322aa16c7dd28590dee221837aa3ab04bc8ea533d88964cf292cc06924b14afe22e92be8d6f117435b53eb8a0a4faa007c011001d4ebe37f93aea477010491d50dd807e43724aec28112b9519e2229466a83b0da4a0e53db8c6a4f6a9f0c70327c14e1e22f9386a72716949c952e180964b8299dc2db26754ce61b49338a683119c9a0526f8a2e49ba55ac44315694ab602592ac92b305b44ac50c38266430a4a2c63512893d167a283c4a90311940c08381011951fe221930ca8fb110c9ff542b869250aa9ddc04727754ed621f93b4a7070bb49c145df8cee177a17cc71305f151ee49686a8a8f319bc1234fa99f5207eaa3bc5151fb951d6411866f27d951ce28a8546a8e31dc42a4455d8a061572a37d0b3019524761db891ca6af42cc9ab546d8a1e16642a153e980924fa22bac5f10ae951ae28792a6a8d314542a452c5827e4b12a33c24f00f151961bf826ea8c717ac0fe5461929a2252a2fc11f0852021aa2ec45721a1516e0628032a8b3130c2038618a8af016c95d545580b64ae2a29c439247f0ee491f529180a24a420bdc019003a1ebc0bd928ca633110c0548515263242f2a28c24d0d3d513e02d8bdaa89b0ecc28184511115512e2b387c6a44f012c91353038a364c0aa24c5e9273d)) (q (ReplayFast.packedGroup 6 0xf142e18e7728ae0f0c24085bb1be60ec48b28e75254e36fca8a8e4724de480c6ec93191ce54a9e73c866900d2399487695031c1549be2839162a2cb39e4710866900d2515c1d881c71bb20cdc739858d0a0a4c72464c0031b011ade9e68e468b130ddc3e44339851a0a8c72383870efe051419c4497892e49ba223c4a31209000e056950f0006549c22385888a1b14344644589876237ac71f844d0cce162471c9165119a52ac6e89165119e22c48768e03124223b435b8e37279a53fc71746b7a1da380c2218515298a36dc9bc848128e21a0a2c4c667089a162471b850f0d6e541c70146b7888643b42e588b7221247bc468867f08da1dc42bc85468b1311341d8858908da233c46688b11bfe48cc6e88ea71b6d1a1609c92fa888f549c0018685088e380c87688b710de48f412d91a71c31111e6f584471c7238643348069008a0ec4a899164888f37ac70c805b076201b435b8e370b1225c40be8dd1025a53fc717844725311ade22186b68d0b000c6f595271c6611249538e0321da4424468952f21da4424468952b0b2a143c70c844321da22dc8f785cb0cd21a143b88546a54f37ac71992a7089254b2a97d1651c7154b6a83952b9c6e54a62c4846ca54f38643348069008a38cc22483b1119e152ca8992a71c71544e46792cb1f3638da953c501116238649538e37246614146db95131ba14a9e45889210cd2110c55a92a71b6d549e0018e3caa4b188c1fb54a382560c0ca51526f815649baa91d3dd11cd546e0e785b88d6f0edc35b52a180d24a82a85c4bf23e9000e0508dfb0006379c87685cb116e24ac6f440039bf60ec4a838df5000637f422686672a1648cc6d8951b08da15ec6fb94ff1bda1dfc341891f1bfe3a9c6e5551ba46636c433383b1119e23346ff8dcb1d4e37dc96580691bd1542e333844d116e22bc88485ed11a211b42bc857b1bee11946ff8dcb0a3605f479c94b3aa3615ca6ffc0672a15000e6fa8dfb0762119c6f480690cd237fc48f91ef21aa235499e8df729fe37b40018df928b2022c23686c72965000e3348f47249a000c12d93eb1e7205f46e54dff8cd24a8c8be8dff1bf154860228076a54f1a0c9bc8481254d37fe3638dfe92830e244a0551f924219a48be86c71c2d54763338682aa371ec412d86a8a54f143c3b892a68cfb106445888ed078219f42995519aa3207faa8ac04504925452a8cc02d01a5545e2dd83c08d6f1adc99555158546034c0168200aa2705f485e550faa1e35e2a88c91912a1543e0508d72922b24f448a8944a4ab49540ff550d925622da989c5c326254f3e33492a31e8e247c00190d5279d542e2829370aa1305546ae54f3a9e611b2a7ac66729a153c645b91ef0d0d53a633490db1e8a247c00290f9259148763338067243953762839222a9af0afc13754d18082531e2e58f44a98745e411654bb89de13a42a054a78a0e53a2a4ec60b20a548e6020923898070c0c601541381be0b428d3c669234d49362e18669249a00147a253138cce3d12954c50502724f4a94cc50529d14a2ea10891ea49b4a8c91692c8a2cb112c2c1846ca2670de413750538cde414a81cd4a725453fee01681f8920b0a8c06748ad8302228613590a6815b02b40bf8cef07f6339a0bfc461297502b60bf8ceb114205fc05688b521de22bc45b89051c6a39e44568ced9c16172c710892ba3de436a456ce7923de22b44958e21076233a6334806910de399473d8453267e222c17f8501198e376428283031ce651f47234cc788ca05f4a4e81249257388403483b12a0e5292456d0d51256388489f8e790cd237cc0ee8dd9198e39cc55a947d1b7e391c09380a5070e0c0c088894102aa22b473e4cc78a0a16340968685077e14e263fcab528fa16549898dbf1c8e055409380a5060604420eec66908ce05f428d81c703ba42f47398dbf0b1a04fc926492ba27e177c73c83b11247399473a8e2108a201a4334944d295639cc6ec94dd28fa39f472387790d052416a68817f015a22dc8f788a31cf123be70592a91cf5228e73b92a31c4122866c0817f87f605fca6894c28fc7531c6fc40ad815a33ac1ecccd50142331a056cffb29ae53d40568d8082f3097c35440ad9cf205e471a83bd1cca37cc056913325a21204a788e73091236fc02181c71bb214140338481077a44cc71085cb00820ec433494d9039239ec2c68685123e248c8f7888b10b20f64945880e8b1b1ddc3638e7c838f12040be851b217a36fc2448e730b2a47b2056ce651cf20ec40568dd9066e39cc28281c72a11142e333931c838f02b46ec812d03a60c7c12481c71b7e0a8c71085098c5e19a4579895d160a1d2473e838d22fa1ddc2c5892512561f8a0e3c045076200fc24490dd0b763884052812d0a0a019c33481c70a7214d43bb8e7d0d8e39ec229825f11164b1c4159298838f23ac47790ef111620bc1ec80c100260a340e38200866f37646768ce90a9a18bc1d885230b2a110c55a850f28fa36fc7238e21007e049c1c3866922c60c0c2858509128239f43a4858d078e12042a08771066e2284342458d8b9216fc451893d120a252c2c6934f18fe459463849418ef240e434140ad88ca05f428d90bd1b7e00fc0ee8e73091243742dd80ad1c8e1dfc4a08e2086730ce434188a1914224a24a0c13f0cd2493473d8683123e248c49290f9105e) (q (ReplayFast.packedGroup 6 0x38a292ad20f003201149758e131bc2019c2838e292407097c8b2c66f0392455a284ccff19fa119c9a08089261248a43a691631d0615ec28488cf08d914269a0846719fa33fc0449229108622c49198dc70086424403a8de122ca08d41758e13019e010428451659c520b0419b825307360a6c17e433799fe33f419b8ff522ca393a8c2d1451d221b3c67f8cfd08ce4d04044930924520b048b18e830396233c42188b1246648ec6e38e13008653fc8488ff51c9e38a46f0916581464faa8b1d20f23b2168c02281c50736094a35bc2f10d6d451622483b11d1605d4910859d25fa3a0c00a90391d2642446f080670a0a06f40818dc7246638a492d88aea07316740ba8cff19fa4d04044900ba61206f2788c25f0cde4342089c11308023c441fc900b29b6361a805c3bd04e53c461fc83bd04e64f9c6c348f98a9623e2779c069259d33a647f87ae98ff46140e149698c161912491c103120917263bf81390a6d121648785d0867311848a2430786062bd2089cd89022635d418394d08227362400083b10226360c2428d6f0b92016c6bf844912460ce46c249238002040c35fc1750b3a06f22e4d2fd1b0a112c19cc50303960ce44674485995a32c491988af221222ec46881cb1b0a11940ba859d25fa4b6c9df949500a201646bf844908da0f842c384b31b1a15c490083812785072e2259326822736246568cb100020ec42d18113126a040c0248447094635c447f8545019a033c03387710042029c15381cb1b0a112c283850b1b161214467846d0b02363488e8089240112161d883398a9635da0e5c1750a1e25a42b981bf290204663f5865a822736246568cb100020ec46b7803f0d7e361422581190042014402c805b1afe4bac6b880670a0e02940e593092682362c333937103ba106c45788cd117a211c9bc846d07c212042c085531b1a044c9c981311af5072e08c805900ae00042d18cad1962072c8f982d103864d041cc86d0839700046c48d6f007e1afc6c2811900424bac6b8850700ce016c6bf80570896168c1d881cb1b16199c98993711b0e22bc3a68235057a01440118015007e4de41e284810b7613e40ff84b309960ba41f086f1117a1f2c49086830da21dc440341cb9b0a112c6c483b108ce1ebc6b881cb115e52ac183c6691aed072e0118015007e36249c783c51b0e16ec11a81ff1a360a6412b4119800236246b7803f0d7e361422585a3076204646c586670396096c6bb8069060e12041e188b7115e44242f6937111a21aa42a7846c860f0c1c47f8086860f05a46b880670a0e0ce428541cb88960ec487e808502d235c4a5588af26f2120447f4119807e248c6c3844b195a32ac6578cb10762119c9a0808928ae43f43d78087245235dc6bf825b1ae2055416980690cd2141c05294ab083653a48ab854b115e211c2e485bf0012072c45e937902320f8424284b7060d248e9c788b723de4a8c6bb46bf8b4632b4658846502ea3eb428786bf0ae612cc2618d7f08924bf4a4a80150046014402c838107c20b4498488bd047e070c45882e924a92326a1f82ad0e3a151235bc1c509c2033a2c6c20f047102b61b983a4800750a40674001815a000c00088c88a1312041e1440d8712402a19cc7710a890cde15193e9005a4dd2121c66708a6222a0eec66708a623020e3c8050751000671a8df31cf2071c45b88af23de07741218e7b081a010400042438082382c01f80051cf2090c94c833883bb071c45b91ef1c6a39e419b81dd1cf6103622b84531cea3994a2a88a283bb104473c81dd1cea11447329457081907768f78df31cf20774676440d9e8e39da0eece7903a614247108dbf254639dca2b81dd01163764a3e81271ce616342064337838e22dc2f691ef115e39e471a83b1066e1adc7108e7b0cce39d4034825f2246222ca528fb30ee214042218e7d11df16842a346b7a3de23bc73d83b1262639dca2a8ce91c410cde0e388af116e47bc73c833719da0ce66778ceb076238849518e770bbe515c4914337838e22dc43791ef115e39e46f98ced117643541d88e2100d219a4951888b1cee515c0ee8e651bb21414739947d18fe391c259830307c200249aa41c79c6a37cc73c90ed038e0cdc002803f048639ec22b84531cea3994a2a8e7720723882121cdbf0822382c73c8e210a1239d42288e6528ae39dc9518243123e120487c82470d6e39cc19c92032952391a35bd47d26323bcc72345099c16388473c8ab51d4e39cc6ec812d067239dca2b808b063e0924151850886731044022924d04864f3c19c825b09020554836802101a50cde73c83c50b8639dc19b8e7b08ae114c73a94551cc90cde73c83c50b8639dc8b194571e21071e73c90ed1c1601146f986b7078a0f0c8b285bb0b86120473d8e770cce071c73a83372a011ade87680019c424a6473a803f1b7e000470583b10cd24a9c7398503111623aca7f86b6a54f51f425193191c8e529c6ec5299807e36fc55a8ea71ce63764710812d0a0a00fc6df80011c160ec433492991116391c48f824905464a8c2848e76866f4b146df95152a09071e2408e7921da382c1d881c728aa376419b80671ce648cc2828dbf2a2a391c937c77f0a15458e73c90ed1c1638841e285c31cee515c1e184810b760ec40e38dd9066e39cc91985051b7e54548b151659cf243b47058e210cd2) (ReplayFast.packedGroup 6 0x5540ba8e471cea3884739850702724f4c04594cd082533fe20e854699a333448484cfb88ae52aa672c7b10b4e0e7ca724941a9ee391c82e8d631ac240f498482d10cd20c0c2858fe721523e54098894098ff350469f8c7e91f334ec69c8c7e91eb0c0c99f47bf822639e233ec46502ea023229ec1131b010c2633392332216249a11ac05900ae008c2ce81750bbe119c7d6850f097e15cc4ab87bf05a2080c37c85ef2411044e0008113046a23e41fd83f90612005400e80450086334497e867d0a7a33ec7348e6f1bae53f4704453d91f219f497e83fb07f20ec40368e931bc23d3c7368cfd19fe371c74580670a0e0ce430e861708c225c491e83f10c0e47cc0aa816f04b61304083874d21a2199429e8e830af6210635b88f523e114f622185a3270210e429e9372861323e41fd83f92122483c33e83091082339402d8cfb88c225c491e83f302e6086c1374cf98cce1a9a672c3b11cce39bc6eb94b70cce019c6ff92df123e38a2184c8f907f63d3c736805b12e248f419c8173061123e620083fb19f2119c1fc88f9002a011487e825b19ca53b470494571c213396a6094571c3d23e6848920f19ca33eca5b8e130896483c67d857b21220ec447c8dd700ce387c1d8866925ae4cf42e591ef1c53382449394ff1c8923e6a2b93fb11f2389a709ce6928ae3a2267dce8128ae399a672c089268205d49df859d19ce33948054cf99e9e515c7364cf5a46623c435b4cd1802a00640b4945e98ff02249a08467259d1afe87685cb23091ade2828489026614d2285c5a7245d1426259855c84930a7406742358002044c11a82491c7a19f471f86670a1200d402294c71c0514261d89091241e374471b8dff115e2334919846d039636dc2bc8e3902064c72124c4672682022471e8cd919aa4c2491491631c6e092400a8043010e36dc0aa81691aba3742124d341011238648488dd100ce335466c9309076219a435f8e39089615eca89846c846b142411a850b049119f6226844b296a4efc746450b8a16005401a8045239219a4a688f471c12384419bd23d066e5192285c3b12122483c420867d296e142c2258cf48a17142c2268e8c8cfb39fc73390b500b648f4a328f03066f086c19c4249876239b474993bf089a3a2c92a8e83039623349508e28846b142419b8467076208d400c8015006a011497e90fd04b64a9c2258249089602249a08467228a4c4a11ac509066e08d4208844b29a219f4a2b93bf247a096c92d467d811653dc7044235a41e4244284833701124d0423383b1046a19f494c8cf91cfd19f62848337241e08d4848854d277e31fa19bc0892682119c67e8cff1cda40e4914930928ae25c474582c122c63a440aa816908963a0c7148de10af6140c0e58d5d119e23346e38843116223a491c93fb1c260cdc14e86b68a13142433e844919a2006400a8035008a4bf467d91c900d219a4a6891451c1a520c0e551458886168c9759144a39338aca7a8e00a28b0ec40348669263e53442408dcd078652ac4574cfba54e3a3412f8e2499a311241d89091241e21042858cd10a0633d60e588cf119a152c7158dff1b9d33462248e851c46376c333825f00d2141ca55888d22ae077446685ed001222f423691451e91142e1d88e8d1bba389473f866704be019c2828dff22ae22bc466850b000a11b429583c2908305d42ce92fd292a01641378373038119f697d84670a1211241d88cfb046a005402292fd21fa096c95382498492140c0e588cf1162152c8768e00846b02249a084670762424411a88410af6140c0e588cf119a22c42a5923319a2333c6e78db524524c24a55924d0cf921067118ddb00d219a4a5688cd08da16043638e86846b42441d882351082389473f94b71c1e33362e592d6908302249a0846702ea167496d949504b609244208cd1199e380498490ed0b96070c45b920123de47247164841a9da547c6658ccd119e4c2423681c30b0e480470b42499c4653b4706423581124d042338841046a38946688ccf02ea16748054235a12202249a08467076201a4334824919ee33d4a5b922925ae222c11a85bb123e53844938e4a84930ec40ba859d292a096ca7485bb04924c9e39a87310ae10926848808926821afc0819309198252fc65d8505049204cc9e98cdaa63b05d40de531981124d04233828505d248a2420ccf119e639fc7119229261205d42ce92fd292a08d40e1802304b60ba442094e899f7119c28483d7263200540228cfb21f94c6697d80892682119c284844907ae0ec48488c7f25333c0c28181cb119e22c42a5923319a2333c7138db524524c242e183c1249b120487680cf053a3802781c3b11d02388c6ed85c31e0531fe98c8cf9292a31fc67dc25b253133e61d88e891c4a52dc2e192d698ff02249a0846702ea167496d8c7f19a2333c98481c324021b5263fd49504b64bf4011859d02ea02249a08467249a53a467d8cf90b7648a4984823f18fd4c6673f8e811c46525412d924ca5f702249a084670a12483c00a90fd04b64beca769313999e334496752fba41e0114044934108ce332c66692cfa4524c248b152a79c1e53b47125299877a102c1d6823b2532172ca768bd7044a389a94cce11249a380292dce89249a38928c2c77f29e145162a883e08a1311241d89145230a142474992551d06140c0e588cf24b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac066505ba0b6050c0948ddaa38352e46e9812f1b7104563d18cfe8223044408a800d0832091a8dbd2e50245357691988b521de20c42448d5d014a1adc0aa93f1017d46968ff821905a1461609a8072a28b0cbc58f4e8f880e4512208ce8f1cfe1604743440f881e104408bc117001a091a8b1c03b029a52f48b1517d907e03ca8b1c77b246d45162ce9446a27f10cc2a450f98152032a87bc7a308821a7a82dd05b1be93fce3d18ff28a4f0a2c2934941850a250285ac59b23e942a60e49354811f36840478df29ce339f41fd8e70a123148421c503da54205349ae503985ca4eca805c58108d93fd60b68cec818722d441880c29fcf1c8494e441b883643bc29c4fdb82ee15ba7d6d1a524653d3e3bb867e9e8f172c2e18e108007040c251800319fd3c0e0548ff49d2736fc8e98e729d23172ca7890ec9cdb051c03948d791ae01ca6a0c1c501be0702676c4c308ba15ba460c303026a50849ae48a3894246da341c2a329c5111e0978cfb26b908d67cc8fdb217242aa089c303284100060898e350226000403183b1046a016c2308e13277e25c491e8e791cea05a412d8dd91d22141c08184470cce115c67d88c1123e24b44514447a47a096c01d8683123e24a487c88251c4201cc8d38135026e382c72384471ce524e6244850326c9228e87b805b1cee0ce4a2a8607255639d2341ce7b28ae228a11ac113000200ec03183b11a8208d47098e651cf6199c49c891f10361a0c039877119da36fc0818cff1ce604dc8be8dd91cfa05a48eb4cff8b46128c2a24ceda20604bc7398dd90b461ebc28a8cfe9273114c33388f7048614046768e75288a33ec7398dd90b4605a43d78121083a151c0e08371067e24e2676c46502ea1674a599494846b00046a0811300c6119c7368235268202246778ceb261248a47058e65076233b471088b70cd243b496883f9227e12043a684ff0b4616747398e750a0611444464e8d8206168c2a281bf2856033a69fc515278d08d673684671a82044c00083b1046a4d040448e2119d633bc914829d0582399469f80211fe934fe08192fd010e43f473a815502d2096c2288dd90a0e4b1c09b80cf094639ca68ec1030946033211ace6d08ce00046a08113268202246778ceb1b7e48a498482c11d223474041850b1cfa08d43348e20846b0b047328ceb19de00ec69f83f9227e1d3411a8e7308e705243bb91fc846b00542d1823508e53476a4a8d1d1e7134fe010803b0762474c7a38e731cee4bac7468d3f1bb13a4697e80871a3b39d40aa81691a3a141c6ec4e8d99d633bc00a802125d608d46ec8e291ce939b600081131c2538a622894aa9c27026c6f94d41822639e269fc12f26b911ce27f847309f934ee0e492e692430eec0e780328a4f0a1406844138b364bd2089c0010762149c1fc840107f6044c7198e3d1c76016c23083f3123a515c3038e391c7e199c2098c7e88e711cc26549038f761a1e481858e8a53113467c45278002044c69d8e3d0a4e14a471f866700b600ec1d88f471c76515419c8e390c0e104e4b8923d02d2096c2098dd08a53515c71d803b271e442446888b9104a22dc8f785c31e8e1044343846c8a4f044c0008d3b1c7a38cc6a08e3b1a7e38fc33384490076018c1d88f450b96380c29393c9116e22bc45c910923de090c41288d10d061404039846d0ee214bc2bc8e370a8a151c251841d1b6e1ebc0978dd08a4f199c2248063090214a403991fd103620743b88243119e149c2368e370af21512294c48100c614a4467846d0af214b471b88ff0f5e374409a812f1c5e248c6db4529924214a43418e370ee235862d185449a7f4d0466a846719b202249149309089200ec69f93c921da12046b08e029a7f22e4884882511a201cc2368d3f0af206f40e28e3702ea0e847474d61a682336466a8467011248a43a69309089200ec6b080731036207445d88cf08da15e427c84b307c2014497e86c71c7216047204d619a7e38dc8e98137029a36dc6e8949b1c5d34fe2d18d3e9a83044c7198449000234ec71e803b0c5e170c9c788b7117244248f7882511a211b4367868799aa3364233934101124c2491485790d0e01cc2978e371a7f07143d7839b1ba204d47174d3b822631fc0004d398c0e1a9a63fc09d1bd5231633588c492830ba4168453d896213ea089c09f0001015e3a684fc8003044c71a80010a7a334408980571bb11efe28291c08827019c283945c80af1efc02b80010a7a044c20989409257016c49549419cf63884739866729b2097c705804529ee391c18181392516249a209ccd1241e48840228412925711841f988f9a47a086ca3244139cf653ac73a433780b60cda02bc0010a7a33440898dd91c6a044c0008e7901124d04233894100ae005497e808702aa104c23380010a7a015c00a90fd04b625040898e790b4623e463f85cb0cd247dc4958771116e151424092d080af000429e920f1282044c73c80892682119c69c80871e72015c12d8e0b1c4233bc6758e730cd247dc984850b0eee39f269cc0010a7a483c4a081131cf202249a0846702aa05d4209c4131c1639d46778ceb19da39cc02085cb0a0e48a498488b7078e47042408dbf0536033a4a0c113000214f473c80892682119c1d88045241e53dc723841312e2021c045802100ae2504282813927a63882209ce790762) (ReplayFast.packedGroup 6 0x2b2e5658ad516b615645b54ad58aaa154c5b04acb959a2b2c2a88ad4a71b0bb41b882ad0dc60bea74eced101323a72798d38d013e3cc2a5ec059010952e657f8b070a562beaa59c2ed0211516e94494908423031ca2d420d842208321b6c75b11224784185825f06d950c62598900a5e70724a1892f2a95b23440e554ab8d6a09ba91bc679087133b63bb923680af130c48e8ced02ee015aa36c48926b50fd6251946c80af0fd4938930900ad52a6434854b04be0044964533d83d251e2106c20d0065227619380b51d910cd60e48303278e0cd413c933d11394ede435848122124b42987c3b1254121ce01d814d24c5099e4398266a1d701b423390ea9abb04cc6ae41898132366a02ec5950a1e130c48e8ced276e01740c441df88464c3a0ecc1df000a0762a29ce0d1d02089471b54338dea1bbc290509185ce50ca2dbc1c922ad074601881d10dea1bbc2db9090a08f037c2b381869fc7394c7f18303208d4a360ea8e10a4ff181417d80a90a3e4a3286dc2c7057a08da42ed2f310ba436a7edc3b525b249fa747c4c308ba040c2ce8497080e4ae4747917309fa12a430b874d0df249c428c8fda8d131e34344879d28a5529e338846324a1529608b88caa94310a41e5549ba2c213faa45c37507493fd62ce851b1fe924068f889010ab9336e7728cdaa793029401f812f222e4f22836c26b20d94c36222824f2619520e9bb91e2a903081c13c822ea8f30baca1453e9841e4fa2a1cc2ef28714b0e327934ca25f0a1417582d098770d9c8974c358fda4fc2617cb8d187e15646184a958e062a549614b89971230bc5c5855918752e2661a8b890aa22e4261ac5530aaa30d2a3bce4d044a3812932c14302763e0a924c5a724913a3622092649c530ecc7144e13813e384a63fc09f18fd186e2518e8c846708cc30d547580de51daa16c35d285949661d99258a12b116c84a54718b3253ba678c5e319e14c6e17a931aa4cf1c3c933430b86d20c2a19cc05b067115de2328576a013115c804528d80de4a321e5c3b50795230e01f88c2a2af01a48ab500788ae401a352c4570d494af621992bc8ecb1d9421c54658a3605f423d545f8aa6392aa2ec46725ab02249a09228a4930e8492442438766090a2f4c0470bd133c60e7861f19e14a9633392d52549511e349903ea81f0e3472945fd8d1e17f26aec03f1ab9501637187c6a8070a1417591f2a7f70d643b1831ca1e705248799102a7f3024478053f18d6a0e043e253ef91e24b429f5c37306fe070a9f4c37f29154f9e17880aca1070efc841423fa3d208fa35cc39b038916ce35c821b0b654bc628f92f0a4cb1e5c93248ef8f2e23ba88ed11d051650ac67f53cfa76a43fc34d8548a72f093c9cb49278cce249a9e6c015255d4f1e181942111360cd29ddc2170b6a18a29dcc0d927ba4ee298dc8010caa1d3a989c293263608b2933c2d901720a5a48ac72b0b5624528d9d0491da602447954eb180920a8c1004d4d8122364267eced51d4604cc7584bf9978209e45fc4cf18ce616e266dc3b508764caa667d0fd06fe021a185c75b0615212e2fb804d03f911ee23194f881cb11ec07280b0822f212c438811687b30f646a64ccb86ee33061b8876e997712040604287a7760a1a624c42721f91bde02d846107e50a2e0819266850f32b4143809919a90a1e37b86e907b246cc1458cfd262612c49e8910d19be0a1c1428cbb196a333c6658cdb19e23344148848919820c0c6245313a7a2443414382852626333c6658cbb19b63304148830302622c6a145c04305154f0e21f9100a36746cc9ddc09f19a946ce79f8cac85170a1414591b2a7671e8c2a2538f850a0a2c02180ca851301b4144828b076e500a9bcc67108824caa2f4c43d0bd210141e85373923221fa9b8c6290d814c86026824b26414d9634d8602a3f312b48fc533d90b2075a990c289050a17dc1004f1f88123c7a436c48110d94c76220926a998f146c6634b29967e0ca459453138a2a528297dc03b00e651d440d800d21aa4faa7e8c1291fa14bd648f88eb0d0214d42dd848107a54bc60548313024540ce1819032a5cb0ec4a224627a5ca151a2d9c5b30c4d4b962668548a5c30e0c85352db827e3b62967c43d25c14b1e21f92e0a557012c253840907a54a9e2fb843d244d47b696588cf039547262e391c89fa712048f64fb1893e10249dd40c381860f0a464c2ed119119fe28d817d25e1179621d8fe1009a4e8c2dd85e50cfe3bec990492f88823ec246bc8d7295d21b621e84090bd20f3205ec291014a0c0c907886b10da20bc4238fd327f202f245fc303241d05ee221806d1f3614540bd481380d2204a114c2e504511a9e38e82b087c7199c22986a7125a24bc43488bf07c64b2294cd26121ed4a2e17f8d3ea4b721743405255826a493601c80729def3bdc860516580d24592480c84b120125a61ff8968a45f27b40ea89fa817b00f409e82910179483e0e49478a413141c0988303039219bc9f790c09a0b119496d4d039a0a340c16848678082219c94246ed8dda0742872d2390b8e43928fbc12f1f9547d60b481ba9ea73d4c09a814d1eb5475e3d1844128d213847d851c98522503a7d8c7a328e51e463c894049ecb0cfc09146f38de604ec0948f5696772cec5b487d316d51bce7d8812f1ec91bae37586f2869f0a8c1a7449b8936)) (q (ReplayFast.packedGroup 6 0x2c5447182b509be2c3a187c75705061c9c10382e52876252444891e122a2508c99a815902b63eac12f830e86db3ca4346950f29b62b541b68803038e50fc57d854515fe2c1c2958fc315ea0c0c81649678faa52ca401c803287e1a34a6d950f15f61c2ca66837506b62b045808b0512ce071c57f4967960e2c243e7855512cd0db6a1f8e2f1e5e2c1c57d8b0915ea2bc458287570f9e394c1b6895b21962fc2797c2ed0e2e0ab44008f0782060ea2580c2ed15e209e456b865f0479200e34682ed16021c8415681030d1a53341ba94db07523c1c4018e898e92137c2b88e889e0f0ea4a1f868d15f653341ba835b29b62d7c3e6896715822c242aa8bf1900a2bfa5afc7010e0e2dda4b3cb0716122c14a1189670e712d768bc8b4385ca081c11645838b06110c2cb8f2e95c70b949ce458385da160ca14910d29b1160e34694cd06ea543ca6d8ad50b060ea40dc818f287e0bb45718b2d15922d445868b5716b21f442aa94191c8225bc57d8279120e2b842c7859103d208e4330846b16852b8e1d481b905da040c9f182ad03a6011438b872100ea07a45ae8b1715c62c425aecb5f15c62ddc5768b710c7e2d725afcfd715ca2d9c5aec27904512b8e2958e870b631f6c3e88b788b073d0c06382ed0b0608dc0f480748b070a14a6682cb240216c47a180c71e521a341ba835b2a1e536c56a8ae3100a160ca8980768b070bb4a1f8f0726b2160c3a48b5c8b071f345f88acb09ba2b4c7d78b5916d62d7c2c14faf8e523fb45b38b2f16a22b345b18b11168a2b949a782e505060efc103894922a205640ad8fae9fdb15545648ac7159e0efc2c1c52b0b052b4e5b48ad30aaa2dea5f8ce4b1cfe3fb45bb8b3516f62dc45f8934e9fdb1dfc7454b5f96b22d3c1df8b7296bb39740008f1a95c70bb496680748b633d0ca66868d06ea543ca6d862f221e2004059943f0b6216ec7f78b4709de13747eb8acb15c62d545688b7716be1c2c92b4ae38dfe18fc5708abf15da495c57145b18c5e031c05982ed287e3c1c7f682a7221a16c45a4916716973fbc5a34b4996922d2a2d8c62f05da50fc78384ef09ba2b2c5ae92cd0bf6459c03c85b1083a1b043674b5d96de2b3c5a98b711fae2d7437e92578a564e9a7f6c62f287e0bb4a488fef16a62dc45738b4728a613bc7f6500595a201fc58a4fef9fde190492b4fef96de190c5734f4385da0a14a6682cb24020422797d52127c53ca6a66837515aa3cbc21081209e373ca478d80950132401278dcf4301423c6a78ace471c5e028478a4f299fde3ca404b9060a0f318bc3148bd88b073fdc2c19078a9671ce45f8c96728392d1e5f88b469fdb14ac7ebcb6716c618fc5724f2f95aa53341ba811d2a1e04842148021011a00645d7c07722591a3634681c78372071a346d4cd06ea2b54a1f868d07523f5c88f8baf08d21fec2a24c97992e14b42978c9c992f325c2988ca49e0f4ed496690fe9dcf073c37c4baf95aa53341ba8fd7223e1a341d4950f287e165c880841d1e721fec7978baf1e2a04e47738f0701323eaa5d7c19303522e9c2988bae9e5f3fb40c981a917362ebc1958f2f1c5d3fb67f6900101323c6278ace2f1c8e026478a4fd78d1a52ca77fd52f1d3b3a7477548c991924f8c9a4951317ea33f403c81e50066109c21785728d1b53341ba950f15aa040c46493e30d1a011403b841d08423ce40908eaf9dfe3c2c7978eaf1fae02647ca4f2f9e5e02647234fd79d5e04c404c8fd69e1738bc7bd81311f853bfea968eff013238bc0a581391ea13bfe7578eff02663c2aa96ce47029604e47ac468d91924ec408e8121004210a4346952caa5f54bc0488e2f028e3deaa97cf05028e3cbaa96d52d1c6e360c0488da2aa5b54b40a681491b7154b66b7814b1af554ae7178f7b028e3b42a93cddb1b0604d472455259c6e547e6d180991ce554566ec80991b21062671781891c8d544e20e84210ae5533617694ccaa1f0bb41b994cd874653344a0528384da4a0c13745b58b6a17fc203862caa0b06cc1ba81869d132b2c744550386e608644a04bf585da03145fa55018dce0ab25bac1b316e953f63ea8b7aa9f32d9c5b494f78f9e2daaa78c05f08be5492a77d327159633da9d8c8c919f947de0a081351f5d465e0e681fca317107c2178542a26f040c67ed18b19fa3d4c0a491f699fb462c67e4229840e08a417287012761023e89b808e9adb35b46c080971ae544fe211913ea0fb2c14578919715ad393e83e8eb51c9d41f63bd877920f92d0e5a18b4d0a562d12a75c80122c12dd61ba8b74a9d315c45658e4a96932d2431b864315d11b2e2f386cb079d2d2656f86391691539623f876f0df1538e1da94e18d1e17ea216c42d086e1b02a6dc73106ee2502315c3eb00c242b431551b786e61ccc10d894096eb46dc0c14b4b96962bac31d8b74a9b31fec3d554cd8dc2531e08182ac8d971b2c20e84230d81531631f8bbaa31753148c58e9f02723aa28c5c131231553160a38f529aaf2b5c2b88b891aad32a63ed852f1d0d2fc656f863f16952f665f88bd897eb0ab437380b097e7188c2054bf197e218cc320863d17e92fc65f886370c762fca5f8cbf10c8632a2a60cb750c6a2baaa5fcb2f16661f5459b51b7a36e04725b0c21716c14e36298852f14e92d8610e821096b7532c72e4ad586e20bb41d181032719) (q (ReplayFast.packedGroup 6 0xf5c2ac84cb18d11e0656a82ed01f20b1c1d283a3031e06e40d985310d1a1f34571894912a6448448382b50b26163c2aa87808d971b2c08581031e151e0617680f9058e0e9456a84dd88d61fcc62d84dd18d51a363e68b9b15c6254c48385930b1e11ac5ca87f31742154426e8b9882430fa417680f9058e0e8c0dc943f0a8a0c3c090853106563922186c3670619048617680f9058e0e943e683a3037208140908ca717da040c17282ed27c60ab40e98721194a18fca61943c82430c3c1f4852d05da03e416383a50f9a0e8c0d9818f02422e3c5d98b83259a1c045718bb112a618fc483868d0b2611ac5d187f3176a154426e8bac82430c3c1f4810d05da03e416383a302062b5417680f9058e0e8c0d981b9287e151429693e302424ec479f910d1f9e000475741218a5a04740908019004210a4210808700ee3bfa365cfc3223e0474090952b0032108403b43e985da03e416383a50f9a0e8c0d981b915aa50fc1f48c9b193e31945d58be518564b3464e943d12924784a0c87f319410fa617680f9058e0e8c0dc943f0a8a0c3c1d287cd03662b541f48be119322e9c62e86fd06ce0434195875723c6225444c894d12ca309ca1e85af259a325a1f4c30f05da03e416383a50f9a0e8c0d98ad5287e14bc1f48ba918c60d9c086832b0eae478c7e58899223e259415686fb0b5d0fa6187852f05da03e416383a50f9a0e8c0d98ad5287e1bf41f482e50d9618fc31c87810b5e450c4b04781a87e0bb451b8a3518be31843908b6105591b2e37e852f0f9a06cca1d89491296478449985af172e1fcc633862b8aaa0dbca1145af8656510a1f4cb8117960d9c086832b0eae520ca21430f85da03e416383a50f9a0e8c0d981b915aa50fc1f485af0c560c3c5968ac916a22d5457086fd287625248f094190fe62d62187c2ed01f20b1c1d181b90c5616bc1f483a503662b543f9830e8d1b1ce4343cd5f0b1d0c3e3b88b5f0f9a1a1c5628b37165e2ccc1b7830e8d0f1dc45af818f0eae1a1c5668b6716d62b941b382e5287625244a891e110c21eec99a86a10d1a25c4138948116211a36565854d05da132c08195008d0f14ac3468ad116f2155434394188d1b14ac3b88b5f0e72254c483858f0b262b2c235868d09ba2d3a346cacb0aaa1374563462b8b5e0fa417680f9058e0e8c0d981b9074a2b54a1f87fb166a2d5c5af87f3160116be17680f9058e160c1d143e985da03e416383a307d2160e38b94c687d3160c17680f9058e0e8c0d981b9074a50fc1f391b7297a0fa41f5c10323210fa67f78b471fae15141f583e915b22bb455f8ae10a5601fc3f984dd161615c47a5458385da03e416383a30e42531a0accd5f0b2103e607c862f29d605621b6cf392259056607c836d02b110b64d4912700650f964cf89a1006505660ac80f90c5e1a34a6683750596543ca1f8285038e15141f28fef1fae2d1c1f3862b010a0fac1f48ad915da2afc57087db0a5601fc0cf8f4d24023c621f4c63f16e22c4c5678b530a5601fc1f443eb96aa2ddc58a900515d614ac1f4c2791e490f9e1f394c116dd0f9e1f38ae70c622ba21f3c6390c7e2db21f2cf290b060564a1f81c70a8a03e43178bf50d1a53341ba82cb2a1e536c56a82ed29224b3436583e707d610b42d783e51e7201841f494e9160a355c31c8b0287cb0f9420585e70d9d16be1768721292207dca1f828528b62484217843109ba5392216c9af135626421f5c2ed29223ca45fa94cd06ea0b2ca8794db287e0fac2d786ad085a4a22356c427280116be856806087d71c8414283b708be1b0421b84331dca4a241f4847e87cf1c8414290810b5e48ac1db83eb07ce1ab4a2d843529c91b2e07c862f0b061a34a6683752a1e2d2484090a722590db6317910e82b346443fd8f0681f303e43fd815886b735cc7098c7f1fd5056607c8f07232103e634694cd06ea536c56a943f05da0db496681c7158603e40ac430f8aaa1e020accb31159e2dcc5a98b6f16c615545af896681f32b0c0e3868d299a0dd4a6d8ad5287e056407c94bf160216c4a7b8b6681f350fc3468ac301f2056637f870b16a903e6a1f8ad529b653341ad83750d1a3ca42c1836d038e543c17692cd10062b0c58486cb075203e40f482390d92096207cd43f01f20564187878115a10c3ea1f896f165a0c3c5ab496f8f022ccc5bb94190a5625bc483819f0b1d1e0639c896712922cd48f0942282b32de45ac8b3716f61ce42958757129624cc3c0867b04ad03e6a1f854515a62b2c26e8b0b040e03e42aa8b7916b22cdc393873905ca14ac141894922a205640ad8fb481f350fc5648ad1158e14ac39c83bf12a2252c487919b01f2122c05986dd27c6074c2ea4b0b95de155455f46cba87e2b54a6d94cd06b60dd43468f2906da071ca8782ed259a200c5618b0917ea0e640818e4127c60ab40f981e503d21b9c58586cb16192c2e13c8ada8d972b2c58584dd04f2198c3658adf21062b82586c27915de259c5754b0b8a9a2b2c2658279076e0fb44c8803296130bb45a88b6716d22dac3858739129225448f08861266a1a8c5b28b0915ca0b94a404b0983d2194c11c430f96aa0c3c5704b0196f62b4c5b4896716ed2bfe21e90e09587071c176868d299a0dd4a6d8717055a3a247834803961a2b0c5858b19162e2c4c588870b0aaa1f44a11896712da) (ReplayFast.packedGroup 6 0x3e41a483470d1a30f42728c2b0676302c14187010e4e0b945c7836709de13646108c330c86232406e8949233e45442ac820529b6310223bc68d01f20d1c23b878109b230c23c0c68d01f20d1c1768805067630243ab889903720c7c42984b3187e0da46178b8d021a0c3406e889710aa064c0b14477900606e407c834706760bb423b8bb90f024794606478181f213941a4831f0f9e1d4c41e447790061c1c29880f9068e0cec18f82ed0eae214444c8bc50f9e11dc99b895b112247843c0489983724792428c75705061c9c383853101f20d1c18f82e510a20d9c1868895113225344b285af0f9e232448194db09b2081444380dd09de305a481c0f9068e13bc61148c985ca190c39f4851900a139407c834706920c7c176890310a22322481c80503720bb48b648c98372214c5c848518eae1f3c41ec851266d200e40281b909ca1a3407c834706760d2418f82ed177a30a460282e50eae20f461687cf10060c345c3885386ea0eaa401c803112920f627280f906760d1c60282830d1a30a43938805063e0bb4a6d84d9107a08146128b8706ce0c3406e94e690a32584401c94d100511de5dc847716f920f61bb81b90ace1f1ca8292f10211200e17284ef0e7a1d0438086fd0c86320a3c0d339283a042c2a695048ddb3fe47e88ede8dbb0ddc3e3408f811e35b2365c3770fde0eaa09dc13b1d7e4b6c752441d907a107475b8ea9024e3b12346c0610e424c6a30ac465061d08567598ed902663a92062c0012259018606293830192018407c834705da042427284d303660e541cf82148bab027c6c64215a9920854167912d26321b421f5c0dd0aa60faa25cc553021a0d9c06e83eb82c6214c42888e3112612e436d830c813b0274698809f1a69080e5ad94cb26f5031630a80c50baa031c07c834700ea080c1e983eb00c21a3476680a11dad1a360008d6c8c2b03142ea80c701f20d1c03a83eb1ae5175617680c50211107620e916f1d41107609f812d1d3d031607c8347069206e410680f903660fac06283471b0601d403d8015083a021ca92413b8baa3e2409d8ff68bab050c0a48f6287d70fac0dc843687db0fb471b43eb81f20d1c1f54593a69e357c2c9458fa25a06cc043448b92a2252c487919b0baa1b7424544778eae0c349bb85ae886f31fc7098e3487d703141cbc349041a163c71b420387d613bc062806101f20d1c1a482ed050a0e5c0d98395073e10dc101847719e6540c2c78d8300f61074043951e8b1f027c739447797f2547ca5e9495128235a46b585811ac5080e101820f297a547a101c23d046e53fc101443789de0832101c409040644b400084359a9e027c686439787d613bc06280f9068e0d241cb8075041a0fb66fa809b1b050fae27780c51c6e03e41a3834904190e5e176858e841b52e41cb820d18710e5e298852f184d08362968c2a813b026c04e8d4683df10dc9fb41e3886a10bc01940c581f20d240f181b909ca44fc030833b05da0a1408484ef018a0a8c15284f109b216848d583ab05960ddc0f786d50cc6185436841ef9df653920f1c0f9068e0cec1a482ed050a15149c180c90212124c26981b3072a537c058839703c607bc862820d042b536c4a082118ae20842106c2cf042a08341eac5b927010e5e1a38d1b28fa0d241ea8547083a0e5a1ead47d08520e5e043912c86db0394058847709e908666838d0b0142343a030c3d529b603e41a4834700c206e40d983950432250439a8211971233da030c061004603e41a4834705da0424151930d07aa10ac3768941199e44b2030c2ed021203e41a48347261a10ac03086c907560dd41b9836c80c30e5c1ea80f905da04241a4834707d60fa4108833b2932032415280c529b610ac142806101f20bb4084930d128235247098d14872f0f5407c82ed02120a8c11b8349068e0fac1f482110676526494780c91fe60a9498680c529b60a1431794eb072e250434687331a06341c688812d07cd0e5e3179499085601861658375072e0dcc36990ad0ce20184360876f07da187c94f468d81f20d241a3862f29d60f541768109054608dc064833b29324a3c7f989410e66416c1f3458f818e04221eac0f906920d1c1f4842b06760bb49e8868d018e03142c78b7500b20f522c7c42b0b1d1a369e8842b021206cc2c7c30f2259160e7548f95013e3dea26ec4dd026e04cc75644dd9df204bc7d343eb884a10dc34f43d5858e0b3c1ea43e9883e10c434f43d580da47fc87e436f887a0f52187c059010d08662159513292e15ca090c1b9100a0eaa07cc2ed01f20b1c1d181b30242083ca5e810327c607a40f7807522590836212841f0419085621b84310419048617680f9058e0e8c1f582ed01f20b1c1d1858305da03e416383a3037250fc2a2830f074a1f340d9818f15aa0fa4090821518e631dc5cf8bcf0a5a2b8c4a489532242241c15a858f0b26155426e4215861e0bb407c82c7074a1f341d181b30372063c56a8531042a31c45ce87f3043231e210ac30f0a620bb407c82c7074a1f341d181b30372063c56a8215179a2dfc10c87f317a108663a9855506de240a10ac53105da03e416383a50f9a0e8c0d981b9031e081456a868d0f0228ec51c86cb04f2301c62192cd0fe646dc10c821518da31d463782110c7e50f41b793e3055a25240f986e71226478446486112846)))) (q (q (ReplayFast.packedGroup 6 0x205c890881511b61a6c5d2837506f6135c644852b075635840678dc086f72af4383848114da29bc64384f70e5a11bc06d893f09764eb42bc837b08a2140c929855e8d37448438b8c5505b21d1414086e50e7a25946498c8909ae321c396894f01f20f5c10286288333458462a8b7103321a6c64284e309a23224643855316c22da436c469ba2c2315416c870f1356124441b887b239e4ccc1908c951846316c388914115222f7c34d81d5191d2dc606c80dd157a137c6434a39a2c23154397837305ea2b048dd86e90dca1c543898c8514722f7c10783ab05a208e4984818f01ae074c4d58abc9473323c6428c9506e6315411081d516e2384405683ab147235845a7853101763e8a5b8c635269a324a5b7c0db16612db622694f296d7036c4d54b69816a2d3a5b3c34d26792d9617883a496c70bc41d14b61865a2d3a5afc713263508b6104863b04590546a138151109a225a5adc3db1ccd2d6633492f696af1cb415c88e509792d567ad8b031d6d054e0a88b0302a5058e086816296a74a040464b5185b250ba5a4c0bb016e25ea59bd1c316062cdc75f4b478e1a2d160ea9312966f049c759473d8e562cda343c6870e792cde10580f8966754443074b318e0646f2561c7db0a5e2b0a597c0d927b92cb699d918101e52c661748347074903ee07d8074962f1ccc10d82d0962b04fc0a28ea28bb34eec31483bb0065174e2e986d70bb12c4e12e8263206d2bce25884fe95e30ca45794aeb95e22baa588c4f723ce13f251ac20f14692c3e85d91151fc2427a586c24b25312c2e289875f0a912c263c7879f0bce17dc24e8ee715a1256e08184a712b52c1624f8d60960704bc403cdd9013e37423e5c7cb100d1e864968fb28d7348a498486b889274e043d084930f212c0677d94ce87df1cd439983ee95fb10ec28885130bba0f342558afc80af168c287805695fb10a42198efb0c2e16e401183f283170b0415e818a95f702ec14a4af195e2304c3e78c1095e31f5c3e98c3c95d7310460a87dd187d149e2938efb0882126c923854895c74b64a534ae185d20bc40ff4ad99596093c1f44ad5883e007403c4ad39596092c1f44ad184963ac254ac2db15292b3e432822c959b10c4217876f14ba48fc3e7871714a91376126941524f6137452a4acb8f1e1e7c91f4ac98e3a0ab2563c0a50a0a122491988af116a435441890ef26cd1d563af92168ca7194c82245ad84161a8c4a1416386ce478c0b18855112d0dee38287550b5a1b7a02ec59500ba0dec95c4867813238ba3f7c7ef0f891d663ab830c8c470bc410782368c1b10dc6bc45cd890211b22a7cccf030d017e02f862307e511b67fe846c8a4b182c286c25f21f50f8e305825f07c511c61fd844d00820ec4034825f280e19bc87d920310ce21ac43788690c1a173488488d5125a0f0c23686a908e214942a787590a192b1601d81370a0a4d6a561c2e70dfa507a560c2f50e9d2afe1bb876694730a8c0249518927b1c04237893c946b0dfca0949af8e120cbc14942ef85de1c5c7d494149357499c8ac84908d9701d417980ff0d95267e38b941693231c5c17782ae92df1bfc39f496581b2066c24840f581b603d23c2c70d03aa4eac11646db8e0e0a54440881711b6259424686db0f09259e034866f08a6232a4adc4091dd9240e0db8086913311942cc817524351ce6230805b275219441fb468d88061bda2d7c635251913763e78a5c8973134c1e744778d2e1f3c52c421999d6335410c80991969086667582870cf6000410c820c884b489413f43ed8a5e1e121f5c637153d0db61438cea84333cfc66f420d99aa33ac04f8cac83c70feca6841598ad60e0c07487c70de2132a07cc36b01b24542063c5f31fb501d607c834705da018408480c700ea03240f18477069208341f6406180c203e41a382ed02b253fc03a80c72271056607c81e308ee0d1c1a4815909a6086407c81e308ee0db21cbd4610e7d05660ac80f903c611dc1a3834904320db61a38396843308346c1415980c2040ca0d80f9073e0e540d9818f03c611dc346834706760d2418f84e902b208641b68bc1177e12e45be436d86da0fac17284dd0c8616bc5c7810d084916be3ab87db0dfa2e2c39f9461061913765c28c190972305a1f5cc37186212e45c6436d89ba10941b68c3718620fac5c6436d85ca0db2212cc3918660fac5c7436d8eae1bf439e894912962244499830d0b5e14bc5c54219981630246548c06842338dc6bc81491b6d05665608af505062be41b38b07160a08440ac8afc84232d2448191b70fb62264720415981ba1bf41088ae508d61f6c2a981590e71084639382e50e7e25248a8820529b653bc4a041e388ee1a34030872101f20d1c19d834905da15149c180c903ce07dca3e810909d2134c0d9839529be0db410881e310a60862108c21108490fae1b383ea84231cc410844259282016489642198a8e1094944409d813a0862481cb6715ca190c5a2489995ae09e4578485387720ed420f8547096107be0fb81e70e420a1494481ef03c621463b7923e88ef0bb403081b9100a11dc0f8883d8cb20eac16382388f031b04369447781f20d1c23b8ad70372139457d868d100a0bb44018af104f21e042778af88f032c14380878115ad200e1b983aa8f03190c83e4477900a06e407c834706920bb423b8bc310a6) (ReplayFast.packedGroup 6 0x468c5af8ac115b21b8c61a8b9a97034584514870916e20ed400e802f05aa1f7c1978a8f09e2138c4c380d114f2473c05c88811eee20541c6837b09ae2a1231dc7310eba48fa14bcb990c7618bc14b83e922822dfc1f545d794aa18c45274297974218ec5cc86070c5e2dc434b824b052e18c455087dd0da62ec452742978c762e840f4824b049a1a5c1da8bad052e2ab4515832f1c5e391c04f8ed2852f2eb431d8ba103d2092c34b8b9916e20ed41db82971542289c3ef832f151a41a472384ed07fe299214bc62f0c76477c37d8bad0da62e840f4824d0d2e074c5cc867b076a009421386330b56175c4888817174a0a5a4d7ca1f05aa26ba14bc62f23be1c5437d8b71052e2eac3e98a70852f2dc427684f317020b544d7829714fa02e44c54bad8c0e18ec5d0824b0c5e1b4c5d881e903a62e6452a8a4f0c6616ac5d64bb1a7ce41bc3564bad8cf610c421391df0df61c542eb8911102e2eb48d193e70d812eb650e8a45148e499c279897c97572a843198a6a975327fc31889fa974f10c42138b8d8db60bc440186c087d72e341f58a64971b18cc5c64ba18c5e08ec31d4b9f85b22e8231dcb990c5e0ed41db8b9f0d2e2e9c31a863b081629925d3c62f13c218cc31889d913ca139c8b089d313b6279c217841f076a007401784ed09e615044ef80cd12ee14ac05c8f88973f2e644fd8635139d2e663178b71083e0ed400e8025084e1a4c3478b99172a01e45cf89e713ca1f3c4f486d3174b47345d1c6b521f92e7e31783b5076e102c5cf4ba1817203f25cfc6390c7629a25cccb99231e0be43478693076a0094213910d17361ad44ff862f16e20ed41db8637173b102c5cb4b99a31e0be434786930c0e2dc4218842717322e7436093e715d52e7620f83b5003a009421386b500f22e6a5ccc62f076a0eec3008721231e1a3c349860717321ad41da801d004a109ca338b9ba1fa47325ccc62f0862109c360858d05e20d625cbca6914d61f3c538464d8c9a28225c4cb8913cd2e46552864317212e561dd83b5006200749a887130c012e462058a66971f102c4ec4b8d8c6229a2374c2bb0dd21d3a5c3cb87154d2e2e1da83b704052e264eb87dd13c92e1e55287dd14a12e165228a690fba29aa5c1c431085e0bd466583a6970328943ec8a2e96ff0edc1da840a952310bc54849ad935a0f6c4d24b7d8e460ac25bdc9f1064a28025bcc9f1064227b25bac73305960b3c398826d0d81003600681d696e725e44ca80b513d92dc65b88e4096c32d846c64b7196c2363442bc41f003a01da19ac30303920cd413e827b03ae508442b4b69a722072a5b0c09f1cf92b1e098803f158d2d3e4ce8a31065629620f9c46500da146491b40c7887a031a0f2c1e503e600ca59ac2c123b52ca6233934101123ce4a4a81690ece50cc9b84b1596520c841978b3495c7051c92643cd8876127c20183cc957b01bc28a931c952300bc08f4a6f82da4d22536c5eb1b0d28e617c93508a4f040c2518526946b112c805457d9f3e15f47cb469ba332472c7c445538d36154c0a08145027a3aa223fc0150032130423f842907e11fde3fb8ac092cb145c9f248d9a0ae22765898f3489eb1cbc27a47e595c610f41e8478585ee28d23a4c75d0e221f943d343ed8dfa1d4c1f6474381722d4236dc2f123c91b661a487fb05d202b234dcf610aa63a840a58ec48c9b285c3ee8a148abf1f9c32d45538aa6499458a8ed48aa73d8475e42b78c9a4fca077c2d90e1a075432082970f0a220415b881501dd123e13c8dea856b0dd41b98f38832f1c0439f410981b20d848a840fd88de03d446c848e80c30bd407e880100c2200c6224061984606644008ac101fa018455e82f50d362f7c171931b0c9e323c64983a907560cf41a38375169e316c62a8ba50506227439e887881ff0b6405a87090666457a07ec18f00c22af40cc8801158218bc8d4864f26362f7c6498c8f05c6082407f80f10f0a20ec62a886126a6074c07e941481ff018455e819901662d3c05a8c5522ee03f61a38c2281c3237441f80f080c303840d98ba5169e13c464484df09d603fc6438c8500c20ad462a88e123365102070c4f11912042462a8075169e037c0708ba50ae2321c2a9819709d603f464291910a5a1514806410990021b6434d8bdf05ae04242788c8905ea13ac1d384df190a0c7c643870f0abe0a5236cc69b17be0b5c2788c8906e60dd41b88c45174a316c10384eb09be2dc46428c87056a1cb4a91410989d6042416b8bdf0d37066425dc801235104260cc81092636323a0cfc19f00fe3c5a084cc85033204244008ac08213042432f8bde821302cc0ea870f05ea137c08484f10e92321c06f8c89238a2e9418f82b50526205c473437b81b612420ccc71718aa1c546428711192a1d0c34d819918fa12ec1998b4e83331c5c62a869b157a0b6438a8c8501721d0c3a282810e26323c3888c9503320cbc99988791102205c89088db06f6135c644852b0fbe1b6a34dc715190a1c5c62a869b174a1c4464a84f1191214ac26f8c870df62dc49ca80bb169d1a6e3a187470d3631f41ba81b307551a6e38a8c850d361c4464a871718aa1bec16a832f15f62d3a34dc4df190e13c4644871718aa157e44088db28822d3a25dc7451472311438b8c5505021c4c6478c950e0e120417a8abd01720b6414a88791102)) (q (ReplayFast.packedGroup 6 0x197c34b82ee9453197c39783b5003a00bc4e98b1313be13c44bb80d1017228a41c48f7696271f6499889e894530ed47bf8d25159525be19080b91efd184632d842526621844029865b084a2b640cc867b16e20eec1db86c30d2e41ac4ff82e10fae2a8c55486ff0b564e942e746118d1e196a029c65b084a014c56c819916e2275c32f933114aa19ec1dd83b714ba1f543478661211229345278a4514a21bfc2d585cf12162434489894b0c211f16173896e8c231bfc39f82b305ce18444be83db09b2292235ec3db1491196e212805315b2066433d8b7107760edc35e83e90cbe1b0c32c866121122e145c3865b14aa11dc5278a5911b2509438285ab0fb626fc2a685cf149a242c2b1912114920f6c06e84bc8cb72dc456c86bd0cbe0fa43e2865b13bb2ac43e98aac8f8b109435e8ad90d86163235ec42500a62b640cc867b16e20eec1db89d713ce2e2451487df0d7a277c4f186c30cba19549cd942513b227844db854d0ac61c142d589dd0b9e0f6c06e890b224212f2212c05315b22dc41da8025084e10944eb89d10f8a279c51487df13be1b0c9cd89ee8f8b10943e249ef811a21d223bca5508ee297232dc7dd0fae1a5c559442580a62b645b884250cb628244f7865f0c9927be5b889ef14321cc410c8aca93df1f5c32f8a148cb710940298ad916e227bc32d865f1625196e1da8025084e1cc432d8acb011a350c69e825d1a312c4e1dd83b5076e2c4c52e82190d8642245658a510d46354232dc6c30cb52c4e58987d716f31a5c4ff4b138d2e280a32dc3830cb527be0298ad916e20ed401284270d86197c43a808d11b2275455687e10fae2a5c9cd8ab293ab2dc45c887dd0fa64e6c55848d996e2296452a87cf0fb629749cd8a4c884b014c56c8b71076a1094361865f0c9a261c43ac8d910ea2c4c132902890eb3c7412f8f208c47414481a825d1e6510962128b7115b2014c311841f003a1a5c03c4623876a009421382510cbe0fa44f889ff28f21f843eb89f9140649ec86389ef011a2de48d94425883e0074212824d00f1176e2ed9049071a3fc22edc38907163fa2212c98722590a5e87e912c80a72b64218842f083e0ee414b82f113aa014c1d280ad05960b141bb8371130e1dbc2ed90db28a244b2029cad9052e27541f48385085e0ed41d7802f076e092c19e812300a6405480d90111f72188c03486c32042097c337845304fe281c4cb8875021e222a029c02f15b20a5c4ea83e9067a10bc091824b076a0edc212904d20523efc0e486230d86415c02989871e41014e229866f00a609948698a07021a265a212cad9052e27541f4824f04960ed42128ec70c460ed44c380911e39109656c829713aa0fa412782f1070a0ed4012842717320eac4018375011a1b0c2124b998d860e541f4824f070a0ed49368987084b109476d80911e691096a03825f08490fa632c83e893ab0a5c17883b5003a27541d2946704322b2c21ac4351a892756012842706e60dd4046869712c7107c00e807922590a5e14b87c58d2e273a14bcad903322dc41dd83b713ce1b0c14b89e50f9e1f6c4f489df06ee1f143e4939b0ea21da42a68563136e27544ee828301ba258c15f82d305e60ba4316897713a6278c99d89490e7a09bc4e8496386ee47941d2818f063e058c4c9429795b21b0c4f381990cf610c420f83b50c9e195417a89e30d3e27842d587050b9e243c4b18b99074a02b48d1829713a227a4351905697330c7c19e899313aa1d5c3c3852f0a62277c27189da97231f743ef8a92970326243ee897c95b306641da8e5c930f0094624489d8406298a36cc2031489192e3b793e515a516361c0926c852f278c1da8025084e0dcc1bb837513a227a4356808d0d4622720ccc1990c961a5c4ff864b0d2e0a5c31783bb076e261c31f858d13fa18a635786248b1b1a3c34b821916e2084c3eb89a90c52278c2c686ad0da516361788031003a1b64100858c8c530eec1db87330c522b2c542c2bf2209084e1dd83b71552084c4f449a987760edc528821313ad261e347821916e20eec1db8a9d0e66189431486af15960afc1638aa3074a1f5c527464b83320a5c3178b7107760ed41db864b130e189435789a9173a19043218a9e9353066434989ff076e18bc1dd82970332192c4c386250d5e2dc41da86431739261e31783b5076e2e42325c199052e18bc5b883b5004a109c3258aa5170e2a9c4f187cf0fb60bc45548a8f23ca41bc0db93d1010e4732325c3bb076e18941dd83b704261abc4f289e70f9e27a20ccc2190c5e2dc4218842f083e0eec1da8031003a00bc1db872f22c2261c31282130c524b0c357864b03fe0afc16391bb0e9e1a7c38a8199150a0eac1d28d6115b20cf409180d313522e044e989db1732264a5c0c3b70c5e0ed43208b811737102c53549a9803a00bc06983b514ee289c4d48b998d3602ec7524b818c5e0eec1db86290c4a0ed43208bf3076a287c52f89a103aa14c480f4a8594b2275c5278a5d0c821f4452284ed149906663179161003a00c40ff8b71076a28a40cc8aa1142e09dc80a81d5145906665b887df0fa62a6c55184ed0c820662514c9e70fa627a24c3c297130e1a5c4fe49878c5e458414b8a2916e22a9c3848b8115521f4454784f109c6135c4c38a79173e2a125c0c297154e1cbc10c862f076a00942138b8114a2) (q (ReplayFast.packedGroup 6 0x2ec7c443d987760ed41ec4b1396262a6c3eb8a9296271f843ec8ab095e708643c84ad98faa29724d6c3b5076e41dc3bb907292df0f6c26b8a82922b197c11d48f387021ad493647e9a736272a3a4c025084e021c87e86b527350f6638986550bf50c2e119805316e226741ec874913620c2c3ef87d9136626d4388875d0f490c2e3a489b107b2014c5b883b5076e269c185899922c213b426b89a10fd226cc72f864f0eee26b483947e9861626643a489b1134e13c4017801d09c603344cf834d13290c2e4d3874913620f64119899d00a610c420f83b5003a0ee4213802f051a0b5448a8975019625bc4d987ab0e220c7c25887a50fd2268c9228763136a1c3c05c91cf13363e2c7c48f5510f214144488537061623cc33491fa92df0a343a489b107b208cc4ce805316e20eec1da83b90ee21f4c72789b506a6397c89887770e2a3e2405c89a2922b1d2427889b08e930f64119899d00a62dc4217801d004a109c01787dd0fc21f5c4d989a7136a1fa499890c70e361c740468997023e263c0698748833b06748c14749883e0ed400e807700fe3a5c7868f331e02141487943d9846626745b8842f07760ed41dc8025084e00bc56c83d913621f843eb89a7136a1cc499890c70eba08640468997023e263c3c8923f1d361c744cd8999064224521ecc233133a2b640298b7107760ee439783d9134e1f644da82190f221d221ecc233133a2b64388872f07760ed400e83b9005e14fc27880cd134625d42d183d90f2248fc4cf8763133225bc4cd4ad996e210bc20f8547136615243ee84e313612b5608688071d652b3606c8a2981722cb2429c42f0e2a214a4f7cd250f21261e27180cc922b01fc795490d869243d2119c857046517be08681911b9508ce486823300a60ed45b8842f003a00bc1d485ef10060bcc1748915067a0d2c09180cb166e26cc4d887cf130e26d248ac2330bde200c17482f30586014c48683a904322dc44ff891514021f3c50189878d6a1b4248ac3bb076a00741dc802f122917be012842721fa17ba48ac791132a032c09d490d8466009421382f51006157e87e8857011d08ce42b855f00a608cc12b80311206195400e865f2255157e56a83b51c6212d625a8d7c846708cc5b8890d130e1a241b989ff13f21f542af86b51405157e3ea87db1406157c500490d84662b542f7c3b5239908ce029801d046617bc3d58f9b04ad242e06c89aa8bdf08cc481805316e2107c1da8031003a0ee4485887506ee41bc1d28b1905e6095c8808f9b04a607fc32b85ef15e5242e1da890a8467014c1da890316e21b44119890b8d12215c8e64233805e10bc19e812306960d1c1ca8219083e0ed400e802510ea151c34d87310d6a215c0cc8255019608cc859490380a61b5234dc9b313621f6c4d346298ace2aaa2e9c3b508ee16260cc85a3166d11de00e802f01961394069423187760edc314421593ce29ac550914f1459066634d821480a706641da8e5d00a6196c42b85d280a7014c23b86c3046216244c3837329ae200a2c4cb710b121a2443ac87512062a6c3e78a9692071f543ed8ab290eb2ab455887d115251a2601284271205162601292fd0b11174e1da8f30896b027c72b40538d860864118865b00a608845b8842f083e0ed401584270d2e1a3c25a942b245e34dc80e902115961a241d48a85203e161c1da80252022097c4fc89eb036e173e1b9928288ef1b0c10c8231076a1cbc17a84770d2e2b2c056898710ea27aa23bc72f043211dc3a2923e88ef08c45af8431083e1a7c17a86c30cb610bc1da802508ee0cf4127876f23ca162497e8f3088ef0bd4218842f234633041d2434181b203fa177c71b096108c602982ef04622954172872716e2243423b8ad9033219ec34b86930d86296452788d90fb61bf44df8a4d068213749f8942514a21da42b182090b5628c452485cf0506174a1a0c3b5004a109c4f78a0884632b64118890d063e0bbc02981990cf62dc41db872f04321a5c349865d0c9e29645278a4514a208242d589150e0a173c50e890b06822b344898891146226749ed875907b626fc0ac8a48922b0b5c3848b44921b0bbc4f8423185de08c44f844b580620074a314231846212d412845d386ce243c06e8888896b0bbc32d8053096a09e450444b58332074c33d82ef096a07d452785d31216244c02984dd14a2251435086d305de12d40fa8a4f00a606640e9867b0ba6242c4898a5127b624344a5891110ca1a5c52c8705122a2954172873e922b197452283db26a62924171940c89bb0eec1db86b120d512d60298221006200748ba825104630934177805316e210bc1da802f0d2e296425a8a1d282a13741188a5508ee28c43ed8a4d122a4a3c09282b10706159ca0249159c8e40cc7e644b58d26293c34b8a59049a0ed40ea901906662672118c2ef0d2e29643498a4f0e0a0934029819916e20ed41db941509ba295423b8a310fb60a0c3ab8a4d04620e0c2b388d902b2323435086c31492294448a9075096a41fa159c10d1f9108c61da8025084e021c6ce422b84620acc115465b876a38c2177c3b505de38c2308c5eb15661f6454b45eb8fbe1f4c54d437d86fa4622212cb91155a1f8454b42ef84fa014e5b88ad9084a196c029861105de138c32f8b1313bd0bbe1778a290cbe276a177c72f00620a1456594150bd6) (ReplayFast.packedGroup 6 0xbc3c8899f2872033427885428257043c1c68b71085e107c1d783130bd611dc095431396e20e341d7810f22c2193c32e83b5076e2acc5358aa70fb22a5c26b9129151104ae02983b516e20e341d78e5f086210bc087872f050a1c5c91f876f06160cc42f58eb5062604aa1d7c10f0e5e0a1438b923f071a08cc0298b71086210bc20f83b5084e297452c87d1149a04ac2718e5f248a15243bc8eb4871b043c185823300a62dc4217841f07760ed41dc802f076e0ebc1c68a5907ba1c5c8b09131024628c40958a4d0a8e14bc4d68fcf021a197432789bf148a29440ac86bc87bb043c00e802f07ba1626a1a80d287bb08cc1d7838d143a2964087830b00a62dc41dd83b50772137c727835322621c545238531166d0ebe087871105dd0e360878053085e107c1da801d005e0ebc1ee84eb0a92034c1c6830b003a0ebc017810f07ba13ac069841f085e15241da8a2d14fa02ec7c4852d152e0c9c5cc43dd87ba043c1d7801d005e032c26f8053076a0e361c68e5e89bf10bc20f854708ef138c2a4438d96e21ddc02983b5173e3fdc1c6905487bb0c2c1d7801d005e032c119841f076a262c51681a3016a0cb47bf8f6306a62aac92f915d17310ebe087830b00a62dc4217841f07760ed400e83b9005e0edc38b91612262048c09585470c9e19741ee88570332033426883af151229ac8948aa687bb0c2c217841f0a8e043c0298b71076a0edc27584df075e2a2453e8a6b152e2a9c1ed852d20e50ebe3ef89ad1502298c1ed8a8e86fb26449ff899e8257043c185841f003a00bc27884e3019a26444cf93ff02550ace38e863a821f043c48141299626359a087c23316e204a41598a5514b21f3c3ed8a5d149a0c9c1be830b04660acc5b8812914b229543ed8a4d0f9e29741938053076a397c3bb87730ef225cc217841f076e28c42c489bf11b2056435786b51492294450485d30a9211dc1da83af076e3f248348e472062043c1ed83dd16b1174e1da8025084e43f43114477861608cc0948353056629645b88a550f9e297402983b51cbe1de43b987770fb629341938589137e0e0c2b387c70dc623643578a51076e056452484e108ee2e141ed89ac88ef107c25185a30256061c9ff84768b1328c4217841f076a04341868fcf112e152442681530322122e272897c8567107c00e8077056511de16082ae85670c2c5b88129084a04ec19385d306162dc4094842502760c9c119805302560a94159835505460952159c30b16e204a4212813b064e009421382b327361ad414b42b3876a11dc3ee8a3f0566272223bc3b514820acc4e542a587760ee474d82a522610c9e217802f024618a408f413b93ba1f743eb8ab2825318bc185805316e210bc1da802f168a04ec142871d0686048c31d8129064e2c4c42b8588864f0a1438e863b0466014c5b8841f003a29743ea8a4d064e01e45b3834d13ae1eac15882e50a4614fc0e981f5148e293c0cb870109150c9e1198b71050a1c7431d8a5d0faa2934017830b085e014c1a1812302570ed42c4412980a60d0c185823316e204a43d5834d02821f5c4f84129850a1c7431d802f085e048c00e832714ba28c43ea8a4d0a7e0334094834d13e104a6526841f22020ed4094847723ee3afc0958eb288ef0ed40da8ad5137d04a61da8fc91da6043409489bf036a3fc2193c2850e3a18ec017842f02460ed400e87d71626290c29f80cd02820acc2ed89cc82830a1438e863b069a280a09dc01d005e04ec06984a302810bbe398875d043248fa0a0c01d005e034c38d823300a62dc43d284770eba2c4c56c8a4c82770c2c1198053076a0ee409d8a1d05b61c0c0a087ab063e4cec4a5887b15f60bbc523414196e208cc1858219083e0ed400e832714ba1f54526853f148e02ec4f78f7f0b463d8c0a080771d490c9e3ae8731085e107c1dd83b5077200bc3c8923f0e36291c2a180bb218e3dfc08f83271d3628c209dcb7107760ed41dc87d702761c6c258853f16261cc43ae8219114504ee51b813a973f0c2c217802f1732048c188d25f155504ee185841f076a00745af8053076a1eac185842f083e0074017812306220d1403c813b24be4cb45014b99876a107c00e8b5e946f0c2c5b8842f083e0ed42a18b99146e3dfc1c5832d06463d8c5178a1b0b322aaa51bc42f076a00bc5c890c7023e3a6c5ce82b3143602ec51b42b386460aca5cec9bb0176270a5ccc3bb077227bc5c8873115e52e4653f80bb145d27be1dd83b50772349c4f74b45861608cc5b883bb076a00741dc802f14aa2d145c8853f14f62e6451580d3065a02ec6938d25173d2e665b8830b046629545a2853f14f6014c21783bb076a0ee401782850686048c51f832317322e744c480b71a4e2e7e3c88f7e973b1c74142841f07760ed41dc82ed253a0abc3c893ff1a5e349c0978d0c973300740178b9901990d0e38e876306861e9a5cccb45085e0ed40178123147e0c8c5ce8fc9021a27242edc1b50bb52e465b8830b046629545a28053076a0ee43d58b910e3612c45ce84769723014c3d5830b17321d8c5c88b9d869a27fa5c8c01d005e034c5c84b9980a61eac185801d005e1e9438e80d317220d144ff4b91876a10bc20f801d005e048c5afc07703312d16217841f076a00740178b1315261cc43ae8219247e1c6c38e854301a629ec515852d166f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f216ac6370e021cfc4a489132242136454483db0c26253c35087e8832f2ab45b88b8507760edc8448b870c6e1c9c4c581f114fa065c4aa84fb076e158c0ac8aab13962cbc52041f18cb20eec1da83b90e3e444489886010d2629040e981f116f6257451641af876a0edc32b840a832b09c40648aa100a6065454b84ed14d60efc2718a7c832b0324559830b154e2a8402983bb07720b5432f865d13ce29ac1df8a7d09d61c544c59131035e065452042d581922acc1858aa70e564584516828105aa085453584e714fa0cc48d484db09e61b8c544898b186a036c0d78a1709220d7c10590d8866328b45508031003a279c0ff85ae842b45845508053006200741fc83bf14fa1c548d481ff04290c2e3278230832b0824395835d050613ac4c582df09a22a2406d90d9286d03265b887df019206544d342f984e20a965388aa3077e29fa138c27105f219545ca4195819206540298031003a009401784ed132a2684138842d077e138c4d142718d260f62130cdf107f637ca119c3bb076e299c84489d88347367c1fd8da0832b2dc43ee89b082cb021c138410f821e1abc35a8b8704161932087c20516e20eec1db862d170e082c104864d0b1a2e2207fc749030903265b887df0fba0e1400e802f066203fc059810f0616109409d83270192032c4c480cd054a0b7c0d18a3f05060d740b289c9070627542668567191a1ad45438b871946193406d820b228d059606c8759112a20e407940c996e21f7c087830b084a04ec193838501660cc43ee8199139206541a183610192134c5158233150e0a0416a942f147e1cb406e887910f61da45559151109e22949f8854d02ca0e3c130864c868706540598331003a00bc0698a7b054a14c451f835d021a0542185c30b09d613c4279838d14c50c2e0598b71077600741dc802f24d2033427184e709a218444c18b11150244c432782df0346277c39680db14762a3c10480f305060d7486c410f803a00bc087830b22c250d2185c10f01660cc45b887dd070a0eec1dc8425027608c45c3872b09521394266913113122a1c51f82df0346036c141835d01e620d444891510eb2082c4e4864d0d6a2752119c0b3066200740178a2b01960b54a17887911221d644e48199870606d482341418706512a087cb710fba0e14217841f003a00bc2a480d3019a4584212813b14f60c9c1188531170e107c00e83b709de13640818b85150e0f6c03b86ec81ff0504087830b16e2109409d83270fba0e1402983b701fe06642d184e509c21bcc4c48b8503460fec7b340ff8466133451584e5150e26240d180db01fd0c2e5b8842502761f74217841f0a9229ec29888571d523dec04887491e09043e0a0834306fa18bc18584df021e0cc45b8864f0cbe19541d787770eea14c45108a7913b629dc16a942f0b560754242887e875f107c00e80771d510e360298a750caa0efc546437d82820c2c0878053076e0df4276838d229237121bec6e90616137c087833116e21f7c1c2938d1f063e8c1d783528687050418584df021e0cc45b887df070a014c1db83430dd20df47c78f831f460d4c1fe838d09da0ebe397805316e20eec1dc861122621c4c54685c30b8e3e945698f6e871b0cc45b887df14c6287c52f84f105aa50bc26b897f110229840d1881506f50df602983b7271a14c409b8a7f09da0c9c52f8f5707fa3d721a1c141021e0edc1a1938d0a6204dc53f864f0cba0c9c26b8a7914be3d5c1ed8a728687137c6e0430b89be1cbc5b88431083e109c142871722c226444cf923f248a0c2c6e0872f0eee04dc7af865515a50c2e20f837d133e1cbc14291610c5e26445b88ea90eee3aac5368ad2828310c420f842702820a14185872f09be043c38b899f06fa48fc9228b0306864e346c14343883e0df42188427133e1cbc1428717247e491458183b5076e13c42768343016e09cc52f4343876a0edc139897e86172dc43ee838500a6109409d8327160606641198a7b091202dc5c0830b0e422a7c1df84ef17090c2e176813b070a107c1dd83b922624a74157835527fe07a45c4827d1da108ce1da83b90e4612c20cccb71084a0e14217841f076a00741db85490b4613942708989170a068c03b8ec082832dc43ef8141021e04ac278814f944a02ec53a41418fba0e142128a2b016a02ec5c084e514f504ae5a48a21016a2602087c4e310a5014e5b883b500a608cc185810f071a04ac0a0819909be0c4c72f814f15661ddc7c484e31721053e029810f16e206641a183d9076a0c2c0a084df025610bc01787d306c628b455082d5065a0ebc4c581a3016a3d8c764888110f621344528b99071e042c08f816927f2053a1d7c10f16e20e340cc823309e20c4a1a1c30b021e06640a084df025608cc0298b71076a296450e8e5f0eee3e2405a80bb12fa13ac52343138c22297452c87d1149906660cc810f0e5e0eec1dc8af3021e1c440a0830b00a610bc20f83b5003a00bc3d38763024601dc1898b031da604c475943139efe3d5409a8ea48333043c38881410616014c218841f076a007421387ab0f4a49145af41418256043c00e802f0b1104ae087830b0466014c5b8842f083e0ed400e802f02560d0c09183130f560d3403c819902820ebc4f887d913f10ebe00e802f09e2261a189c12b021e1c5c142872f085e107c1dd801d0772) (ReplayFast.packedGroup 6 0xcec1d3416396e21f3c217802f031e06dc0dc89c9023e26244d880d902c628fc1b8833b0c09058e3a9832b061a04340b188970ab2213454381530a62133453d412196e206543d88875019210bc20f801d005e29645568197034629f409084ef13160b9c0f7818f036e01dc4e5811f0a9226cc06680d9016e33f4079831f067620d452088910eb60c320f7c0c914b2065c1748803004a109c2af4121834629f40648a59032e0ba45b881950f62086443a8053172e0efc5508721042a04844d9872114fa0ba400e802b004a00bc4c580cd016e45dc89c833b197a07ba0d1c7b10432032452c81970e46068c10ac431085e0b2c1b8885083472c645004197832a2ab40648a5916e21ec443a83bb076e28b416d8703042a0bc48448aa7032e18bc32c866115422e5c9d789491296244c43d85ad142e0dcc9f38121063e262c14a80b51365065e0ca8aad16e21ec41dd83b7042a42245538875032e29f42708b970c6e032452c82f1145a1c0c16d82810346081411e4215832e29f40ca8aad145a1c0c16d8b710f6221d41db89e7042a13845cb8643099a1cfc544895122aa218455384dd2902285a10ac9e7032e29f40ca8a2d16e21ec443a821509c2279c550862f155a0b6c5cb8663275e13744a88a1710c2520210ac62f032e29f40ca8aad145a1c0c16d828116e21ec443a86490cae2a9c5cb820903471ca427284cd0e7e262c544894901b60f6c48991510f6a184a0cbc195145a2dc43d88875042a2a9c0cb821f13ce08e432b81a28473279c55682db0e0618bc39f894b10f62a8433181d509de499c4c5421f96e206543d880530cb2198455083bf172d065e10a8a2d019229645b881950f6221d40cb821f0471065e10a8aa7032a2ab41da89e7066218e40cb81d3075a1a4c5004197945a0b6c381873f129621ec0cb93e08473032452c8b71032a1ec410c8875086210bc1dc82f10472074c14986d507560ea416583710c950a4e0c781b70372272c485898a843f10c4213821f041e1e0210fc2bf0062009410f880304ef1a24117c857225908560ca8aad145a1c0c02983bb076a0edc84484dd042a279c50b8649040e09e48bd8b9a842b0eec1db908913ce28b4018801d154207fc1df863f03aa29ac3288e1083472e5c0ca8aad0e0623244a5887b12a2218416d841f003a08b40e98a010d26065c14a831f00ee09620cbc0bb136506563d88b71085e107c00e8427005e06540cb84f309da1974273898b09b62a5c8b08a7d0a822a242b68a2d01a2154406d80b905b224fc7d088e70b1645f20cbc271032a2a843d88053085e109c1db8a6b077e085453e822f0c9e134454b8aa7151215b42a883db1cd106561388219032a1ec45b887d1032e2a34271831309e209c451384ed14ca138c53b801d005e0edc4c280d10172068c3278a9d12de36f20d1c4e314ee261405c8a65076a0edc8a541978ea62dc43e8872900a610bc20f801d005e1c140d184f309da1974273898309b6458453a854115022894068846f0172065c7d1938d134d068e5b887d1032a1ec4394842f084e0edc0d181c7045e29d4275871509a2260c56084bb150215b432789df01b62a3c17183db04124f6c6718e6912361edc447422f843206543d884e3062613c42718a21045e074c0ea891513b508be27184d714e6007401780d104e20eec1db822f13b6197c8448a790c660f6c7c9812b134508be5108031003a0edc11081ff1c12453c1ed864f14f1071e53184e314bd068e3a98b710fa208640ca82f50f621ca40298481077e298c117862f0c9e197c53389d90626287c0d184d714c1068e0ea82d716e21f4402983bf14c61c143a9846f04ee205c0d1829312fe0c7c0e343138e5e10c4217801d005e13c438b923f0ede0cec066899e84ef16ac394891b0dbe16b414082831416287c519833b015908be02983bf09021c1413882190e5e2dc41da801d005e13c48b084d712fe287c0688a61050202e423781970346237436f93ad0b8216fc3bd88b31c222b4c7c241a3902e20fc3a1837b063e063c1d441978502171c2de937f24cd06563d880c900a62dc418984e3148e04ee13884ed149e0efc52240c980a62dc41c280c90f621f4c189813b09da138c1388a6b14fa0efc55040c9870a2dc40648ab3032a2ab40cb8aa1034618bc3188231170d068e0648ab316e206541c28aad05c2065c55086ff045e068c48989490e7d08be0648ab316e206542128385155a0b840cb8aa1045e2e1426a8a890dfe1c9c9cd92b7139629041b0828301ba22145b881f117121984369422f955a014c5b8863d077e29f49d7894912aa244c89081a32736272c95b8a41045e1334544422f8e4e03749ee81af96e20eec1db82050c5a2e1c10583db0c9a12f42a6942483471a8435a86af0c9a2e1c1058942832f068c5b88385032a032455982d5170e109455682e1035e065c5c481f1170a0e0435a93f10f924e6c3b4854d0ac6272c5208a8906c20a0c1ed80dd16ad068e5b88385032a032455982d5170e109455682e1035e065c5c481f1170a190c01284270c9a09dc11783430d424e6c4e5808d03450d0e432895510be244c30786d70e7d068e02983b700fe068a16ac649046107c61048207170e1374326419796e20eec1db9089170e065c10588f30c99065e5568b71170a0eec1db9089170e18dc0cb82d503e2)) (q (ReplayFast.packedGroup 6 0x139452383bf149e0b545c383db0c6e253c46f873e821b2dc4064807f01f229740708a1d0e12295416d87db149a03745558a31065203fc5c2805312fa043452385a9143a0edc251899d06a602d47c083fb1c8d0436259848109f503fe26a85a91492148c27784e112fa291c05c91cf275a236c44040dd81922dc452a87db149a038450e82db0e120a0407c8a5d0a9a158c2b38a49137e03740868a310eae0ca407f897d021e2e140a7893f0281053e0648a5505b6238443d91cf02831384523410f8192295414082db021a28c406e872716e2043c47388e527ba254c0f8933b0c5e18dc4d4410f8192295406e872701f2297402984bd07b60ff452893b90d5e06ba086c0dd019229543938b7101f229741dd83b90ed244c495b93f10d421abc3268b8706d6082c44482b9123223949a3893f149e1c7c52340ff819203e452e8b7114aa1f6c52685631492159c4df80dd0a9a038450e82db0e4e0a042728a47127e467c47088e70c5e24f49ee82310c122e1a070c0f9019229743988b7107760ee414280e114aa1f6c526899d021a48fc898875114622d3c0a08a4901fe15342b389bf021e0c3406e8191112a25f447184e5127e291a07fc0c901f2297403f80e114aa2dc43ed8a4d064e053c07f89be829f0ee41dd80f901922974086913101c229544ce81550326043a0a0c3b9077603e40648a5d021a44c40708a5516e21f6c526899d076e056426c89bf021e06444be410d819201fc0708a550dfa2dc43ed8a4d133a03e452e8053085e107c37187230e4205045238549149e26fc29883bf170a13542d48a490a9a13bc06e927d016e25f2070c0c922c2197452280c9133a01fc029842f083e09c40908a4f12fa0efc52384e3149a151c29781a51be901fe07c80c9085e107c1db818f00fe043452e80e1149a0c2c5288121133a06fc2a3852f02b203bc52491610cba2d6c522412184e2293c02984eb148e0efc2798a4481df28741388a4f00a60074017897d01de291c068852b077e02e4522865d09b63e8c52485c716d503be1388a4f076a0ee438a84e7096246a452280b301de275a070c10d019201fc2718a470e0e135c524818f133a14c4278899d148e11bc4be80b701c21232086c27700fe03e421783b9084e0edc08682c9058a0ddc1ba8371042a0e5454d8a43139a15cc38b84cb145e2a2c194945e821b086403f82f5074a054c00e802f02422c642c4885700fe214c017833d085e048c1388153063e014c018801d004a058433d824b029e04344cc842d1336268c38487570a560efc3c383e512c213cc43e874312e904361db852f16aa058c2c18b0302563bac76f81b307f62e740868a3282c70edc279865d02563e8c7c78f6f1eea3dec0e492c0829f214c4d3814f271a160a0b0c2710062007412a81ff0cbe1b520a9c42f083e151a090c0f900fe09c409082f50e5e10c42178031003a00bc1db835722c21c5c8d7864f0cba48fc0fe876f055e1b2c06689f9132a27f44f984d10a5e2d6c4fb4121805e280c188816280ff2dc409087db01f2032403f8a5d149a054c2ce8aaa82a72dc409087db019201fc52680f914ba1c9c0c783b714620a0c0a988d902b206d435a86af149225f43268b8701b60b9c1b2820b1031054e03f8121031e043e017842f024a03244df8a310eae2dc43ed8a4d133a2d3c186810d112a225c42681530a62291c2458367050603e40648a5d16e2043c5fe407f96e204843ed807f04ee269a03fcb7102421f6c217802f00fe054413b8875144a0ccc0f7811f02c505461b882e906760e9203fc41f003a01dc5b881210fb601fc0ca8a3a80ff00bc217812302a20cac14181210e4e063c07c8b71004a068c43a81b7037227344c68367021a1d6417380d9112e224c4068855040a058403f85cf1431068e1958b7102421f6c012842706ee2c6413b8a2503de021c0d1917f141d07be16d818f076e06cc0ac898316de2a020d1c41f003a01dc4e2810d00fe3c246a68e94832b1a24896415186560a0c5b881210fb61c9c0c780f9004a27e450181b703720ddc4dc897906ce04343ac82e701b2225444b888710aa08140b0928300fe27aa090c0f901922954558837702422c644ff41219456048419989b08243032452a8a2b034604840a8898916a202d44d841519526032452a80f91562063c217841f003a00bc0d989c9023e26c42a380770a5e058c51f8367021a2d54059815082c70ddc8c441218192295407c8ab106ee10bc0178879112204844c481b31392047c4d88759231228fa090c0f915620edc09080d901b627240ac8a868243220440a8a2b05b2461a07cc0c916e21ec40ca887502421f3c52a8163145603e40d1c18f036e06e44e48989068226c207ccb710f9e03e41d4833d13fd03e65b887cf14561d4c394842f07760094213802f076e28fc1b489b1024603e44f282f121122e9c40183ab154a28541ba86a3139202340868fbd1f8e097478940f9966a0ca4384828105ae07bc50a820701f20eac1ba89c9061a043444a8dcb10fa221c0c88afb01ba262453d84d3150d03e614082bd05e6262405a942f10f203e40d1915083df0b5c194828106e613744018aa505e608244c480b5285e21e44489151061a068e06d89c9150e15940c34163832a03245b881210f9e29543d8887502c62dc43e783a9068e27fa0cbc2e906e2) (q (ReplayFast.packedGroup 6 0x3e4361819e830b061436386c300a6067e42b80c4830b198415782f10cb2197c31783bb076e422410c80f90f9a20143f982e3030a2a9c5568aa114822a5c9a78949122647842d6941d2832285c2a889cb27d22a220c2c62f0cc2197c32c82af05aa03e440287f305c61b243e68185031e067c5198a3d147e28ec23585930a5e266a0cfc399100a1d4c1108025084e067c1198a6914ca298c12a8087138209d40cb8a0b12da245c2d6425580620074012802f03660f944bf832b1585067e1cf8219076a0094213819f1c5e391c04c825521fa021c000816f041e352c9004255876a0edc79583fb1e59067e1958329083e007403b899903d209620c2c2af100a1b2416a866105e20094213818507460dd41b98ccf1e2a094c0f4825504ee0ca450f8a05033e289213bca331476281c0cfc46b033d061631786610cbe196415782d5100a1fcc17186c90f9a10bc20f802f063e215c1a3854702460c3413b82f3030a28fc50d830b13350bce018801d004a00bc54f8a27061610b213bc02f085e048c018801d004a09dc17983e4861b2a4c51289a706172a54179c0b30839061632f846b030a26c40d4852f200106161b487530c5e4d3c4a4894b23c224cc3dd819707da15344c782b903090b8e3e68ab3156229c45218aa315361bf4235934f129624cc179830b16c60c7c171944286170094213837506e6333c4e6819f14310bce3e6818f0b260b8e29789b481f30abc178802500c203e43688ab323ca41bc1bb87c927a249b433e912c85ab0fa44b182b9804a109c87e8ccf24da1b1c0008052855f03243638025084e08bc87e8ccf24d90a561708393114e253439d86fd0dfe2a82064c0c900c22962149c06101f22aca13bc0610f9a29a45198a1f06522a5212ac9bd065226ea11cc1ab01b644ea07bc0db035603da10fc3b5076e080c5c742158866454a102c14b127107c61c094aa83df1fc43a441dd8e024eb20dac70f15f506be1d98966834b1114a2841a38e4650e20d0cb031ea5066631e87c4832f1f44315419386ee1fba0c8c7011191062e10b85b48307010c85041278e221fda02fc45f00bd04661bb811880c31dc403040bd824e02f20b1c037088d058622b94dc82b3140c9e54153a1aa1a120a7c0692405030e01f80c282830104872410f806e11ca086c423257903be21d93ce81bb04d497d407f87660772030cb7100fe037403080ef10ea043417991e4821b037403f8b7100c203bc43a91e5057e043436d8377295627e43ed898913ca28540d6848e821b03745b8806101de21d41bb807f085e107c00e802f163247941d4869b0a8e215c179833d0196048c20e40ef821e13bc06e807f01f203bc086898d14060ea40aa833d152226d42f78a4281df01fc0778141021e037403f80f900a626344e6837507520eac0a7818b0aca2a2c06d80f901ba01fc1d582e9145e0ea418f806115620b9c4da81a11661053e000817d23ae16a20a0c0dd00fe03e4029801d005e04344e68375166a0ea41d58183030e00041749467136a032c2ca841c821f018406e807f01f2014c5b883bb076e086408782f10db6422440183ab15622e5c5548a1906ea0dc410a87270dfa18dc10589cd1486053c1528723145e0b6c9dc8140829f0bc441e86590bea1b52087c07f01de043a09dc20922f5043e087806101ba01fc07c8b7115622e5c4f486fd05ca190c09d8a2f029e286440183a905e60c7c4c6873f129621ec5a880b51369053e07c8b7100c22e5c55886fd13d2081c13c917a8277086406e807f05d21c840a7410f8432018406e807f01f2014c5b8810d15620a945518b9713d2043c4018a19027628bc391814f842a0eaa09dc1d502760506272898c827718f45ae87c4821f2a8c558863d13d200c400e82f305d22b844c68a2f0f8a453c0ea89510cc6218426e8b431431043603f80ee80c301fc07c805300c2138c13884ed054a03be42b8749011d038691789ce80c3037403f80f916e210bc20f801d084e00bc07080ef051a043454d806109e6139c4c684db0a8229fc06880b90ada14ac7b485851f41043617a91e481df037417a80ef01f228bc086865d22c1038606e82f500fe0fe407091e5021b09c410c872f01ba01fc07c8053086210bc1528a2f0e2a065c42840ef81ba01fc8f240e187f2037417a807f04e203e402980e109d603ba070c0dd05ea01fc07c810d01c247944c6410d87f209c417a80530e2a03be8f282a481c3037417a807f100609c410c872f01f22b0425d923f0c5e193c5c1831f01de03848f28aa281df47944f440e185b22d1c10382091425037607c80c900a60eec1dc8a5d01c2287406e8271061604845278a5112fa0b6407783bf0c66291c38a9131235228c44eb832904122d1a077c0c901ba0434526812112fa0384217841f148a139c2a081ad01dd043606e80c901ff138c523813b00a5037606480e1143a1c2414080f914ba2dc41dc83b714aa1f6c16d8a4d01ba2aac518832901fe29240ac84cb09b226fc26682c912fa291c3e48c8d239e1ad45c388790e7a193207fcb71019201fc07c8a5d01c228743848a5505b61f6c52680dd155628c419480ff170a1d5c086810f11b2066435a86af021619345c383650c6e0e5c8f1410f821a032452a8b7100fe03e452e80e1143a1c2416d87db149a03745558a31065203fc5c28053137e) (ReplayFast.packedGroup 6 0x6541d4408f80c2023c03a8061023229d40958a7f01b20e8417a8b710faa29ea095c119231601d44d18061004a1fac99683a5113e4bf40b6811f1d5d0466117806102560ed41dc81188257018406c811f803a00bc78741198e3612c4030871b083e007403b8431077600ac213820d0232014c1d2800105863b0a08cc20d085e0eec1da83b90f123a3437c80fb818a10d2070c41f003a01dc01284270b1d03663fd83a4819b1fec030408f8ff60ea203ac061011e4644240801d005e033403a80fb05921fec486408f81b21204030842f083e007401780772316034c04780e1083a3d942a940e18ff60382047c0610ff6120406c918b011e03860708a99132903861a58994811f01843fd8053011e122400e8481005e03648c5841f00ee10bc0128427025606cc043811f16063a72047c01d090200bc06980d92316107c03b808f00c200942138119134e44b40438169036633f41a580e082330074240802f01a603648c5841f00ee44b403087fb16e2009497e85830b0e15f206cc48100c2007401781192322036406682c900e9046600e808f0902018401780d3043e06e411b80e181c2046211bc7fd0752168c54c41b980c21ff40dc91c4843f0074240802f01a6107c03b8061011e088421783bb00620ee419f834b024607e407081190372265420e81b7160608646848790836f0eec1dc8d211a461e4208cc221006200740fc8481005e034c08c8999229a25d208cc221006200740fc812b1b6503861108031003a07e41dd83b501c21c6407cc68f0c0503668c887fd003a00bc48681b9019902760e983bb076a28ac0ea8a9f13fe1c649b2408f811e09643e6805300c21fd404e80d902322a7c1df8a690cc22de436640d980c21fd41dd83b721122ec41a589fe813b018404787f507760edc844821904b21f342408025013a18ec06c8bb1174e1ab41ca820f236a4a0c97e8689035a06cc27c40d980c20964047809d05e21f342408031003a046406c80f906920d2c1678201046d046632c868f0d9903e612c808f013a1f3424080f901b30bc43e68031003a00bc1d28119059203641008075019a45da06cc1b700c1027603087cd0062007437087190e3a027406c80f9023208040dbc69710ae095a08cc7cd05e246b207cc21900a601841a58acb0d9a19844fd83bf13e503661dd83b721120864178842717622e9c3568395041e03e204ec0610e3a1c643fa83bb076e422408c906f26621a8418f834b13fa27b44f5899513f62ea416d820b036a4dcc4a1408f80c20eec1dc808f13d21cc43ae811904321abc04e86f913c6244c38c87110e3a25244f089e513a618c499d409d8d421d7439883bb0772086499886af0df227444f187190e22082c4f0934713c9023e10f82590f9a018414989df04ea2794240801d005e18bc047818f037206dc4bb80cd136e264c17380b701b2464459689d2811f215c04788570432014c03083a9013a2b2c000427580a609c4276827513c10a4e3e680530faa2794138812713c2197413ac3bf13b1096603087fb16e1065e6808d171a16024c6a340c9876a0edc20586d880f302846f74061883e007403b806104ea0ed406284b480c309d403c83bb076a0edc33d80610f9a1b24362821f0816080c312827d14ce29ac52289f30fe62014400869314e2298c5348bd914ca1d4c37e943d0b5625244a8894b23c2243c49981970ba21e0c4e081d303aa0c7c12c8a1e80c319ec03c806101920a4c4f3837704f2280450b8b190d2613745168aa1154e0b5c0ea870d0c6a16ac10485d1159e244213ac27500f210c420f83b5076e09dc155829500c203241498a6b06ee102c32886570cba18bc5538aa10d3e2ab41048b190dfe28b40ea9038852b09d413b83bb076a0edc36486c50816189414a8a668557279c10f86c900c10a5671d8e330c1638fa13bc3b5076e44d213ac41f003a196c0008bae84b30dd400e802f05d20aac15483a30e4603ec0664097812e37aa12ac9810356291a119ce3307f638d2109c03b24c507c673c81ed813236a20cfc09f1af503e6914826c812f025c6cc4079833e01e453583b701f20ed410141ad87720edc07484ca82cb0b9c16f8a5480f303e41db83b5081601e43d880f902ca0b0c0d64165843203e403c81ed044200942138b8b046629140f886a10d461b3c505867b041e084c3c2816484271ec44bf81ad14ae06ac16f82eb14d2287c37e832f115507c603c81ed01f22e2c52283630f6201843e6933512d621ec11d81ad03a60bac4d741ed81f201e43d882f1035b0eec1db908908620094213823b047a083c87e86c1225a4434367407980c203e41da83b700f21fcc0d6407983e2018407c83b704420ed403c818f03da1fb43f88b7f042606c444e42139352295452286371e3507b60c78221076a0edc52e821303623c6c54d87ff156218dc2058a7080f307c407c8079076a0edc0d6cb7f035901e607c83b5076e102c8d880610fda1f3407c8221083e0ed400e83b7040644b41198a45141629a403c827b06be07b41f5829483e303e4012842721fa083c0cf81f1076a0edc0d6c20314e1067e07c8b7e830b06140d581ad149906164be81b1130503e611780f900c21b2415c40f9855e061432c865f0c5e0eec1db9089154e2ab455080f90f9a1b1c3f98ab3269e252448985ad142e083c89940f980a6)))) (q (q (ReplayFast.packedGroup 6 0x2a0c14081ab0fae036c1bd8aa3145220d486393310c5e271c50882310e7a2a7205bc08f005e2dc403083bb076a02dc3eb8a9f0d1e195c2fd40b78432018431d80b70cae2a8a05cc7190e3a289a05bc21900c218ec0188aa2813b0ed41db809d0c5e102a04ec09d016e02ec05c8974816f027438580c9131202dc4d840c9811e08640178b7100c21f5c39f8953102a03240668a8b0566288a066c0f7011d032610c806112f60acc4c6409d8e16023c10c8061013a032439f8953102a036431d871d144603344bd40d9805e2dc404787d715162634066c1ab21210326047802f00c228ac54389890356036c079883723364eb429189ff069a2a6204ec08f005e018414680c9150e26240d580db135602744ff89e50d2e198436a40c98e16023c0178b710e7e252c4a9887b23362054764831f07160cb44d2802f00c207741bd8523153225e2047c02f00a600ac03a806101fe295404780c90df61c6c38c871d148e293c50e83bf05b6291426a84ef0e7e29244be894b01b602e48cd919f145207742a6818f0a4616a2064c075005e00ac07f8a550192033432b8a4f0dfe19844eb82e50ca2294410c80610c7629740478b7109c21354277873f148e29244be894901b6244c8cf87b3128903360648075005e00ac07f8a5500a601841da83b9148a03344eb8659149e0efc523853f0962133427280b3149225f406d8165232a0662066c075019229140668a51005e00ac07f8a5500c20ed41dc822105ca198c07c81d3045a218c432881512aa0644523853f0962133427280b3149203d44be40cd80ea00bc01580ff14aa0eec1db84dd2112192450489d7149e09e410386ff22f5032603a80c8811f01d4017802b01fe01841dd83b50c5e023c38c94e0811f18bc52a85d7149e18fc4d4403180c20eeca71402f80c21fe4015c07501f600ac5b88061011e1e243c98a4d085e0eec1dc8427076e08643f386f90e6a1ccc9068a49019a29446ac80d907b62914274918a805700ac03a80fb011e01841dd83b90f9a046402982190f2200bc0948a550eba18ec9988aaf0e361c745048a4f148e28741df8a4501c200c44eb863f03aa08a2018c0fb00ea1f340298061043200bc094863b0e36291c1dd808f02320ee43c8875d155e293c1df8a450e3a287452a9331141200ac1db803081c3293c52a83bb076e09e44eb8031a112198452886cd0bae16ac10586a116664cea017c0610e2200bc03a80fb01c2295408c802b149a023c030842f083e0eec018801d0772150c4ce84eb0352071410c879103461fd41ec8a1d03fe275c52781d51fc900be03a80fb01c229543e6802b011e018420f801d005e0c7c3d387630242061403b899d261607146b981351b9500ae047807500c210c420f83bb0056109c3cb8b710232086476140fb811e01d40308431085e107c1dd801d077200ac21380fb0232047c18f82191d8601dc2a1871b0c761be409487630346095c57b411f84320184047842f083e150c38d812300ea03ec08c83bb07721e4431d812909d607146f640fb811e018420f83bb003a0ee45b8879b0f261e2407d82190c761be408f8077024633742178427241a1cbc39a8523025606b419681951a26128c0a38d28835b26c44cc89b5134a0b8438185510d0d06565178551144504ae512832d134d048e0d381b1134d047e8c5808e81b34d1403a818501f6023c03087890f36107c1dd801d005e01dc06581c50432228c39a872f1a3e341c699814701b2027c69840fb80c2023c3c487930f360eec1dc82850df20b0c56480fb09464d1207dc42f083e4682047c41f003a01dc04740f987760ed407c40e18e6e048a047c075011e07140c2835a811f01d4030801d005e023c18f80e10e361e54388871d16e204a406980fb023e26745238a1d0a5a02ec6e0411f803a00bc06987e1266229ec4d88a2b142a14b405d827b1ef503ee03a812900c229344d38a75152628940d382e1036a21ec99888a5141e09ec52d40e1811e01d403080e1149a269c0d380fb16e2014c08c820d1596031207dc075149a0c7c03083bb076a0ee43e6879904321e2c31d87330e5e2a6c5478a9306c60b841c888a7129a03ec54685fb0c5e1d0207dc6ff0c621cea070c08f00c20eec1dc80fb01c201d40308b71023e01d409040fb80c203ec5b880530fb2048c27584f3041a18ec17c412380ea018408fc2ef025104663978731025103ee047806107760ee4070c79904321e2c1da80fa81b301d4030899d134e26c44cc89a50fc24ef406c8b70811f023c0178061085e4c5a047c075011e11a44ce89a703620d6a06cc7e712a626d448385510b21023e89b808e819b29242a88a5c811f018403a81c1063235044ce89a71336023c066827d04f6264c4cb899505ee083c34b82190dd60b4437087ac819b01d44ce80611c5e0c84081810715922662047c99b06fe05dc1c18997035a26d413d89a50aa240ba03ac075004a109c667822e80eb107c00e807700c210bc1dd83b9005e023c19f834b024601d406683ab05860aec08f8791083a265203ac08f01c20e7c029806106960d2400e807507760ed41dc802f019627d438d84b10f4603643018b7313f606dc2e58d2d1a561e4206cc06100ea00741a4834b006227d438d83b5005e032c1dc84b10f460eec10081f90cb217ea047c41f003a01dc030808f0ffa) (ReplayFast.packedGroup 6 0x4f946ec82d7227a4752196c5a319fe0a2c08184a30f2e526a193c24b281200b475841bf82d206fa190c169223d0c6e0bb895685f310f433892130d3e1b1417c4319a91e50cc29086e70c010c4e1128d7481b306d406c87a8862301bc95a81ac861b51dc717421d843a391a185c30b1ced087610e840d1fd50c2e71a82251c150be60da87a885c739dc71a82e31cad0bce0e882ef80660b9e23e80b085c7388469d8e0a81af01b4338846724a2179c23a804d0bee10f434f80d7036a0b348dc82e324310b960ee81f312c90b8e0e785b90c4244bc10042098206013421d84ad093648d42d1934511fe08245fd42bf82060afa170c807026e549a16fc137100d0b76081868285b712541e741e58bce12bc24e9261087a17dc0f242d7849643da16aceb909c2179a164cfe1009a4e8ca8d8498857f129c48242b985464dd4067802d0902545c56842b38a0a1722157c019274108c633a823082f319bc0bc42ab88123ae205cc0b90bb10a9620484fe852b04e40a58d71240a35ba149c29b01a10a362c3857b1c82256471c42838b461ae2140c677092509f6407841927d909e62d3846701124d0498493c484ef00f40a58291001a0a448c642758e424ed2138c1531199098609880a500ce0724181880b108a430212cd3912181000e1458cff069a0fd430d91e90005095e5638dd08493092497142559b32365469d8d96847338dc7118d3b1c1908de6cb80011c3908b6231822c846314640d640f3827203ca117c51b216908b628c8679035908ae30a913281c301ac0704111908621a40884229899613da110c25f278d087610e8e41071638ba10fc4430f46423210ec387281d085e0a2812d1ba5082e03392ee83cb092c584869e803b00740f241f3803a07ca104c01d1615081e00e8b0083df00743aa40e7803a039a0eec01d21d5076e00e927e83ab007487141c7803a4de20e0c01d24b906e600e86ba836f00749ea41b5803a1d7a0d8c01d265506b600e84388357007485b4033803a00ca0d4c669234e48b486640d7803a1a7c3af80d68347171c43940fb81f60d6a0ced363078103ee07d81948333140c23641959b2602646f5419184ba53b20c2c011082e496c0ed4165a536030209dc4890a6903ee79f80fa8257007421f90eb0a22144c95980ee81f703ec6f58df11bde00041fd910d1bce37a469d86c31bf104a63b6831a8247140c2bd85368243003c954411f87f24bd207dcf3f01f619ec0008dee82330ffc1f140fb81f63ffc6f58dfd1be237ec6f4910d1bce149478f8df8821300f4148833481ff140c2bd946c81f73ffc6f58cc91bfa33146f88dfb1bd237bc1d9910d1bce053c02084710a0a37d42cb93d11b6237b407cc29101ef04c419a40f5925a414a079c66f0a0a0c0c08b81ae81df127c9da40e1a08612b485d94a101dd036e0a68f3c81b31b9c29040d783fa07ec0e787230df1033639191768193007495b9379155502ee1b982bf05d20bc493a92828173007410b821d006502de00e83812349027600e87670eca1f1a049c037160601ca047c0931e4501d6364840a80c345ac06940538e6a13d2018c2c305960e92017ce7507f639a2015c0991b3d0096968910b29a50076047802f16e200ac03a80610062007427684e109de29ec3eb8a7f218e4cc40f789c3141a06ec0ce401d8062023c017802b0af201d403083b5076e007427184f10fea09c426b81c704aa26044ed8a7714e6080c13e864101b6193c89d820914f10076018808f005e2dc4015841f003a009453d87d714fe07bc5d74025811e086401780530056018420f83b507720edc38d853f099a139431d84b10166027416f81ab017202dc078859d220220fc40a89551152080c317802501762ac434780f926761eac1518a2e81770864030863b011e06ac16f862f004a2ac43e28aa2804b0ed41db8273011e00bc0298b710fae0d8c54380251cca39a4733809f22c60e3a012c02f16e2023c3eb8025084e0f6c55284dd052d02e6047802f01ae2dc205bc1ab04c10276047802f01722dc2018c481011e00bc0298b710056027405b84f1006202ec15287d714d20efc54f40bb805607bc11740318432018438c863b00620324538403180c21c640188659011e00bc5b887d714d2279413e8276816f0274047802f16e200ac05d84d701b202dc06680b993121f5c4c640b78902023c017805316e202dc05c82a5077e1f5c53440d9805e00ac03083b9076e1d748df40cd811e08640178b7100c21c6431d80cd01af29a43eb8a70819b018439a821907760ee438c86f90ec600c432486590c5e03e40e9808f05be00bc5b8802b076e032439487d713ca2a9451f81ab04fa08b4104828310be44ec08480d71392159426540c980c21c6401886490cb2086431d808f156227a4554870104fa04ea05cc08f05be120410c802f00a62dc40158061076a0edc54f8a6503561f5c10182a50c5e431c31d89c7159a02e205dc09d0902023c10c802f00a600ac03083bb076a0ee41db84fb0e5e1c443fa82710df218ec13a87510ec60a9416e827d0e5202dc0d580bb14ca2a0c101862f0c9e08e41048a9c81770efc3858a3314c20a0c2379437106a20ec49d88610b7a170411540b792fe0efc4c2409d811e00ac27684d509de027416f82e113110276047802f16e200ac030809d016e1c6405c8a9f130a)) (q (ReplayFast.packedGroup 6 0x388472b8e731bb20b8401d836081773a4c72b408384b2391c13881a308ce004c886820d01124d0401e9229058201b436183d70ce2179c02685f71d724a9c92882f908ea0b5498481b709ce2ca405d815502ea05a40418331016202e40d583e7046909c6009910d1b020966009910d0d8619c433d8287034601b401e8259013e38ec1ff8271088209f43628fd9038e07746e88e411c6238e42898511007628d49f288cf05ae20748c2819e84e31b0c12c80130346027c71d83ff08ce19ec14380892682443401e84491c6e09c4718827b0d8a390499288cf11624c2491982b906bd09ee04f8e3724520b041b491d31e060d7a138c2590026068c04f8e370d8638ec1ff910d007a19ec1438449254e0d7c108803700e606dc40e8e41119e4c9212cc1a30cf60a1c009910d007a01b436183d70ce2361c13883ff088209f436281c703ba1404289851127ca0b5c0cf8259050a0d7a12ccd771b1a35c46c283030262096451a42718d86004c88681a308ce19ec1438089268200f491482c108920f5c13d82031afa09c4125839b05321b14169835f04ff0d3c78193fa84e34434233867b050e02249a09229058211240cf827f1e061b146bb8d831b1a35c4138932484ff44346be844906be09fc169cd832096363213fc67b050e06da13dc1a301124d04009846700da19ec143910d0d860f5c33885e7009a17dc75c92a724a200f423a922901ae0b5498484e70582092c0db8b29017605a40418cfd016202e40d583e71b0d02ee05d81c2836f119c0449341249248a20d1c01302834434896411d891200fc9ad411382721054089889a8027063c36183d70cf60d0423393410112004c0a0831f27a208ec101840b041a00f491482d3073604741858bd3034609ec5dd8bc70d261a5c35a8bd717ba2f7c38288aa8347413c80b906125ba40aa08ec6c300260f5c101814127a2068c0a093d107ae1b0c1a0846726820224009823b041a00f4914811d06be080c1ae8e311c0635e458182131c750506009834126821b0c1eb8203081605046688605036e09fc7218e4d1c0a0cf669d8e1a84ff4d6466880f71b9a36cc13f8e0081ef0cf46da8e1d1c4e0a4407b433d83920c849738dc505fa377a190cdbb060f375417ec131021106de9ac8cd11c5e06dc7b5900f1f6e09fe0988303165506de9ac8e2f1c3207247188e3b0b8e439c1488db682831b0c1eb840b040608ec128814106162eea0a0c1410347027c6ba8d871aee34ec6be414184a2067c0a0827d0c0a38646018dd08283067c6bc8e311c76380c0d18e3681ef08940a04013868202249a084670d8603dc9e880130476083401e9229023b42cc1cd829b05fa071427180ce807b0d0c677401381ee4f440098d8100260d04233867100da494407b93d10d864d04044820d19de0c1c91482d31b7e0e6c185823b063e063c1d9867b16060d3428885130f461b149598aed15ba06dc573870511562bba009c0f727a20d0423386c3063e0ecc224835f023a0c8404f8d751b0e35c46bb83ff0026076c6c14013802605540ba91f116d23612009c133039202940338225007a3ce4043825b002a0144407880900264bcc43b882b119a211c2dd827f264a47c41b78c8b240d0c869e884670ce201b49288501076604ba0edc7a3160904be6e88d791c32380c09780a50695047607b93d1041a0d04044934108ce19c413e81691e72021c12d8021023a0bfc18381db013e32c2183c169010e005421e922906220e6c1e8836f09d247d20edcd791c6e386470191030392521207bc43d06824d0423386c301ee440412881db0c0a0c1c723823b06160c4e77a8bb8860f0d049a0843d08ce03dc0ed860522021b0c18341db83b60c8207bcf3f0d860d0410683131c8e0cf413e80f71b7d0cf6361830b1c8e36047058e211b7e39cc19e829103925044881431388ce19c403692512682067c1ab827d24960c1e0cf825104760c1c04f8d771b0e0c4c6b8830317710c1e0cf82511ba235e409a8306833f067c717435787660d5a1bec09f1c050d5e1af82510476119c1be919d06ae027c56b83131b0d0df6233867100da49440b4851f0a3a021c00a82f925660d0e658809f19b10d06361912d088a44049e8818906f60f5c101837d0616102c11d83411b7e0d0c0a58ade86fb367412ac37d04aa369a1bec0991c76386470191c91b6d0dee79f912c86e700ec460437188820cfa109c5c704250dae04f8d7c86d3027c01d82e11c5e38646e8836186c201ca1b3c24b29250d965638d8e86c706d48b4435b886e0d6c30680a11b010d860a9881a81ff052c07f435f9b6e027c6b7435d8736041c8fa40f79c1600f407b426180d209821abcd791ba238647018e37014a14141a5c34b25fd0c1e7178dd1060e38621a6c063067a382c6ec8e211ce6440c0e480a50a0a206c404834ba522257a07cc0f91b2a00f46c740f9aa2a36546c780f91b2d09f6220851503b9003600680c084c300f40e4830304c2029413e43479c6a02546f94343aa3e41721a0c4452202391c7cd8019006a36fc19f80f71c150cfe28a91dc81ef0a4471a8e2101ee376219ec039006e3db219dc44105621c8c3ce8548866b102c5e44331960604d47ac42858b4611041458103065a128c14293450816456c47f83cb21c10cbe7058ceb19de11043388e2103ba140428885150a26) (q (ReplayFast.packedGroup 6 0x1ac222926b02523bd456d8131010503868fc80e081ef1b0c07b8f3f020103de0158e0b020238840e48e351cee39cc72b90df0b8e216c45b90dd01074d646df402b8d8603dc0098e0902024f4407b8013047639ac7198225005603dc0098ce71c8a020c33d82870202111413e81dd0256375c0948e1f04060c0c19a40f78d8604049e880f7021203dc7088101010619c4a3a806b08be071c02d8e0f1b9a381470083030b2e021c79f8db302aa381c098840102221b144678a351c2d03de08093d10202020c338947501ee08b404c81890b2e03e2116c101010603dc7178e3b045a10042cb8254845b38c402392ae81ef01ac222926b0a0219c4a3a845f00b608b42cb90fd04b6090479f80f7080209fc1908e1c81ef165c12b80f704ff3d047214257877a03dc19e42419c5e374470c8db7060607240988ef7048108b67268ddf1c76389c2cb82fd1b8907462678d60832b133c1fb408382024f4404140e78f3e1a7a041c01301ce020c70441058eda0bea041c101020a039c0ca8e0d1c0a3654701844503aa37343628e010106385a0cac0e70202041422281d500d649ac9df81290d8a0ea470b8e0d1c0a37347018e010ef60e241818c570d2e3002082c0e7020a04266ca80991c0504160738e0d1c1e15ec22f867b050e040402d8e030142021c6f3815502d204149ac8dcd008e36cc4208e06820b334413f40e782024f4400980e7020a367c04c8e32820b040407380131cce38cc7228e1f014203ec9ac8cd11b7a04246eb40e78cf60a1c08084450ce2117c07381050d8606248808b75057206546ce4105820201ac222926b01ce145c11681d50cf60a1c02d817f277e22b4361808912e215a49d493870df208e4a2783f90cf60a1c0e8810504ad08e671780a11bd9041625480eb05a20a8408280ce834f38dc717814b1b6d039e08086c301ce43fc201944681cf039c0808445034e3674880819584aa094420080991b4d025e04b80a10329074672c8e81080208e20d3c8671b35039e080867b050e111403581a703a2011c13f80e683a304040d3935928ae0744a29830d04ae094411293891c4e377c084c14b0211095e07b8e3104ae36da0e8c1a728ae0404035844524d60c6411d89710236016c22f8ccf247a1b1420880d90ece1ac437b83f704e22fa426d8beb03a218c45f341a7a8ae04042228cd122023cfc0d394530fc608947188db71c7237ac12892c4834f0404035844524d625c466894570476046c3628411075216a45e68ae517aa069c1918dec84e3016c138427f82fe016c035844524d6117c9ac945d01120b0417942718dee13541fb42519c62100471d417782ee1f0c2b841d1979a2fbc5f68beb0f9e3f8a073c05b08be02244b8825903a2039a097c14b023904060808e0b025e04040098e64825f1b0c0974153a48649aa097c1011b0204bc0a982510f462c1421b4251a25a04040a9830b047611040ee81011c8e2af44b8811b04a20c4a0a9c10102a6360211ac6b10d19054e896812f087a00e4080845f00b605fc0ee850119d639cc71a82351bb204dc039881b21aa054c709808912e2333c914815512be4db46df80a300964d5a0a9c0390202376409b80731036117c72381531c4108d60808e352782384a097c1011cae04046c0812f157a04046ec8e35225a449c7098971038e055473a90b9223a36fa097c1011b02040473b8e731c6a44b4709897102d238841388dd88203004c0808e09020204bc6ba4101802604040e0c2851afd0406361812f1962117c080867b050e361c11a83f90802070211ad12d025e04046bc8d8704fe35f465884410cf60a1c0ee85130a2208d213fcd3b1aed07060e08d7c825f44b408084410cf60a1c0bf81dd0a261444097809f046a38c2097c101088207742808abd08be0ec404f860d025e44741af41c1879a4abc24f85f30bc2005c23f81c0846b4acc1e6410182020df46ba4101846a040404f8e36820344b411a803904fe117c33d828700b605fc170857b0a06027c306808912e248f4667922902aa05a412d8e191ba204dc4af88c100e60d7c0cf882102020a6c87790c9019d0be604f8e3a85c715ac1fb42e1846a09fc170809f277e1832170c09f1c7108d611a8d8285a712cc2ad423584fe44b411a94571b0d08d613f912d06b64efc6c2857b089625c40b48d711af2055411a8d7d087a100c95693a928620d7a15ccbdb0806005400f87e484ff09fc0098285813e38ca13fc0131afd09c609b81c9271509662a78086846b100491c8d3b221252b476541b789a642c20a3d0dd11e204ea089d0a3215e458c855400d8522051c006408f811e3b7482c408f811e3a6404c8ece811f027c04740138026044c0d5d10d06b5044e361811303560f5c10182e28227044c03680130d860f5c22480fb01420d6c7018e3b07fe38640d58e31247622bc88490d511a254a471b827d27a2071c6e88e2f294638e20d5c01303473cfc1ad41138026044c1a38da082270f5c07d80a1012d020e12e83030225004e36183d70026074c88682590346020c6c08285065e36fa041c1a308ce004c886820d01124d0401e92290582096436183d704e2020c125839b053206ac101827f017506ae009910d034600f410686c301ad020e13881a308ce004c886820d01124d0401e92290582096436183d70106080c05d8f031c8e) (ReplayFast.packedGroup 6 0xa641a8402788ce2aac3b6831d058e09ac9b8401d805644343498691005617d4560872f002e178c009808f03ba490c07b812901c645845608bfe802f1b0c00e80170047449c0e3401f966a46e417890c51719005e0158017221a083200bc01d088200ac678845f0ce20184041802b003a005c338801f034a0d6a00fc02b00c2009a00bc01d005619c401182d70d8a005c00f82bb058a0e9200fc02b003a19c4030844119e2117c016879d0f1a3b0c77d801f0df100b600e85a3088200ac0308cf12701005e0158023002e0af416280d9049a0b8200bc2190056008c06c801d08821b1455e845f0ce2168c00b81e9059a07ac0f0828b009208fc0c680ab0062070c99687672975005e00e8023005603641268061002e1e7425080e724e200b2073c747053e1c9200bc5a3005619c416b806119e23bec98e80170052149c0ff82ad253a47ac0e140d9805600743388061088233c422f869f0432020e8938ec280c30b2c0304023805617d400e8cf10ce219ec1b682570045018622f8671059e05fc1369384804f17d467880239df6449c98e401f9146009c927401d805600741258cf10ce2008c030801f0d3e08643cf878f01060404264851729e23f7411e8312810719c4015824b0d3e1e3c3cf821919e20b0c37c851701cd0186011802b003a007c03080d8803f11141ad801f0b3a008a00fc023005600741258cf10ce2020c0a0869f04321e7c3c7801f0203095c37c401f88be132428b856f1fba15b400f8100828300740a0806180c200aa0a0c02b0106008c06cc20d225a05fc1724083888a0d6c2228023084244b490f86b52479017e01f803b1add00c622f805f07de00c2011c02b221a0074106808301b2008c362845f225a016c0a08b3504b105060bf845f07364b52089c2f10155008e0158023221a0c92011c01d0056008c030c04528cd008e04180d900461b1403040e78ce2449c7ee40d9805600741258cf10ce201bc9ff926b04ae147428f820d24864f9407340238056007412580830d8a19c4011869f0f3e1e3c06980d924d6148423c94f1061a443c1b38d1b221a00b206cc0170052292c0fe91b92659008e34780830056007412586c501b249ac2fa80df00462bac07bd1610e9e0d4415e876d0639037e0a0802a81b3005c0148a3914a5020e34a808281a745848ef81fa810719c4015801d0106034c12b8299088a08641ad845f072a0c62069c6c5003a00ac12580d315560d52069c44506b600ac00e824b010619c422f8219053202ac3488d1b04fe111410c845f0571020e348844500560074125845f268607ec04182f1047a083c14b40aba3720b3411e90c5041e1b02041c01d0056092c1ac406196c23902018d271098e0b4200ec02b221a0072011c6b525c21d9a00ec02b003a17d4678867104321a4c348868f0046095c0418cfd006245dc893926b025203da018c023003a1a4401585f500620ab40f381f71fce0b0415e8049224e0d6c0e281bb24d615840c6404980da016c17781dc8063007434786910d26449c03040238d8a012401886c500920074349802b0752441c01193192259008e06f802280c349ac0948060809301240bf81968093007434786910d26086401580490042009c055926b27ca1db4030829d005b00b4896406197fe038a024c02b003a0864349845f00460a7406c40238092034c030937500be443c0fc8023036d03de07b80e281bf00647fd40d985720d6a041c06f02a500b622f8087199e095200ec6c508be00ac893801d0d2e1a540da926b22d24d0c896835b010e4efc06c401d8d8a007406f91b9220e00b422f867b225a00f41ad805b010e48f404482712806063c0b486b519fa18140b9808281bf295ca7884db00bd007689386c508be00ac1ad8113064606cc089802b08be0d6c106801d03f6346c176827f05710076089802d064233f4120802b01be0c5489680e300b60074171432186420902089c32b048200b4362835b06ea0e9417a912d01c648f49df81690d6233f437b83e70256100c089432186420d6a195c35b038a0c96138912c86471a5c34a836303f506ce0d98240864305a48964319845a44b206cc16901b10c4e00b802903f90c3623c847509f10396072803285e72d0459f87cf16790b9e1798c59188e0cac629417382e62cea00ec06d0d32007417381dc84e3016c22f90fd0d6209c217ccb4d228a2ce2179cb4d16560ca458f42e3962a2c6c5928325163900b6016802b053a0d6c10c82e188be19c412b82b9a5aa44b2150c1bd2916071214dc3830139044657c8aeb02210736a7c81738b6253f45bb410188be1abc17140e3833e391a016c0e30202038c338802b0092095c1ad86c5043200b40ff9107020606ea016c049005a0734a3740e386b6038c0b9912c81c700ac07186710092095c1ad86c504320a6c0ff9107225a086422f805b247a1ac43c283f7019e13340e2429b805a4f62142c04900de02a46488f0284ff1cd4a58425788be05fc5ba42558432117c91e80890d6252320cac05b032a1bda120c971225908b6044922882273bbc089907a82570be46c34101914244b2041ce5301060402088c0831ca5042626684e107e1040658a8b23163a2c94a168b1a81ef2c1c5788af481073a1c0a681391d7500ae01580131cca1b0c08093d10056391c08080f70ce251d46ec830b0476))))) (q (q (q (ReplayFast.packedGroup 6 0x101c00f401d80ce0072018c465017100b699081e480571104477402991060322011c40700ad007e9b7805c803b0ec47d64017880a2bf2009c6c500564434011867b0026005c018801d0056007c34b85f7009a4a9c8c881fb04020bc404e82cd23724a1a00fc67b0026005c018801d0046049c015801f0f461a3c34b80270816441c7358c1f298a306a00fc02b0cf6004c00b8031003a44b4036802d0d1e008c23381270ce2009c20580490d2e1a5401481dd03e6027416691b9003e02ac28b808c805b005c33d801300620074896868f0056008c233806d0ce21a540ee8abf022600a634b81fb06920c8a011c02b221a19ec009801700620074011912d0d2e00ac33d8013002e00c401e80d6804700a4011802908c6020c33d8013002e00c400e802b0ce2009c205808f00da00b402486970d2a08c40d6851700c20b348dc809d01561be4a8d8621210a44bc9a190fc81571a5c37290891836307c3188c1c813b0b0c167823c811b1be4a8d8621210a44bc9a1867c80c3102c5ec8d1b06b6421433e402da2c246ec8a0871106ce07ec3d4869d03e500a6015910d005601847ec802b00c2179c21e867b0026005c018801d0052092c9088761005900a603080290026005c0478467005619ec00980170062007433891b901ae4cb416180aa80c319ec00980170062007434b867b0026005c018801d005200ac0309141004e102c8dc8c1f181e4cb43eb8c228053020c33d8013002e00c400e802b0ce21a5c0fd808d10964eec04e910d005102763c687a321760b241618ac880530d6c015867b0026005c018801d0d2e023442580291d72179c34a912d08ce07740da84750a420b5427481be811b00ac886912d010600ac233867b0026005c018801d0d2e07ec8b08d1b081639ac5ec908521f9020e33d8013002e00c4347801c80630a1c6a9401d8d8a00ac00b8083003a118c0098671011a075406f81f30062069434f824b220e0ea404e81750b3a4c9c056840b0bce01349539219019a073c0ff40ad84960ea48838eb901b100c600b802b002600c204eca851582468c17a86e5015a4dc2046c083003a118c0158671013a034c17886910d32007c05581750119034e04e84210106007401586910d3207ec68d82e929f60eac0ba859d011a487a05cc17525d9027600b84450026023a041c6c5003a005c015867101be020c20585e70bee0b5427481a5262a0d6a041c02b0ce202740d2835b017200ac04e80df010607a40734083803a05d48dc84630ce252642bb80d301060bac35a8b5281a700ac9a192fc817300ac338809d034a0d6c00e80df013a034c34c81d50056092c33881a51d72005c00980b922c20366a4a825b210a39145ec8ee3207641d41b98fd48173037c00e809d017200aa069c02b08c6005c00981fb1a36458487e90850d6a2f64575909a8177167490f40b9a4ea4bf204ec02b003a037c00b80130d2200c667382e4805b0774047401d8d8a004c00b802b003a3f64013840b006219c40168e6b05ae02740478467007a0d6c0718d7f25aa19c401582d708821a7c13e81dd02520b9c0f4829d23822d2a04ec01d006200b48b084410ce21a7c01582d7002e3f6420580d880c3422c774809f1c8100c6886802a805b00ac00b801d0026023c2fa85e3088207746738efa803b005c0158671003a00b4205843d0bce449c01887310d5e1acc04e951b0f824862018c017005600b420592a70ce200740d2843d0d3e092c89385e709d2129416a804d0062004c03080cd220e49d415789210172023c01e8d7f03ba490c0d081cd07ce426a030c1c506b500b6018802b0ce200740d2801700263ae4030802d06ee1b7437780bb04962d94542907901a6426a05dc02b0ce2069400b80130176023a016c061006200ac338801d034a005c0138013011e03dc23382b504962c6401640f78ce210ac07b82f105d207ea07bc2b501560eac116873317b2356a046c3770e62119c35a808d16a60bc468d4061805619c400e81a500c244b4036846701760d6c9a08699013902ee04484670d6a43f49a191c71a3501860158eb90ce200740d28017004e004c030824b01ce023c01e835b1afe119c044934125aa0a7405d40e78056092c33881a5002e03660138013005a023a05dc0bb013e09ec71840618026005c0158027003a00c433881a50856036403080831a36023c1ad808702d20442030c01d0062004c00b802b1d72036421594990ce206940fd91b9059a02ac047835b01c60bdc0308bfe81b310ac338869f0056069400b80132416020c14c8d1b011e00f41ad8ccf0459034e771908f212e41d48b1907081070bac05540618c0a0bec92086f10dc6132c29e4031802e00ac018840b09ce179a018d161005619c400e81a5002e004c018808f08ce022452b9275174501260959086806300ac8b08671003a069400b80270026023c2338031049600b6016824b0d3207743b6811b05f646e493a906c8063458406981fb0e8e02aa013c3f91d72080a00ec02b221a00ac2fa85e30d220074013802b002e17dc101840b0026023c01e835b08ce0ad41169319073600b617380e2804f005c0098671011e00f40ee9243004d0076348801d0d661ad4896806d05363ce200ec6930d22004c00b802b0bee0074101840b0bea178c338808f007a0d6c23381dd2682490c11680270222) (ReplayFast.packedGroup 6 0x28d205ec303081d02c6221915d28e21c6c2cc850f00d6118c0d8920d036607ba029c0690a0e4d7a007c0bd1c3100260048f3f1c610026718800f1c6e10ec66c82191af244b41ad80090026119c044934103fa38f43d78e391ba202c47188053009a003c9578e3680a70d6c896800f1c6e002423387af1ba238c421d81fd1c72004c71e9341011235e466c82191c06014c058ce3305060502029c009002638f4350912d1c6248f40b9825b03523862004ce31001e38dc004816f1fb238f2004ce3f089a0d6c896807d1af238c40078e3719ae334c701816f1c7a02c471c80531c66127ca2492e9223a168c71d8dd106be4ecc1ff860b0a0e38bc8ea8ae3241242e40048301104620740ad8223044e099c2f688cf0d5615540f54053801e38dc1ad816f1c7a014c71840b188ca521c3d78e191c5e02c46e8416f9c7e11341ad912d1af2018c718800f1c6e10ec333816f1c660ecc24f932282df11844b893bf0f5e055471c8dd121723e446db410d89920432011c5a312e205bc02d8461199e48f4221806b0672101c30e8617162e065c35c930927021d340f784fe803f008c00f41e983d203920ffc74d054907f6036850f292a06e444c41cfa79a231a058c0b124a9005e00b8fde83770ac4255827481fb082488e40b1a1ae22fa029c219093e4abc20183cd0b4611fc2f085f3093e10f402993292565021e28a9316801f38c479f800f002638f47188d79010e37442828137225a0d6c05893bf292a38cc12d83b3089238643348ef322ae206c002c00500e502c66bc8e31001e021c6e881370a0a018c0098e3d1c72112c2bd80b11c660ecc70c86691de64bdc40d83f900e600d497a40b1801e38c40fe912c810f35e403180131c7a148c896846706b605a44b880871e7238cc010825b0766112470c925f0cd238e4281944d22ae206c0028073240a0842007ce311e7e003a016d4671c5e4434701819b1c31003e71f844d1c6235e4031912d001e38f4333802d1ba214141ad80b125fa4efca4a8175002a38cc12d83b300fe43440e7892d0c16380c7a48e3b0f6217c42ce84092a260f42058ce3f1af244b471e802d1ba2141409b835b00c638e42bd80b106be075c71983b30486073c5b688eb1c060fe41ff85351c7612042ba40b19c7238fc71e813700c602c471983b3039e056470182bf1c5d02c62bd85050cce016c23090090f6639044ad86ce805b44b471f835b02d225c4719802d121238e2016c35b0cce35e40318523289a206c902821121d20d7a007ce31225a35e471f844d06b602c423293bf02ea52541878e3301fa3744282800f06be38640d788250125003e6e88505277e38cc1d9949504b6336470c800f22ca38bc0168e0281fb44cc66340b19c620d6c8968d791c7e113471c81bb1ba204dc0588e33076603f41af8e190cde058a07ece3f089a38cc2bd8e31087a02cc9678103244e4a9c93c8e3b0b764fcc70183f90c1607ac07b819911aa23343838811117625a41ef822701fa2ada058c57b06b6148c91e897102aa05bc3dc835f286202c20ddc5030af60d6c291816912e238cc1d992050422386492c92a1119e23ac0f5853510da38ea0a8c04d17f617e426783d0821352541158cc6819f040c85e911f037a06ec21485a702a243e406780150211075e22581d683fb11840fdc05b046a43f20a2c1450272372a0f0c1e1207d07e620180e483ef35ec6b88d89024235da0e7c039026e073a0f9c08d23d9003e09b850500c6003a0f5c3ff295d003e3378303001e52920f4c3ef03c1079e8e881d88163118402d806d27520fdc202934b0bfe16cc37a9433035a02c41e4803283c310f42f981e080af0bec3b5805683cb100c16d40bb8a36331c93d80ba83c3498418841dd88064ea20ecc44b0af615720ebc57b12e205548f88901108e12cc46981052751066e282866f00d222fc437800f1119051e20383ee825b029401f8505025a051c86e87bf0336445a0eac4b90ae1073e6ff935c839b3bcc9ae41998af606620afc77f037d0036158941505520ba437187ca8013141c1d9803924aa42e48ea81631046206c40f815f060a19ac42d8811117620bc00483df08de0032069c7b301a5015636a80130da5002630586470c8a0f7c85f86ff096e002402a86df03ae0a3c44741c5807221720dfcef3123e448a060c53901820ca40dbc505014a47c48618539017e030461d82d9112a20e493b41b587360e5416840e587e24fd407241b380923b920d2c507029d0686052940a825f15ec281812e832f25c492491f2831b3bcc45741739c7e3cdc71d4153880624aa0a0ce2f026a141c22583b3024f4f4c70c411b806e39b2089c5cb2a1a4b42088c667004904161fc81ca81c7096c0714101813e362207bc1cb1e76048a07ac457295203d2073d3a927ae13043c540e38cd216da06fc81b2205036604f8d84815702ac71f40d79bba38946e182fd1c1d034e12f808e819b19bc12f92590f410326230805b0b02115c3d988d5119a1a942f688e90c0e3ecc1fb841905a502e61fc892b046502b66f18e2b05fa3722055c09f1b15023e337808f280d02761488ae3219e0762047c9370d5102363378d7681074b2ca3d406f88b60724337826522ad01862d1828b02060a74150405d82060c9a02bc1050c0a01bc0d640138d86004a024c59b2a1500c625f8030803f)) (q (ReplayFast.packedGroup 6 0x4bc1fc891d0042005406580992a3e366c6c78d910342365a065c103221a032ca0a84fc825f3fd409493bf001e111404c951f0312440405c412986b6004c0558013025244b4230805b025e1e8c47c86f703a20fda097c00f002604a48968059013e36144b881691ae248f412d844d0762067c6bb80538cde014a094c00f013e44b491e89711b064efc12d81691b0a52dc2bd812f07f210049d486f7025612cc30386c9025104be007809f225a4efc6c28d8312e205a46b88067076207ca094d0070f661752086c44100d6117428781ad0ce608c42cc8e8d042a4834086400d99a20032093c59d22364be4093411d889e0472093cd831ae235746b7411d8896369207fce1f1c1248246de40f1828a085c6f640d5826a201a067d1c11ae204c46b740c38272052c6d740b986ca3642043cddb1b8238349048e2280f7375c5638dbc805b1dec07b401f9b0635ec5638d6e801f002406a802d0886003c6e8801f28fa380c70c81c9010e38f47cd807b00324c2c17f834526aa4edca34408781aa4f4400fc009003e030c00f8deb1c5e0354016800f1ba214542218013221a38fc7018e190b2e19bc0e48db7067604f41488f9b0032005404b930b010e527c0bd82ff24f638e43138461048e2c9c5908e3310e2155c0d7401f81aa00b40078dd108863e6c00c833e801f00b406a8cd900120ef410c80b90466094400f800e8007110c001947e817302e4007ce390a0e112c06a802d001e51f470180090b2e4f446db80011c7a38646cc815d118502e600780090172030c007802d01aa165410f40b9805a002406a947d1c06110ca43915d1c7a1dc4748400f8172002400780c38002025a007c0b91bd600b406a85971b6e38bc009910d1c7e003c70140b99c5e0354016844300120ef41d885972a423e6c6db8e03002a00d409880b9000238f46cc844f01860fe41198251123a4aec71c8e3f02ba4872061c0091c5e035401685971b6e110ca908e031f3600d405c80011b3238f409880a5043253d48768e3f115e02c486a89471c7102e61488131014a00b406a80131c7e386490488bf1c7221aca38882f197500b606a8009076238dc01680011c7a366422780b91c72140c08e8009005a000471b80b91c72140c2bd8d99089e019471e83b11c5e1dfc0678db70912030c98240cf81fe374400480f1046602e471c802d1c7a38dc281857b0002025c06a8cd90432040c067818302ce05ac24082850a664fbc70140ff9c6e02e471c8503005a38f400480011b32113c06a83b101fe38bc08ed4ff1c06333470c40ff817238e4004802d000236640ae83bd01e2094411983f91c6e15ec22780651c7a0ec409c82b302b223ac71f88e90a121862078c02d1c7a02e471c8009000236640328e37076247b4061c6691c3102e6004802d0002025c71e8e37077a0ec410c80b90466094423594591fea051c71f8dd11b6e37fc47586b6817300240168001012e38f471b80d5017237449818a6f1b6e0bfc91988b7116a47bc43790ef018653fc70c90a91c05030e71b80091b6e12240168001012e38f471781a70efe547429d828d1c7d02e671b8505001200b40008d99089e38f41d880b91c5e04e409340b981aa002401680011b32113c71e83b129fe380c70c818d21d900b671b80d500120ec4009910d1c7e380c0168e390a0602e46cc806f80de386205cc013001201f405c80c31b6e00b471c800901aa443470180411c6e03fc9628dea81874d6406a402d802638fc22680d5221a380c2228e37001203c404b93d1220238bc0d38db70522030c1fc8233123a3fd400a802d1ba1030e71b800909124f7c56380c31c823744076859f260d03c60098e3f089a38dc06a80091212374401680f1002a0fe448e823281e3004c71f844d1c6e0354004802d002a010c96995091b6d03561ad8009018a0024009912d0172004c06a912d00b238e471f80091af200ec66b8cd3076203c472085810f6628d436988cf119a18bc40e88b107860f14240870b0b4633a49d98dd11c5e141c67d8135249a4cbc23788c481e3004c06a912d00b238e42208d7900121e5c2d294731ba233fc1af8b0301e238bc9c99361090203b49e440f1814a004c71f80090762058470c4059a5fa2264a4a8059246103560098e3f1af2002471b912d01aa38e42bd850301e239043d9811d07f208cc37b93a9247a181c259825b200d047671b80131c7e002403183b123da19bc70c40f180120ef407886c904a103c671b80131c7e035471c85030af644b46bc800901e2084408e835e81e3004c71f85a70166040c09480f126023742078c5a70af6004c71f818f0012018c66b8cd3077a0ec45628487090647b4335866d00eb24ec41a80f100ea2aea094c57b001200ec4b881691ba204dc46b40d5a25a113400483bd277e05d489a80d51c824f7c6db859d015d035689692fd00b2014400483bd277e44d47198d0502ea119466c82190b3e48049e2810306be48cc6ae88af1ba222ec06a867e80373e6c00d80150886151c2148ccf21fa09bc10d82cf07a9003600987970b4a3a342a284290252333c87e800d04de086c17386c9032a102a07fc44527a2440471780ff19a23c9c0978efc81ff38bc0ad8f5101fe3f120adce2f0026056c8868ac71efa3dac0cd8f70828f11740a38e8e82b7113422590668283110c9b540c98192) (q (ReplayFast.packedGroup 6 0x387ca03886b105e2164a338e45278609dc6de4035801a003c72a8f1f003f0704006c01f1e7e00340078d9c803f44b4006c00f006a003472f8f41001a003c00494d5001a007c745800f1cbe00d474193c319a2371c0eb8de0803f003c004800d277e5352006c035050e003400980470bd2007a006c035009e443400780131cc2002470e825f0082396c226805b1c0e143404786070f661bdc73183f900f2165c9e8800d1c85013e01a910d001e39640208e5b0012004c730844d1c0e3874a03850d10de181c46a81050ded01060078009277e01e201ac00f0012040401a801302a500d6007836b00110096202903f0c921bda00fc403275213043dc843d00b6118403681e907a1006e02780e4801f02b400f801b000200946d18443001e36ac03b8015006a0fe420083fb1b4e400c6cf4035803600046d480251b46007c22195211b2a172c03b8035077a014c7a24025801e006c0008dab077a00946d285031b5204741d880410802369c3638dad0eee06fc11b4041803600040128da51b52140c08e83bd0762072c467854b046d009600f806b003600046d4800f1b5601046d184430362199402f8d9529a2078c0128d9e80bf007c00d80010082368c65a800f1b5651f405880968083007c00d80011b520ef40208d9f07f6017c00d80010082367c1fd8449012e003c6d583bd0762366c2ce8061017201d64ac851b02da0c6c44f40619b524c0c6c881390a0a4f4c11b40418036000400f8da9001e36ac1de80250082017ea7f8d9529a2014e33482368083003c00d80011b56009404b8da9197232d46cd86bf0efe36542ce84c328b23fd4a7881771b4e364405c90b30b8604e4282819d09020922012c40128b2369a007c01b0002025c0078099004a010400d800f0002007c2268da500be547c22180532a4236446ca85a31fa6044202fc01b000200946d28041003e11341de850300be01a411b405f8762017a029c66700020ef41d880670a0e4b7c4658d9510e251f46cd88f5046d009600d8001012e003c04c80410cce007c029947109020094221801b000254846ca4053801e026402086670036000400f8da300c236449818d8f091200946ca8ff51b3e0fec184805280c3006c0008da30082007c22683b100ce141402fd2df24de3654029d4ff1b350106007801b000207b200fc0c50037004c029801b0156443470a801f1d0a4f442cb800f1ca23724050809901f636ac6688de305fa38aa00fc05300ea004c029801b0156111473783fb001e4f4488080991ca237246d58ac719a2378a00dc053003e110400d804127a23e6c007801901420cfc07d4041803e006c28a835b1d1a44b40b492eb1a7e008404283790b4624bc44f401b803e014c02093d1221a165c00780a1013203ec02f80610036366c6ca8d8f05fa365a00dc041003e003c02980a101f619ec14385a323b2004c34586970d26006a030ccc3197e373c2388dcc80bf375c72280871b3d010600f801300a60ef41ad800f013e44b40e0805904e635c46c285a3008204549d9805f09020f0c457808d1c51010600f805306b6003c04f8013296a44b402c8d851ae2141c1d8819f008235bc06780a5244635da020ccff223a1e5c030401f80a601d4020810b003e4434029800f19a202646cf8cb3196e36542388d968083014c020807581f602840074041803e4434222800f27a2440404c804107f6030c03a80b91b3501d600f93d1088a4404007910d00820fec061807b0026014ca5a8074818744346ed8e491c1a370417e8e2280f70fec03d9233221223440e58e4b158e377203dd10d0026014ca5a8db91b6636bc0cd8db480eb1114880859d02ea4bf4a4a861500a209bc1c08571243e12cc28083e1117a22c492c81351c4501060298e671bae39147048dbd00f6030c282804105221224052846b02ca04ea00fc01300a60ef41ad800f003e027c89681c104e6360c0168d850a06072c46792591aed00b60b48108803f007c029867b050e0ef41d8800f013e44b401e82731b0635c4033802d03e63612016c46502ea3414093830f0369007e0098053296a19ec14383bd0762003c050809f06b6067c1398caf1956360c6b88ac7003e019c2828139020603246c2857b005a47b407b81991b1a19ac336877d0906169c03a40c986b6040c01e912d0b3a11940ba92fd292a34140e1830f278a008400a93eb1282175406885870b99021e9109359221a03fc73440538026014c0438dab015b0264007408782524f4402981290026003c72880a1221a25c46fe8e1502d24d64056405382524f44029809700a6003c043812908c2028411c910d0b2e05ec6f38db11b960bf46f44053801e021c094910d0132165c7cd801906e2014c07c818880a7003c009867b050e021c094810d221a165c1de8f9b00320dc406b8015089a0ec491e892b04b60fe40648145019605148868053001a37920a2d10d1c36003471640cb9c0a06946e940878252003c06581451cfe0284a8f8df527a239249ac910d19a2021a0a2c12927a2032c007844d02520ec404c910d028a36946ca8503029e365a0a2d10d0142004c230805b12e2055449588f907f20fdc259812f1bee4d6466880d6825f079c0e540d781ae392a065c12927a2032c0978096826b48cc6da412f8026117402d84c311f20fda065c00f02524efc2ce84c31fea) (ReplayFast.packedGroup 6 0x22dc8f792a28253516426180870b86437445b91ef1e9e01dc209822f02aa1efc047412780d6110c0d84123a45a448a06dd0f101b5047e0898084823b19a404241198082072406440839c22501c04140e183e20382086c133036d042e39a815081cf05fc073410988a65272018c5170061001e003818481230244030410588860ac438e872328d10406a90804e8013002418540ff80120d1a07ec009043903ee0048ef481f3002467740f78012391a077c0091de103960048f9881c7002473c40e18012418a06cc009209d035e004906481a3002485240cf801239d2066c0091cad032e0048f86819300247b940c580123e5a061c0091f3902ee0048f94817300246df40b780123e7a056c0091ecd02ae0048f788143002473d409f8012417a04cc0091eb1025e0048fba811f00246ec408d80123f02043c0091ced02160048e2081070024820407f80123e3203dc0091cc901e60048e7280ef002473e4069801237ca030c0091c69017e004902480a7002480b404f8012382a026c009202501260049022808300247b6403d8012409a012c0091b41008e0048f411cad005e0048d80801f110ca39400d891204b2004c00f001a002400b80231caa0ecc224809f1b3a01e46be8cd11baa00947308467007a39647cd9221002a011472d90fd1c0e141c0718e1c807b005c00780090132003433d8237001e005c0068009004639541d984491b3a01e404f8d7d004a398401e8e5b19a2375428280670cd206fc8f6877704061b1c731403d99a2375428294951c3a096c33492a922ae390c0e494ff1c0d009600780170012008c72a8d9d013e35f403c8cd11baa026422483b3001a19ec0128e591f3648840228e5b1c0e141c0a78236804b0034333800f002e00240118e551b3a027c6be807919a23754033809908920ecc33d8505119649bc4388e4329fe381ca0382368047003c00b8d9d001e005c004836b0046117c012800f002e337c6708009001a19ec03c934123b202247cd80450506094a011c00f002e36740078017001a0094004867b013e01e46be8cdf19c2008c3674025802e003c6ce8017001e39640128009007a01041b5800f002e396c225805b001a33446ea923d04b638740908e4329fe381c95d81a91cb90106006800f002e39843338e5b089619ec4b8923d02aa096c36787390966076409788fd07f217b469c86f6807b4efc012c017001e01e40044017801e002404f8f3f004a36140078009225a01046c18017014203ec02484670f5e35c42838089268235fc22483b3195a00f400680fd05060d7c6bd813127a635da024cf3f0082360c0128d85002e35fc22483b3001a19ec6c580491ae2019c28392a50b764e7c3674049801e002479f80411b06005c05092e901f5010679f80170082362c0128d850a0615ec6bf8d7708920ecc00680690cd206fc97b877707fe3634363812a80833cfc0128d85002e003c00480a101f600340208d7b0efe249c49290ef052a048a020cf3f004a36140078009002e35fc05080fb1aee0034333850308920ecc007800900d2097c0668119037e020c6c6812b0ee23392012c0171e7e003c004912d014203ec0ba949508ca0c3c0128d83087622640fe9230804b005c0078009014203ec79f912d25fa014400a802108ca05d418794951a0a35fc22483b3195a00f4893800d008215e42c38d8d0a1609e40838103005a02dc1af8d711aee544c01288131ae9010600b800f0012028407d8f3f225a35fc224800d0cf6010405d81f68083005c0078009014203ec79f912d25fa0054010846502ea0c3c6828d7f08920ecc656803d001a06d492f8d7100ce14140208d8b268252246bb835f0cd23bcc099811f25ed010600b800f0012028407d8f3f225a525412d92fd002a05d46bf8449076600345b6807f07f224b47a4859d0f62070ca8981d4804b15cc2b885170081005e1bd800d247a096c01280171e6e361c6bb81a91aea013402492af1b0501260248025247a096c00b8f371b0e00346bb81a91aea0d6c4b881691ae23614225867b03ee075c15f8d6e802f0094006867b1b161b3c02480251b0a25c41ad8cad247a096c0aa817f001a10149d486f70966181c294893111f6076400b8d82804b48f411a80248093003c00480a1277e3cfc6b94025801a19ec01286ce808314640a840358a2e012200fc0150cf90036006800f0012397c04f8f3f1b11003601a8f3f003e00d4886800f0012013c020800d002652d47308e071cba149470e404f801a003c00480a101f600d49e88445220244347a08d9d1c0e36ec7218cd1060e3872020c01f001a003c00480a101f600d478f93d10026003c7308d9d1cb2390c6688dd501e6387201ac00f0012027c6be8041006a3f646c14035801e002400f809f0082003400980ab014203ec1d994b5006a013c6c3860b1aee01a4788404f801e002404f82ab1af901060078009003e027c0068013015652d46ba80411b0e14946bb4041801e002404f8041289235f2020c00f0012007c04f8d75001a004c05580a101f60ecca5a8d83006a053c6bb4035801e0024896809f0026140c28280d9005a35c200fc01f221a00340078e55003e011c0048ce71c1200d4735823b044a010473380e1272e03bc6de8e4503760a443498bb68083003c004800d006a39ac1128e55003e011c21e80131cde)))) (q (q (ReplayFast.packedGroup 6 0x38c03a85bb25561b3a03ac4570a06029a01ac07b0142129c93c92a7259e2bfc043823b0012178415b860b0bfa2f8c5fb853115d10016001802500da03e410c807908ca00140508089094e125c01a80e3018e2bfa01ac00300c20094a27807b08a60ecc333808b011e019c282820b24de090c465892d01ee206c4388075002e0b7c01a4075887e4b1c9ff8075010900d604d924d006a01a2045c0031d4e0092044c003004a0014a27806100f6028403c80b91e7e005c04580e30cce043c03b859b01120d6a045c00301720094002944f1e7e005c03c80610142009e042814900f6044c881804f0556009c94a80868113000c0318453004a440c411881b0bda090c280921f0f6205e4042406588a604ba002c00300f2004c0718025289e01ec1d98f3f002e0184032808f05be14140428669000a10dc03b8777021e47f40df80b90072022c01ac2bf009d00160018085011e005c01280f90432166c002825b04d209ac04480b9094e03ac93992970e9607fc27c803502ea0d6a01ac01301c600d43de859b043211eca898519244e042c2dd804f00120712044c0350f7a166c282801301c60864881895f10460554437847b0826544c8d385190216013a002c003011e141400b802508ca001405c93fd12bd00160018085002e0b7c04780250026038c23280f90432129c025800501f603dc856808921fa0604949927300420a4a002c0052226055485640059092211c4378821000a4d52032c003002e004c071802500f2146ca32843700ee490405c811d021d002e02d846103f1000e005912500ca000c07f80950199019609380030886019407f947109020302001c0cf01fe002c032867b0006024489286cf1f621534032808f019a141c1d880b10109024689280030122002c22185a326221204050800b08860194060c1110201006600c8f9a8123002c97480cc8017002c03c4065a24a019400580e300f20244057d3d101ed024603080ff0b2e168c18f8141010302e404782fd010901f61d48b1c80cb013c048806501de002ca8380d080df168c2494065a21a4492028c6f50dca178c586400ba24a014403e800b26b20382028c0af00a2049c333800b00ca03dc493891f2786033497280ce80a3014407f400b81fe030407b812708b6019403e806f01c2199c3bf80d904c6249c48f89250172209c47b90ef00a2052c84a80cf0a06511429b800b0aaa020206cc0c101ee01f403780e1024e199c22d80650156014404f85031e7e03641d892b1040901be886804f021a014404f8503024e3cfc06c83b100dd0436886804f024e116c02880cf0a063cfc06681098762053c04240c180fa018405793d103e102be09680ff024e116c0328051019e140c96f80839e7e033203ac1090105014603080af1fea01d41d880030142023c22d80510246082a028c0030142116c0578121043201d403280510172051c04383b126b2038c2e192a480a324b400180a104c6116c0578ff5011e01d41d8801d07f245cc48e860700a233e4071910d27a2013c07b8261010902be03a800300f602bc05c810d0142098c43480c1011e29bc17f812b01c64274042412ba21a013c94280848183210c41688ed007e122428280a502661adc86192590181043603a80030b3a02bc05c807b0142098c22d8829125a4df40aa81350256023c08680ed037904d6222951301c61ec47a4410d807e122428280a5026602fc41981af010902be001859d00f602841319303011e1414086882926fa0554057410da4b2021200ed233116a43bc41888af21aa00fc2448ac719ea0074337810c80eb01d4066412f9e3e021c30590ff049a0214286804e80eb024403a412ba6d2497a094c2a323260c9c11893e4824f000c05041238cde0212090c5050a06023c7fa80ce823f1674168930902e2131427e84f7038615c43a284b10de2064a04ec5c70139036e0a680db00e5037600b808f01ba0212089d40721ae4932054c97100f5025624f9470800701f400180712259000e00180759e7e005a001c09101fe000c00b801300fa038405480f700ea2ad4981807900c203ec04a808481530334009807d01c253fc03a8ab50b3a004c0548009075a08ec7a38be715ce01e429681128153040c9c78ab5260601f40a395250762023c027807b0a0a172c22a80a7a5ae0212001c0ff002e033403a801300fa02a408f800301c203dc1d881208007040c9c7804300d60a2c2d184a328fe110c0018d1d09360a9c47f934503be07d410380a72a36177c30f840b0451047e009807d01c201f403a80a9023e01e404294b7076202c60678061011e11640ae80b0823f51f400140a9802601f4070811f076203dc03a804301523474090c0cf00f2021422c850302bd047e03a81030306120400982dd01c6044e08f804e812b1dfc04a40bd817a0482058c66904ba45c48ab88291ac901d60098074812b19a4091909880eb033407180910252005c03d80f9043202e404a8069025602c403c8489010a167422a8113009e53fc07b812100ea023a058c59d088602c41408126825702e4097807902560212097c085088601840c88100812b0254030412da9fe013a094c12901c60334027806103220212094c091002e02e4a838079010a03340718669025204ae06683b101c6033c09584590a06021c0df86c70eee01da095c5c321ba) (ReplayFast.packedGroup 6 0x4c7c02785110bba0024003401380260012008c00d000600140008010802700742d180688023127c066400f802a0062006c0190016003400280170026028407b8441001e16943cb9473011e0214030801119fe02e2007c077010a004c0508015019e1ecc22b800d01ee0014001806102f224b443488f5267e4a2c047400d800a110407c8219001a013c028806e801b003c009801d014201a400a80cf00c21b2403b800d0109003e0078005003a03dc03481db003a01a400780f7010e001406685c7022a002c00b801d00d200143d18039017200841e388b7117221bc41280930026028400e8069000a000c69f82ff241e0212007c1d3003e000c0028087001e008c066801b126a002404e80b88037008c066800300da003c0438013000a007c0e9800b01aa084c1fc8203065a118402d801a804702140078015019e004c050800503a6447497480b92412023a00fc00b002d006600e80688017000c00280230016000200ac003000a0164002806d038e0004066821902ea1674993803100da143c849843b002a06e400f401588ca01b4287849f19b63b8438c93a2802300dc12f88c080174d64886800a801f0054034400b802201a4005800f002602bc00c803d009a025c05280250092502c0294025815e003c04b83030262004c01e80032442017c02985071dee4cfa00cc019010900862408d608033002c057800f0026000c00292210102027c06b92090119002e008800f0026002c05780ad0196030c06481190132010445f886b10b202ac86f80e5003201fc01080f3017500860648013018602ac00192210d92031400680b68033004c19b800280230054057400f800a02bc18f8515001e006498b400f80063344057831f0042165c88685150676002c06691190022003a010c90900050046272851500260c7c01584e109c6133407e83a927520044014939929bd004600880211896313c6288c4d0f9e39c2010c33318f6320455c8e71005e02d43d980c280230be41798e7080173c7c0238003088a01ac009801103ca11840bf8403255a0a240f0800a8023004400980a0803b063c1ad8003003a0004041401d831e005407b93d106b50056001818f003a033400080150356013a00ec18f0345005600e80050b2e00140e9831f031e00742218061070e005408286a705520ac41748b7d011e0b0415e86e328d60c5c0c380cf02ae03ec5c9401580c20e1c00e80b9052204f40018005063e063c00a808f0042004c05082210109008600181d3000203347d8823b0012094c5db40158a2a2c7400a83a9000216846aa80cc803b063c1ad4015805603f403e400380060092006c45701a50016001800d004a001400080cc801b000c03c8005019a03e401282190026028401380cf08ca00340188061002a02e4981810326b2023c00b8137010a037408980f7009e04a4348805c802b000c01380cf004a004c0068015005a023a00ac0030026028400280cd00f2009c067800d002a01ec229801d07f2010c0528505026600fc24480b3004a05d42ce80f90432525430a8021023e4fac04280ed035e20cc05f4021820e06f200ac003277e0092006c003004a009c06784650026028403c8005019a0ec403680690066122409f8061002a023c0338505014a00342dd835b088a0214337940b01ee093c01081ad0ce600ec2c580770d92021c2e3804f008a010c261805b07ee4afc32991968087033403d820308a6007201dc0030a0a019c1d880250d6e33d447583f911164dbc229807a8043000c00980a1004a52643b8879908360154229945500f500560018025004e033c232817d0a3600ec0108015024a010c1ad844528ce015a021c003004a009c067817d0076008428d812508ca0de479c403b8006527c0124033804e033c03c80b9010a000c00980a10cde0094232806d00c20d6c753930d0086023c07880f70a0a0c0ca058117035e028c03d84c300b64dbc1fb818b006500d60aa80a8804f001403c80270172021401a9359002d00d628180130142115c06683b1007640f407b8035090201840a7804f1246384a01ac0cd00760ec400980a1207a03dc98788eb115e115c2819215078e01a42dd805d009e053c03040278026028403c8005019a009c00b8085261e037a013d10d000a033403c804f00c2004c05084570a060422002c061006a02e403c800501c6004c050804b00f6019401380168097000c00280e30026054c012401180c2019403d4005800601e401a80b9000a033c28180251e7e005c0318149006e004407b811b01b6208c40d857f10de435403480850cd202f4a26808f278201ea008c03500f2001400180b91e7e005c01b814900c6033c0128219010a19a4039882310362084437944d21de01ec676805b08c248f44b8840303ba01dc667825b0dee03a48d392c9048a2c5c027801105fe0e7414c92a10142039c1a94035800a01e425380cf0a0600d400980e30096005c21f93b5255a16ec03d83b308a2029a025c0350026038c253804b019e140c038807501120f4c201807b0766114404281cd037e00e43bf804f01ee248c1ad4089806a004c07185bb023a000c00980e300c6009423380cf0d02247ca2681fb00f501d60a182df240a01a201ac00300c2033c2818025014200d402d846108061ee41f980e30c0e03d40424035819e028403d83b3006a)) (q (ReplayFast.packedGroup 2 0x4ab405c4009801a000c00080cd01c6086407c800500221a042f285c5009d001e002800d00060004066843b0016005c071800f019e004433380132622023c00380b902c642e41d98034800f004c00780cf08ae00340718667000a000c00080cd0876002c00b8063043203e4008854521c22c3c88a87610b76) (q (ReplayFast.packedGroup 1 0x33421d800b002e038c031800f019e001c03d83b308a24c7a003c011000a00340018001019a10ec98880070142002c00b81cf010e002449488250126) (ReplayFast.packedGroup 0 0x1400e80690b460034071811d0022001400680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35234 : (runProg 6 (evenMask 217) (s35234,get4 s35234 0) p35234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h4 h8 h22 h38 h68 h78 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3308 120),(R Z7462 u104 104),(R u1 Z4 1)⟩,⟨Z934,(R Z4364 u22 22),Z934,Z934⟩,⟨Z1830,(R Z5443 u22 22),Z1830,Z1830⟩,⟨Z2591,(R (R (R Z6793 u4 4) u68 68) u85 85),Z2591,Z2591⟩⟩,⟨⟨Z326,Z3569,Z7763,Z326⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4624,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z5752,Z2117,Z2117⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6870 u4 4) u68 68),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z603,Z3757,Z603,Z603⟩,⟨Z1450,(R (R Z5096 u22 22) u78 78),Z1450,Z1450⟩,⟨Z2276,Z6032,Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z7043,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,Z4088,Z770,Z770⟩,⟨(R u91 Z1597 91),Z5199,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2443,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2443,Z2443⟩,⟨Z3179,Z7239,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,Z7529,(R u65 Z25 65)⟩,⟨Z989,Z4436,Z989,Z989⟩,⟨(R u101 Z1891 101),(R Z5471 u22 22),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2633,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z2633,Z2633⟩⟩,⟨⟨(R u8 Z373 8),Z3604,(R Z7803 u104 104),(R u8 Z373 8)⟩,⟨Z1349,Z4688,Z1349,Z1349⟩,⟨(R u108 Z2155 108),Z5816,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨(R Z668 u78 78),Z3811,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1501,(R Z5119 u78 78),Z1501,Z1501⟩,⟨Z2325,Z6178,Z2325,Z2325⟩,⟨(R u121 Z2981 121),(R Z7108 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z788 8),(R Z4152 u78 78),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1651,Z5257,Z1651,Z1651⟩,⟨(R u108 Z2473 108),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3203,Z7278,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3441,(R (R Z7608 u85 85) u104 104),(R u1 Z45 1)⟩,⟨(R Z1063 u22 22),Z4508,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1939 101),(R Z5508 u22 22),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2663,(R (R (R Z6828 u4 4) u68 68) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,⟨(R u91 Z1381 91),(R (R Z5058 u22 22) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),(R (R Z5966 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2858,Z6937,Z2858,Z2858⟩⟩,⟨⟨Z685,Z3839,Z685,Z685⟩,⟨Z1531,(R Z5147 u78 78),Z1531,Z1531⟩,⟨Z2376,(R (R Z6420 u85 85) u104 104),Z2376,Z2376⟩,⟨(R Z3077 u44 44),(R Z7147 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4216,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1733 u38 38),(R Z5320 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2551,(R (R Z6758 u4 4) u68 68),Z2551,Z2551⟩,⟨Z3252,(R (R Z7335 u88 88) u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3512,(R (R Z7663 u88 88) u104 104),(R Z139 u68 68)⟩,⟨Z1154,Z4560,Z1154,Z1154⟩,⟨(R u101 Z1997 101),Z5675,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2692 120),(R (R Z6846 u4 4) u68 68),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3718,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R Z5079 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),(R (R Z5992 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2930 121),Z7004,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,⟨(R u27 Z1559 27),(R Z5171 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2412,(R Z6606 u104 104),Z2412,Z2412⟩,⟨(R u121 Z3137 121),Z7191,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z910,Z4292,Z910,Z910⟩,⟨Z1787,Z5383,Z1787,Z1787⟩,⟨Z2573,(R (R Z6776 u4 4) u68 68),Z2573,Z2573⟩,⟨Z3283,Z7383,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R Z7466 u104 104),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z4380,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1858 108),(R Z5451 u22 22),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2598,(R (R Z6797 u4 4) u68 68),Z2598,Z2598⟩⟩,⟨⟨(R Z349 u72 72),Z3575,(R Z7773 u104 104),(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4644,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2135,Z5773,Z2135,Z2135⟩,⟨(R u120 Z2781 120),(R (R Z6874 u4 4) u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3763,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1467,(R (R Z5101 u22 22) u78 78),Z1467,Z1467⟩,⟨(R u37 Z2294 37),Z6048,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2953 57),(R Z7056 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z774,Z4112,Z774,Z774⟩,⟨Z1621,(R Z5214 u22 22),Z1621,Z1621⟩,⟨Z2450,(R (R Z6728 u4 4) u68 68),Z2450,Z2450⟩,⟨Z3187,Z7251,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R (R Z7568 u85 85) u88 88),(R u65 Z29 65)⟩,⟨Z1011,Z4452,Z1011,Z1011⟩,⟨(R u101 Z1895 101),(R Z5478 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2644,(R (R (R Z6815 u4 4) u68 68) u85 85),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z437 65),Z3618,(R Z7807 u104 104),(R u65 Z437 65)⟩,⟨Z1354,Z4708,Z1354,Z1354⟩,⟨(R u108 Z2159 108),Z5854,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z2830 u56 56),Z6911,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z673,Z3817,Z673,Z673⟩,⟨Z1507,(R Z5127 u78 78),Z1507,Z1507⟩,⟨Z2339,Z6216,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7114 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4168 u78 78),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1656 u88 88),Z5282,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2485 u104 104),(R (R Z6745 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3207,Z7287,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,(R Z7633 u88 88),(R u65 Z69 65)⟩,⟨Z1138,Z4524,Z1138,Z1138⟩,⟨(R u37 Z1959 37),Z5589,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2674 120),(R (R Z6833 u4 4) u68 68),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z501,Z3668,Z501,Z501⟩,⟨(R u91 Z1388 91),(R Z5064 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,(R (R Z5971 u4 4) u68 68),Z2207,Z2207⟩,⟨(R u120 Z2896 120),(R (R Z6963 u85 85) u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z689,Z3858,Z689,Z689⟩,⟨Z1539,(R Z5152 u78 78),Z1539,Z1539⟩,⟨(R Z2380 u78 78),(R Z6480 u88 88),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u108 Z3095 108),(R Z7151 u104 104),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4244,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1751,Z5353,Z1751,Z1751⟩,⟨Z2558,(R (R Z6762 u4 4) u68 68),Z2558,Z2558⟩,⟨Z3262,Z7343,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3519,Z7688,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1193,Z4580,Z1193,Z1193⟩,⟨(R u8 Z2020 8),Z5680,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u37 Z2710 37),(R (R Z6851 u4 4) u68 68),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3739,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z5083 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2264 108),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2934 121),Z7008,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,⟨(R u27 Z1566 27),(R Z5176 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2421,Z6656,Z2421,Z2421⟩,⟨(R u121 Z3144 121),Z7196,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z920,Z4312,Z920,Z920⟩,⟨Z1800,Z5398,Z1800,Z1800⟩,⟨Z2579,(R (R (R Z6780 u4 4) u68 68) u85 85),Z2579,Z2579⟩,⟨Z3293,(R Z7424 u88 88),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3326,(R Z7491 u85 85),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),Z4400,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),(R Z5461 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2618,(R (R Z6802 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨(R u8 Z356 8),Z3589,Z7784,(R u8 Z356 8)⟩,⟨Z1324,Z4662,Z1324,Z1324⟩,⟨(R Z2143 u44 44),Z5780,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u120 Z2791 120),(R (R Z6878 u4 4) u68 68),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z639,Z3783,Z639,Z639⟩,⟨Z1476,(R Z5108 u78 78),Z1476,Z1476⟩,⟨(R u101 Z2307 101),Z6080,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),Z7062,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z778,(R Z4126 u78 78),Z778,Z778⟩,⟨Z1629,(R Z5221 u22 22),Z1629,Z1629⟩,⟨(R Z2460 u44 44),(R (R Z6732 u4 4) u68 68),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3194,Z7260,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R Z7578 u85 85),(R u65 Z33 65)⟩,⟨(R Z1015 u4 4),Z4472,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1899 101),(R Z5485 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2649,(R (R (R Z6819 u4 4) u68 68) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z455,Z3633,(R Z7815 u104 104),Z455⟩,⟨Z1358,Z4728,Z1358,Z1358⟩,⟨Z2168,(R (R Z5956 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u120 Z2839 120),Z6921,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z677,Z3822,Z677,Z677⟩,⟨Z1516,(R Z5132 u78 78),Z1516,Z1516⟩,⟨Z2348,(R Z6304 u88 88),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7129 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4180 u78 78),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5301,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2519 121),(R (R Z6749 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3211,Z7298,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7646 u88 88),Z88⟩,⟨(R (R Z1142 u85 85) u88 88),Z4536,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1969 37),Z5607,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2679 120),(R (R Z6837 u4 4) u68 68),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z509,Z3691,Z509,Z509⟩,⟨(R u91 Z1393 91),(R Z5070 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2252 108),(R (R (R Z5980 u4 4) u68 68) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),(R Z6976 u88 88),(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨Z694,Z3862,Z694,Z694⟩,⟨Z1548,(R Z5158 u78 78),Z1548,Z1548⟩,⟨Z2388,Z6564,Z2388,Z2388⟩,⟨Z3105,(R Z7176 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z878 u85 85),Z4260,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1761,Z5362,Z1761,Z1761⟩,⟨Z2563,(R (R (R Z6767 u4 4) u68 68) u88 88),Z2563,Z2563⟩,⟨Z3267,Z7364,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z247,Z3525,Z7701,Z247⟩,⟨(R (R Z1197 u85 85) u88 88),Z4588,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u57 Z2070 57),Z5690,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2729 101),(R (R Z6855 u4 4) u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3746,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z5088 u22 22) u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2268 108),(R (R Z6006 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2940 121),(R Z7013 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z757,Z3890,Z757,Z757⟩,⟨(R u91 Z1580 91),(R Z5181 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,(R (R Z6715 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3158,(R (R Z7215 u85 85) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z924,(R Z4328 u22 22),Z924,Z924⟩,⟨Z1813,Z5403,Z1813,Z1813⟩,⟨Z2583,(R (R Z6784 u4 4) u68 68),Z2583,Z2583⟩,⟨(R u120 Z3298 120),Z7434,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7512,(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z4420,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z5466 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2626,(R (R (R (R Z6806 u4 4) u68 68) u85 85) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z363 8),Z3596,Z7788,(R u8 Z363 8)⟩,⟨Z1344,Z4670,Z1344,Z1344⟩,⟨Z2148,Z5799,Z2148,Z2148⟩,⟨(R u120 Z2795 120),Z6892,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z644,Z3789,Z644,Z644⟩,⟨Z1496,(R Z5114 u78 78),Z1496,Z1496⟩,⟨(R u101 Z2316 101),Z6130,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),Z7076,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z783,(R Z4140 u78 78),Z783,Z783⟩,⟨Z1642,Z5250,Z1642,Z1642⟩,⟨Z2465,(R (R (R Z6736 u4 4) u68 68) u88 88),Z2465,Z2465⟩,⟨Z3199,(R Z7268 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R Z7600 u85 85),(R u1 Z41 1)⟩,⟨(R Z1037 u88 88),Z4486,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1904 101),(R Z5492 u22 22),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2656,(R (R (R Z6824 u4 4) u68 68) u88 88),Z2656,Z2656⟩⟩,⟨⟨Z475,Z3641,Z475,Z475⟩,⟨(R u27 Z1377 27),Z5010,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),(R (R Z5960 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2845,Z6927,Z2845,Z2845⟩⟩,⟨⟨Z681,Z3830,Z681,Z681⟩,⟨(R Z1526 u22 22),(R Z5138 u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2354 u38 38),(R Z6370 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3073 u44 44),Z7139,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z822,(R Z4196 u22 22),Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5315 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2537,(R (R Z6753 u4 4) u68 68),Z2537,Z2537⟩,⟨Z3233,Z7310,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R (R Z7652 u88 88) u104 104),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z4548,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1973 37),Z5670,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2686 120),(R (R Z6842 u4 4) u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3708,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),(R Z5074 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2256 108),(R (R (R Z5984 u4 4) u68 68) u88 88),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2917 57),Z6995,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z731,Z3868,Z731,Z731⟩,⟨(R Z1552 u78 78),(R Z5164 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨(R u57 Z3117 57),(R Z7180 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z905 u22 22),Z4276,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1772,Z5377,Z1772,Z1772⟩,⟨Z2567,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2567,Z2567⟩,⟨Z3274,(R Z7372 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3563,(R Z7742 u104 104),(R Z296 u72 72)⟩,⟨(R u8 Z1207 8),Z4604,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2102 121),Z5706,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2740 101),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3752,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z5092 u22 22) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2272 108),(R (R Z6014 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2945 121),Z7026,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z761,(R Z4064 u22 22),Z761,Z761⟩,⟨(R u91 Z1590 91),(R Z5191 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,(R (R (R Z6719 u4 4) u68 68) u88 88),Z2435,Z2435⟩,⟨Z3173,(R (R Z7230 u88 88) u104 104),Z3173,Z3173⟩⟩,⟨⟨Z930,(R Z4344 u22 22),Z930,Z930⟩,⟨Z1818,(R Z5424 u22 22),Z1818,Z1818⟩,⟨Z2587,(R (R Z6789 u4 4) u68 68),Z2587,Z2587⟩,⟨(R u120 Z3304 120),Z7455,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3309,(R Z7463 u104 104),(R u1 Z5 1)⟩,⟨Z935,(R Z4368 u22 22),Z935,Z935⟩,⟨(R u108 Z1846 108),(R Z5444 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2592,(R (R (R Z6794 u4 4) u68 68) u88 88),Z2592,Z2592⟩⟩,⟨⟨Z343,Z3570,Z7765,Z343⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4628,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2122,Z5759,Z2122,Z2122⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6871 u4 4) u68 68),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3758,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1455,(R (R Z5097 u22 22) u78 78),Z1455,Z1455⟩,⟨(R u37 Z2278 37),Z6038,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),(R Z7045 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,⟨(R u91 Z1598 91),Z5206,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2444,(R (R Z6725 u4 4) u68 68),Z2444,Z2444⟩,⟨Z3180,Z7242,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R Z7540 u104 104),(R u65 Z26 65)⟩,⟨Z993,Z4440,Z993,Z993⟩,⟨(R u101 Z1892 101),(R Z5472 u22 22),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2639,(R (R (R Z6812 u4 4) u68 68) u85 85),Z2639,Z2639⟩⟩,⟨⟨Z406,Z3613,(R Z7804 u104 104),Z406⟩,⟨Z1350,Z4692,Z1350,Z1350⟩,⟨(R u108 Z2156 108),Z5829,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2824,Z6906,Z2824,Z2824⟩⟩,⟨⟨(R Z669 u78 78),Z3813,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1503,(R Z5124 u78 78),Z1503,Z1503⟩,⟨Z2329,Z6180,Z2329,Z2329⟩,⟨(R u121 Z2982 121),(R Z7109 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z789,(R Z4156 u78 78),Z789,Z789⟩,⟨(R Z1653 u88 88),Z5275,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u108 Z2474 108),(R (R Z6742 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3204,Z7279,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,(R (R Z7609 u85 85) u104 104),(R u65 Z66 65)⟩,⟨(R Z1065 u22 22),Z4512,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1940 101),Z5525,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2667,(R (R Z6829 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z485,Z3663,Z485,Z485⟩,⟨(R u91 Z1382 91),(R Z5059 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2201 108),(R (R Z5967 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u120 Z2886 120),(R Z6938 u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,⟨Z1533,(R Z5148 u78 78),Z1533,Z1533⟩,⟨(R Z2377 u78 78),(R Z6454 u88 88),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u108 Z3090 108),(R Z7148 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z828 u72 72),Z4220,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1734 u38 38),(R Z5325 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2553,(R (R Z6759 u4 4) u68 68),Z2553,Z2553⟩,⟨Z3257,(R Z7337 u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3514,(R (R Z7664 u88 88) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z4564,Z1158,Z1158⟩,⟨(R u101 Z1998 101),Z5677,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2697,(R (R Z6847 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z550 91),Z3719,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R Z5080 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2261 108),(R (R Z5993 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2931 121),Z7005,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z747,Z3877,Z747,Z747⟩,⟨(R u27 Z1560 27),(R Z5172 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2414,(R Z6608 u104 104),Z2414,Z2414⟩,⟨(R u121 Z3138 121),Z7192,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z911,Z4296,Z911,Z911⟩,⟨Z1788,Z5385,Z1788,Z1788⟩,⟨Z2574,(R (R Z6777 u4 4) u68 68),Z2574,Z2574⟩,⟨(R Z3290 u56 56),Z7394,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R Z7467 u104 104),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z4384,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5452 u22 22),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2600,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2600,Z2600⟩⟩,⟨⟨(R Z350 u72 72),Z3577,(R Z7775 u104 104),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4648,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2138 u44 44),Z5774,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2783 120),(R (R Z6875 u4 4) u68 68),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,⟨Z1469,(R Z5103 u78 78),Z1469,Z1469⟩,⟨(R u37 Z2296 37),(R Z6056 u88 88),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2954 57),Z7057,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,⟨Z1622,(R Z5215 u22 22),Z1622,Z1622⟩,⟨Z2451,(R (R Z6729 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3188,Z7254,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R (R (R Z7570 u85 85) u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R Z1012 u4 4),Z4460,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1896 101),(R Z5479 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2645,(R (R (R Z6816 u4 4) u68 68) u85 85),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z441 65),Z3619,(R Z7808 u104 104),(R u65 Z441 65)⟩,⟨Z1355,Z4722,Z1355,Z1355⟩,⟨Z2160,(R (R Z5953 u4 4) u68 68),Z2160,Z2160⟩,⟨(R Z2831 u56 56),Z6914,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z674,Z3818,Z674,Z674⟩,⟨Z1510,(R Z5128 u78 78),Z1510,Z1510⟩,⟨Z2341,Z6222,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7118,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4170 u78 78),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1657 u88 88),Z5283,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u57 Z2490 57),(R (R Z6746 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3208,(R Z7295 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R Z7638 u88 88),(R u65 Z70 65)⟩,⟨Z1139,Z4526,Z1139,Z1139⟩,⟨(R u37 Z1960 37),Z5598,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2675,(R (R Z6834 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R Z506 u78 78),Z3670,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1389 91),(R Z5065 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,(R (R Z5974 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z6966 u85 85),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z690,Z3859,Z690,Z690⟩,⟨Z1541,(R Z5154 u78 78),Z1541,Z1541⟩,⟨(R Z2381 u78 78),Z6496,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u108 Z3097 108),Z7158,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u1 Z842 1),Z4248,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1752,Z5354,Z1752,Z1752⟩,⟨Z2560,(R (R Z6764 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3263,Z7347,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3521,Z7691,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z4584,Z1194,Z1194⟩,⟨(R u8 Z2029 8),Z5686,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u37 Z2712 37),(R (R Z6852 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z560,Z3742,Z560,Z560⟩,⟨(R u91 Z1422 91),(R Z5085 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2935 121),(R Z7010 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z753,Z3882,Z753,Z753⟩,⟨(R u27 Z1570 27),(R Z5177 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2427,Z6672,Z2427,Z2427⟩,⟨(R u121 Z3149 121),(R Z7203 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z921,(R Z4316 u22 22),Z921,Z921⟩,⟨Z1801,Z5400,Z1801,Z1801⟩,⟨Z2580,(R (R (R Z6781 u4 4) u68 68) u88 88),Z2580,Z2580⟩,⟨Z3294,(R (R Z7426 u88 88) u104 104),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7493 u85 85) u104 104),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z4404,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1881 37),(R Z5462 u22 22),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2619,(R (R Z6803 u4 4) u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u8 Z357 8),Z3591,Z7785,(R u8 Z357 8)⟩,⟨Z1329,Z4664,Z1329,Z1329⟩,⟨(R u108 Z2144 108),Z5782,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u120 Z2792 120),(R (R Z6881 u4 4) u68 68),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z640,Z3784,Z640,Z640⟩,⟨Z1483,(R Z5109 u78 78),Z1483,Z1483⟩,⟨(R u101 Z2310 101),Z6084,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),Z7066,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4128 u78 78),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1631,Z5247,Z1631,Z1631⟩,⟨(R Z2461 u44 44),(R (R Z6733 u4 4) u68 68),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3196,Z7261,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,(R (R Z7589 u85 85) u104 104),(R u65 Z34 65)⟩,⟨Z1019,Z4476,Z1019,Z1019⟩,⟨(R u101 Z1901 101),(R Z5486 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2650,(R (R (R Z6820 u4 4) u68 68) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z459,Z3635,(R Z7816 u104 104),Z459⟩,⟨(R u27 Z1364 27),Z4732,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2170,(R (R Z5957 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u120 Z2840 120),Z6922,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z678,Z3823,Z678,Z678⟩,⟨Z1519,(R Z5135 u78 78),Z1519,Z1519⟩,⟨(R Z2350 u38 38),Z6308,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7131,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z809,(R Z4184 u78 78),Z809,Z809⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5310,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),(R (R Z6750 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3219,(R Z7299 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R Z7648 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4542,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z5615,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2680 120),(R (R Z6838 u4 4) u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3692,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,(R Z5071 u78 78),Z1394,Z1394⟩,⟨(R u108 Z2253 108),(R (R (R Z5981 u4 4) u68 68) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),Z6982,(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨Z695,Z3863,Z695,Z695⟩,⟨(R Z1549 u78 78),(R Z5159 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2389,(R Z6570 u104 104),Z2389,Z2389⟩,⟨(R u57 Z3106 57),Z7177,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z883,Z4264,Z883,Z883⟩,⟨Z1762,Z5363,Z1762,Z1762⟩,⟨Z2564,(R (R Z6768 u4 4) u68 68),Z2564,Z2564⟩,⟨Z3268,Z7365,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z3539,Z7735,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4592,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5691,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u101 Z2732 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z588 u44 44),Z3747,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1426 91),(R (R Z5089 u22 22) u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),(R (R Z6008 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2941 121),(R Z7014 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,Z3930,Z758,Z758⟩,⟨(R u91 Z1584 91),(R Z5182 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2432,(R (R Z6716 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3160,(R (R Z7219 u85 85) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z926,(R Z4332 u22 22),Z926,Z926⟩,⟨Z1814,Z5405,Z1814,Z1814⟩,⟨Z2584,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2584,Z2584⟩,⟨(R u120 Z3299 120),Z7438,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7522,(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z4424,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5467 u22 22),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2627,(R (R (R Z6807 u4 4) u68 68) u85 85),Z2627,Z2627⟩⟩,⟨⟨(R u8 Z367 8),Z3598,Z7793,(R u8 Z367 8)⟩,⟨Z1345,Z4672,Z1345,Z1345⟩,⟨Z2150,Z5800,Z2150,Z2150⟩,⟨Z2797,(R Z6893 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z660,Z3792,Z660,Z660⟩,⟨(R Z1498 u85 85),(R Z5115 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2317 101),(R Z6138 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),Z7078,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z784,(R Z4144 u78 78),Z784,Z784⟩,⟨Z1644,Z5251,Z1644,Z1644⟩,⟨(R u108 Z2467 108),(R (R Z6737 u4 4) u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3200,(R Z7269 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,(R Z7601 u85 85),(R u1 Z42 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4488,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z1936 101),(R Z5493 u22 22),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2657,(R (R (R Z6825 u4 4) u68 68) u88 88),Z2657,Z2657⟩⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,⟨(R u91 Z1378 91),Z5014,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2194 u44 44),(R (R Z5962 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2847,Z6931,Z2847,Z2847⟩⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,⟨Z1527,(R Z5141 u78 78),Z1527,Z1527⟩,⟨(R Z2355 u38 38),(R Z6372 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3074,Z7140,Z3074,Z3074⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4204,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5317 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2541,(R (R Z6754 u4 4) u68 68),Z2541,Z2541⟩,⟨Z3234,(R Z7312 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R Z7656 u88 88),(R u65 Z127 65)⟩,⟨Z1148,Z4550,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z5671,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2688,(R (R Z6843 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u27 Z522 27),Z3713,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),(R Z5076 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2257 108),(R (R Z5986 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2924 57),Z6999,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z737,Z3873,Z737,Z737⟩,⟨Z1553,(R Z5165 u78 78),Z1553,Z1553⟩,⟨Z2403,Z6588,Z2403,Z2403⟩,⟨(R u57 Z3118 57),Z7182,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z906 u22 22),Z4280,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1773,Z5379,Z1773,Z1773⟩,⟨Z2568,(R (R Z6773 u4 4) u68 68),Z2568,Z2568⟩,⟨Z3276,(R Z7373 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z3564,(R Z7744 u104 104),(R (R Z297 u72 72) u78 78)⟩,⟨(R u8 Z1209 8),Z4612,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2106 121),Z5715,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2753,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z592,Z3754,Z592,Z592⟩,⟨(R u91 Z1430 91),(R (R Z5093 u22 22) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2273 108),(R (R Z6016 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2946,Z7037,Z2946,Z2946⟩⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,⟨(R u91 Z1591 91),(R Z5192 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,(R (R Z6720 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3174,(R Z7232 u88 88),Z3174,Z3174⟩⟩,⟨⟨Z931,(R Z4348 u22 22),Z931,Z931⟩,⟨Z1819,(R Z5431 u22 22),Z1819,Z1819⟩,⟨Z2588,(R (R Z6790 u4 4) u68 68),Z2588,Z2588⟩,⟨(R u120 Z3305 120),Z7457,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3310 120),(R Z7464 u104 104),(R u1 Z6 1)⟩,⟨Z936,Z4372,Z936,Z936⟩,⟨Z1847,(R Z5445 u22 22),Z1847,Z1847⟩,⟨Z2593,(R (R Z6795 u4 4) u68 68),Z2593,Z2593⟩⟩,⟨⟨(R Z347 u72 72),Z3572,(R Z7770 u104 104),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4632,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2126,Z5760,Z2126,Z2126⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6872 u4 4) u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u108 Z607 108),Z3760,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1457,(R (R Z5099 u22 22) u78 78),Z1457,Z1457⟩,⟨(R u37 Z2285 37),Z6040,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),Z7047,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z772,Z4100,Z772,Z772⟩,⟨Z1606,(R Z5212 u22 22),Z1606,Z1606⟩,⟨Z2445,(R (R Z6726 u4 4) u68 68),Z2445,Z2445⟩,⟨Z3181,Z7244,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R Z7541 u104 104),(R u65 Z27 65)⟩,⟨Z1002,Z4444,Z1002,Z1002⟩,⟨(R u101 Z1893 101),(R Z5473 u22 22),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2641,(R (R (R Z6813 u4 4) u68 68) u85 85),Z2641,Z2641⟩⟩,⟨⟨(R u1 Z411 1),Z3615,(R Z7805 u104 104),(R u1 Z411 1)⟩,⟨Z1352,Z4700,Z1352,Z1352⟩,⟨(R u108 Z2157 108),Z5841,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2827 u56 56),Z6907,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z670,Z3814,Z670,Z670⟩,⟨Z1504,(R Z5125 u78 78),Z1504,Z1504⟩,⟨Z2330,Z6194,Z2330,Z2330⟩,⟨Z2998,(R Z7112 u88 88),Z2998,Z2998⟩⟩,⟨⟨Z790,(R Z4160 u78 78),Z790,Z790⟩,⟨(R Z1654 u88 88),Z5276,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2477,(R (R Z6743 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3205,Z7280,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R (R Z7610 u85 85) u104 104),(R u65 Z67 65)⟩,⟨(R Z1066 u22 22),Z4516,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1941 101),Z5550,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2670 u56 56),(R (R Z6830 u4 4) u68 68),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z488,Z3665,Z488,Z488⟩,⟨(R u91 Z1383 91),(R Z5061 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),(R (R Z5969 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u120 Z2887 120),Z6940,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z687,Z3841,Z687,Z687⟩,⟨Z1535,(R Z5150 u78 78),Z1535,Z1535⟩,⟨(R Z2378 u78 78),(R Z6456 u88 88),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u108 Z3092 108),(R Z7149 u104 104),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4228,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1735 u38 38),(R Z5326 u22 22),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2554,(R (R Z6760 u4 4) u68 68),Z2554,Z2554⟩,⟨Z3259,(R Z7338 u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3515,(R (R Z7665 u88 88) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1164,Z4568,Z1164,Z1164⟩,⟨(R u101 Z1999 101),Z5678,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2700,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z554 91),Z3722,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R Z5081 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2932 121),Z7006,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z749,Z3879,Z749,Z749⟩,⟨(R u27 Z1564 27),(R Z5173 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2415,(R Z6618 u104 104),Z2415,Z2415⟩,⟨(R u121 Z3142 121),Z7193,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z914,Z4304,Z914,Z914⟩,⟨Z1798,Z5388,Z1798,Z1798⟩,⟨Z2577,(R (R Z6778 u4 4) u68 68),Z2577,Z2577⟩,⟨Z3291,Z7400,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,Z7474,(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z4388,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1878 37),(R Z5453 u22 22),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2606,(R (R Z6800 u4 4) u68 68),Z2606,Z2606⟩⟩,⟨⟨Z352,Z3578,Z7782,Z352⟩,⟨Z1307,Z4652,Z1307,Z1307⟩,⟨(R Z2140 u44 44),Z5776,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2784,(R (R Z6876 u4 4) u68 68),Z2784,Z2784⟩⟩,⟨⟨Z621,Z3776,Z621,Z621⟩,⟨Z1470,(R Z5106 u78 78),Z1470,Z1470⟩,⟨Z2299,Z6064,Z2299,Z2299⟩,⟨(R u57 Z2955 57),Z7058,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z776,Z4120,Z776,Z776⟩,⟨Z1626,(R Z5219 u22 22),Z1626,Z1626⟩,⟨(R Z2456 u44 44),(R (R Z6730 u4 4) u68 68),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3192,(R Z7257 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R (R Z7572 u85 85) u88 88),(R u65 Z31 65)⟩,⟨(R Z1013 u4 4),Z4464,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1897 101),(R Z5480 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2646,(R (R (R Z6817 u4 4) u68 68) u85 85),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z443 65),Z3620,(R Z7809 u104 104),(R u65 Z443 65)⟩,⟨Z1356,Z4724,Z1356,Z1356⟩,⟨Z2161,(R (R Z5954 u4 4) u68 68),Z2161,Z2161⟩,⟨(R u120 Z2833 120),Z6916,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z675,Z3820,Z675,Z675⟩,⟨Z1512,(R Z5129 u78 78),Z1512,Z1512⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7119,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4172 u78 78),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1658 u88 88),Z5290,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u57 Z2493 57),(R (R Z6747 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3209,Z7296,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R Z7643 u88 88),(R u65 Z71 65)⟩,⟨Z1140,Z4528,Z1140,Z1140⟩,⟨(R u37 Z1961 37),Z5605,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2676,(R (R Z6835 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨(R Z507 u78 78),Z3689,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1390 91),(R Z5066 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2250 108),(R (R Z5976 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6972 u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z691,Z3860,Z691,Z691⟩,⟨Z1544,(R Z5155 u78 78),Z1544,Z1544⟩,⟨Z2382,(R Z6538 u104 104),Z2382,Z2382⟩,⟨(R u108 Z3098 108),Z7162,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4252,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1759,Z5356,Z1759,Z1759⟩,⟨Z2561,(R (R Z6765 u4 4) u68 68),Z2561,Z2561⟩,⟨Z3264,(R Z7354 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3522,Z7696,(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4585,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5687,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u37 Z2714 37),(R (R Z6853 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z565,Z3743,Z565,Z565⟩,⟨(R u91 Z1423 91),(R Z5086 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2266 108),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2936 121),(R Z7011 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z754,Z3883,Z754,Z754⟩,⟨(R u27 Z1571 27),(R Z5178 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2429,(R (R Z6713 u4 4) u68 68),Z2429,Z2429⟩,⟨(R u121 Z3150 121),(R Z7207 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z922,(R Z4320 u22 22),Z922,Z922⟩,⟨Z1811,Z5401,Z1811,Z1811⟩,⟨Z2581,(R (R Z6782 u4 4) u68 68),Z2581,Z2581⟩,⟨(R u120 Z3295 120),(R Z7428 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R Z7502 u88 88),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z4412,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),(R Z5463 u22 22),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2621,(R (R Z6804 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨(R u8 Z361 8),Z3593,Z7786,(R u8 Z361 8)⟩,⟨Z1330,Z4666,Z1330,Z1330⟩,⟨(R u108 Z2145 108),Z5788,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u120 Z2793 120),Z6885,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z642,Z3786,Z642,Z642⟩,⟨(R Z1494 u85 85),(R Z5112 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2311 101),Z6088,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),Z7071,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z780,(R (R Z4132 u22 22) u78 78),Z780,Z780⟩,⟨Z1635,Z5248,Z1635,Z1635⟩,⟨(R u108 Z2462 108),(R (R Z6734 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3197,(R Z7266 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R Z7591 u85 85),Z35⟩,⟨Z1030,Z4478,Z1030,Z1030⟩,⟨(R u101 Z1902 101),(R Z5487 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2651,(R (R (R (R Z6821 u4 4) u68 68) u88 88) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z471,Z3637,Z7835,Z471⟩,⟨(R u27 Z1365 27),(R (R Z4906 u22 22) u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2181,(R (R Z5958 u4 4) u68 68),Z2181,Z2181⟩,⟨(R u120 Z2841 120),(R Z6924 u104 104),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z679,Z3824,Z679,Z679⟩,⟨(R Z1521 u22 22),(R Z5136 u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2351 u38 38),(R Z6320 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7135,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z810,(R Z4188 u78 78),Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5312,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2529 121),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3220,Z7301,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R Z7649 u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4544,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1971 37),Z5616,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2684 120),(R (R Z6839 u4 4) u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z511 u78 78),Z3694,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1395 27),(R Z5072 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2254 108),(R (R (R Z5982 u4 4) u68 68) u88 88),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u120 (R (R Z2911 u88 88) u104 104) 120),Z6986,(R u120 (R (R Z2911 u88 88) u104 104) 120),(R u120 (R (R Z2911 u88 88) u104 104) 120)⟩⟩,⟨⟨Z724,Z3864,Z724,Z724⟩,⟨(R Z1550 u78 78),(R Z5162 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2392,Z6578,Z2392,Z2392⟩,⟨(R u57 Z3110 57),Z7178,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z898,Z4268,Z898,Z898⟩,⟨Z1763,Z5366,Z1763,Z1763⟩,⟨Z2565,(R (R Z6769 u4 4) u68 68),Z2565,Z2565⟩,⟨Z3270,Z7366,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z3545,Z7737,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1200 u85 85),Z4596,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2096 121),Z5692,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2734 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3749,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z5090 u22 22) u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2270 108),(R (R Z6010 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2942 121),(R Z7015 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z759,(R Z4052 u78 78),Z759,Z759⟩,⟨(R u91 Z1585 91),(R Z5184 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2433,(R (R Z6717 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3170,(R Z7221 u85 85),Z3170,Z3170⟩⟩,⟨⟨Z927,(R Z4336 u22 22),Z927,Z927⟩,⟨Z1815,Z5409,Z1815,Z1815⟩,⟨Z2585,(R (R Z6787 u4 4) u68 68),Z2585,Z2585⟩,⟨(R u120 Z3301 120),(R Z7445 u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R Z7523 u104 104),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),Z4428,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z5468 u22 22),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2630,(R (R (R Z6808 u4 4) u68 68) u85 85),Z2630,Z2630⟩⟩,⟨⟨(R u8 Z368 8),Z3601,Z7794,(R u8 Z368 8)⟩,⟨Z1347,Z4676,Z1347,Z1347⟩,⟨Z2152,Z5805,Z2152,Z2152⟩,⟨Z2799,Z6895,Z2799,Z2799⟩⟩,⟨⟨(R Z665 u78 78),Z3799,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1499 u85 85),(R Z5116 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2320 101),(R Z6140 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R Z7097 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4148 u78 78),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1645,Z5255,Z1645,Z1645⟩,⟨(R u108 Z2468 108),(R (R Z6738 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3201,(R Z7270 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R (R Z7606 u85 85) u104 104),(R u1 Z43 1)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4492,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z1937 101),(R Z5506 u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2661,(R (R (R Z6826 u4 4) u68 68) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,⟨(R u91 Z1379 91),Z5020,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2195 u44 44),(R (R Z5964 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2850,Z6935,Z2850,Z2850⟩⟩,⟨⟨Z683,Z3835,Z683,Z683⟩,⟨Z1528,(R Z5145 u78 78),Z1528,Z1528⟩,⟨Z2361,(R Z6410 u85 85),Z2361,Z2361⟩,⟨(R Z3075 u44 44),Z7142,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4208,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1712,(R Z5318 u22 22),Z1712,Z1712⟩,⟨Z2544,(R (R Z6755 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3245,(R Z7330 u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,(R (R Z7661 u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1151,Z4552,Z1151,Z1151⟩,⟨(R u101 Z1995 101),Z5673,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2690 120),(R (R Z6844 u4 4) u68 68),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3715,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),(R Z5077 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2258 108),(R (R Z5988 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2926 57),(R Z7001 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,⟨(R u27 Z1554 27),(R Z5166 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2404,Z6590,Z2404,Z2404⟩,⟨(R u121 Z3132 121),Z7184,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z908 u22 22),Z4284,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1782,Z5380,Z1782,Z1782⟩,⟨Z2570,(R (R Z6774 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3277,(R Z7374 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z300,Z3566,Z7756,Z300⟩,⟨(R u8 Z1218 8),Z4616,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u121 Z2109 121),Z5716,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2758,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u108 Z595 108),Z3755,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1446,(R (R Z5094 u22 22) u78 78),Z1446,Z1446⟩,⟨(R u108 Z2274 108),(R (R Z6018 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2947 57),(R Z7041 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z765,Z4080,Z765,Z765⟩,⟨(R u91 Z1592 91),(R Z5193 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2438,(R (R Z6721 u4 4) u68 68),Z2438,Z2438⟩,⟨Z3177,(R Z7236 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z932,(R Z4352 u22 22),Z932,Z932⟩,⟨Z1821,(R Z5432 u22 22),Z1821,Z1821⟩,⟨Z2589,(R (R Z6791 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3306,Z7458,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3313,(R Z7465 u104 104),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),Z4376,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1852 108),(R Z5447 u22 22),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2594,(R (R Z6796 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨(R Z348 u72 72),Z3574,(R Z7772 u104 104),(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4640,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2134,Z5767,Z2134,Z2134⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6873 u4 4) u68 68),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3762,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1461,(R (R Z5100 u22 22) u78 78),Z1461,Z1461⟩,⟨(R u37 Z2291 37),Z6044,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),Z7053,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4104,Z773,Z773⟩,⟨Z1620,(R Z5213 u22 22),Z1620,Z1620⟩,⟨Z2449,(R (R Z6727 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3183,(R Z7249 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7544 u104 104),(R u65 Z28 65)⟩,⟨Z1004,Z4448,Z1004,Z1004⟩,⟨(R u101 Z1894 101),(R Z5474 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2642,(R (R (R Z6814 u4 4) u68 68) u85 85),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R Z7806 u104 104),(R u65 Z434 65)⟩,⟨Z1353,Z4704,Z1353,Z1353⟩,⟨(R u108 Z2158 108),Z5850,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2829 u56 56),(R Z6909 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z672,Z3816,Z672,Z672⟩,⟨Z1506,(R Z5126 u78 78),Z1506,Z1506⟩,⟨Z2335,Z6196,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7113 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4164 u78 78),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1655,Z5278,Z1655,Z1655⟩,⟨(R u108 Z2480 108),(R (R Z6744 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3206,Z7282,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R Z7629 u85 85),(R u65 Z68 65)⟩,⟨(R Z1067 u22 22),Z4520,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1958,Z5588,Z1958,Z1958⟩,⟨(R Z2672 u56 56),(R (R (R Z6831 u4 4) u68 68) u104 104),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z499,Z3666,Z499,Z499⟩,⟨(R u91 Z1387 91),(R Z5063 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),(R (R Z5970 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u120 Z2890 120),(R Z6961 u85 85),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z688,Z3854,Z688,Z688⟩,⟨Z1537,(R Z5151 u78 78),Z1537,Z1537⟩,⟨(R Z2379 u78 78),(R (R Z6464 u88 88) u104 104),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u108 Z3094 108),(R Z7150 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z830,Z4232,Z830,Z830⟩,⟨(R Z1737 u38 38),Z5330,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2557,(R (R Z6761 u4 4) u68 68),Z2557,Z2557⟩,⟨Z3260,(R Z7341 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3517,(R Z7680 u88 88),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1169,Z4572,Z1169,Z1169⟩,⟨(R u101 Z2000 101),Z5679,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u37 Z2703 37),(R (R Z6850 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3724,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R Z5082 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2263 108),(R (R Z5996 u4 4) u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2933 121),Z7007,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z751,Z3880,Z751,Z751⟩,⟨(R u27 Z1565 27),(R Z5175 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,(R Z6620 u104 104),Z2418,Z2418⟩,⟨(R u121 Z3143 121),(R Z7194 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,Z4308,Z918,Z918⟩,⟨Z1799,Z5397,Z1799,Z1799⟩,⟨Z2578,(R (R Z6779 u4 4) u68 68),Z2578,Z2578⟩,⟨(R u120 Z3292 120),(R (R Z7415 u85 85) u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R (R Z7489 u85 85) u88 88),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z4396,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z5454 u22 22),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2616,(R (R Z6801 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z355 8),Z3579,Z7783,(R u8 Z355 8)⟩,⟨Z1321,Z4656,Z1321,Z1321⟩,⟨(R Z2141 u44 44),Z5778,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2790 120),(R (R Z6877 u4 4) u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z628,Z3780,Z628,Z628⟩,⟨Z1473,(R Z5107 u78 78),Z1473,Z1473⟩,⟨(R u101 Z2304 101),(R Z6072 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R Z7060 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z777,(R Z4124 u78 78),Z777,Z777⟩,⟨Z1627,(R Z5220 u22 22),Z1627,Z1627⟩,⟨(R Z2458 u44 44),(R (R Z6731 u4 4) u68 68),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3193,Z7259,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R (R Z7573 u85 85) u88 88),(R u65 Z32 65)⟩,⟨(R Z1014 u4 4),Z4468,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1898 101),(R Z5481 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2647,(R (R (R Z6818 u4 4) u68 68) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3632,(R Z7814 u104 104),(R u65 Z450 65)⟩,⟨Z1357,Z4726,Z1357,Z1357⟩,⟨Z2163,(R (R Z5955 u4 4) u68 68),Z2163,Z2163⟩,⟨(R u120 Z2837 120),Z6917,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z676,Z3821,Z676,Z676⟩,⟨Z1513,(R Z5131 u78 78),Z1513,Z1513⟩,⟨Z2345,Z6256,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7122,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z796,(R Z4178 u78 78),Z796,Z796⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R u121 Z2516 121),(R (R Z6748 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3210,Z7297,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3460,(R (R Z7644 u88 88) u104 104),(R Z87 u68 68)⟩,⟨Z1141,Z4532,Z1141,Z1141⟩,⟨(R u37 Z1962 37),Z5606,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2678 120),(R (R Z6836 u4 4) u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3690,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1391 91),(R Z5067 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2251 108),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u120 (R (R Z2908 u88 88) u104 104) 120),(R Z6973 u88 88),(R u120 (R (R Z2908 u88 88) u104 104) 120),(R u120 (R (R Z2908 u88 88) u104 104) 120)⟩⟩,⟨⟨Z692,Z3861,Z692,Z692⟩,⟨(R Z1547 u78 78),(R Z5156 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2385,(R Z6540 u104 104),Z2385,Z2385⟩,⟨Z3100,Z7173,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z866 65),(R Z4256 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1760,Z5361,Z1760,Z1760⟩,⟨Z2562,(R (R (R Z6766 u4 4) u68 68) u85 85),Z2562,Z2562⟩,⟨Z3265,Z7356,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3524,Z7700,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4587,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5688,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u37 Z2716 37),(R (R Z6854 u4 4) u68 68),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z586 u4 4),Z3745,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1424 91),(R Z5087 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2267 108),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2939 121),(R Z7012 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z755,Z3885,Z755,Z755⟩,⟨(R u27 Z1572 27),(R Z5180 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2430,(R (R Z6714 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3155,Z7209,Z3155,Z3155⟩⟩,⟨⟨Z923,(R Z4324 u22 22),Z923,Z923⟩,⟨Z1812,Z5402,Z1812,Z1812⟩,⟨Z2582,(R (R Z6783 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3297,(R Z7430 u88 88),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R (R Z7504 u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z4416,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),(R Z5465 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2623,(R (R Z6805 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u8 Z362 8),Z3595,Z7787,(R u8 Z362 8)⟩,⟨Z1331,Z4668,Z1331,Z1331⟩,⟨(R u108 Z2147 108),Z5796,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u120 Z2794 120),Z6891,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z643,Z3787,Z643,Z643⟩,⟨(R Z1495 u85 85),(R Z5113 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2313 101),(R Z6124 u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R Z7074 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z781,(R Z4136 u78 78),Z781,Z781⟩,⟨Z1636,Z5249,Z1636,Z1636⟩,⟨Z2464,(R (R (R Z6735 u4 4) u68 68) u85 85),Z2464,Z2464⟩,⟨Z3198,(R Z7267 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R Z7595 u85 85),(R u1 Z40 1)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4480,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u101 Z1903 101),(R Z5491 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2655,(R (R (R Z6823 u4 4) u68 68) u88 88),Z2655,Z2655⟩⟩,⟨⟨Z472,Z3639,Z472,Z472⟩,⟨(R u27 Z1374 27),(R Z4916 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2188,(R (R Z5959 u4 4) u68 68),Z2188,Z2188⟩,⟨Z2843,Z6926,Z2843,Z2843⟩⟩,⟨⟨Z680,Z3825,Z680,Z680⟩,⟨(R Z1524 u22 22),(R Z5137 u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2353 u38 38),Z6364,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,(R Z7137 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z813,Z4192,Z813,Z813⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5314 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2532 121),(R (R (R Z6752 u4 4) u68 68) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3221,(R Z7308 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,(R Z7650 u88 88),(R u65 Z125 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4546,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5661,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2685 120),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,⟨(R u27 Z1396 27),(R (R Z5073 u22 22) u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2255 108),(R (R (R Z5983 u4 4) u68 68) u88 88),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2916 57),(R Z6993 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z728,Z3866,Z728,Z728⟩,⟨(R Z1551 u78 78),(R Z5163 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2394,Z6580,Z2394,Z2394⟩,⟨(R u57 Z3112 57),Z7179,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z904 u22 22),Z4272,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1765,Z5376,Z1765,Z1765⟩,⟨Z2566,(R (R Z6770 u4 4) u68 68),Z2566,Z2566⟩,⟨Z3271,(R Z7371 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3550,Z7738,(R (R Z295 u72 72) u78 78)⟩,⟨Z1206,Z4600,Z1206,Z1206⟩,⟨(R u121 Z2100 121),Z5705,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2738 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3750,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1428 91),(R (R Z5091 u22 22) u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2271 108),(R (R Z6012 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2944 121),Z7022,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z760,Z4060,Z760,Z760⟩,⟨(R u91 Z1586 91),(R Z5190 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2434,(R (R (R Z6718 u4 4) u68 68) u85 85),Z2434,Z2434⟩,⟨Z3172,(R Z7228 u88 88),Z3172,Z3172⟩⟩,⟨⟨Z929,(R Z4340 u22 22),Z929,Z929⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨Z2586,(R (R Z6788 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3303,Z7447,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7525,(R u65 Z24 65)⟩,⟨Z985,Z4432,Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z5470 u22 22),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2632,(R (R (R Z6809 u4 4) u68 68) u85 85),Z2632,Z2632⟩⟩,⟨⟨(R u8 Z369 8),Z3602,Z7795,(R u8 Z369 8)⟩,⟨Z1348,Z4684,Z1348,Z1348⟩,⟨(R u108 Z2154 108),Z5814,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2804,Z6901,Z2804,Z2804⟩⟩,⟨⟨(R Z666 u78 78),Z3810,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1500,(R Z5117 u78 78),Z1500,Z1500⟩,⟨(R u101 Z2322 101),Z6176,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R (R Z7099 u85 85) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4150 u78 78),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1648,Z5256,Z1648,Z1648⟩,⟨Z2471,(R (R Z6739 u4 4) u68 68),Z2471,Z2471⟩,⟨Z3202,(R Z7271 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R (R Z7607 u85 85) u104 104),(R u1 Z44 1)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4504,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z1938 101),(R Z5507 u22 22),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2662,(R (R (R Z6827 u4 4) u68 68) u88 88),Z2662,Z2662⟩⟩,⟨⟨Z481,Z3645,Z481,Z481⟩,⟨(R u91 Z1380 91),(R Z5057 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2197 108),(R (R Z5965 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2852,Z6936,Z2852,Z2852⟩⟩,⟨⟨Z684,Z3837,Z684,Z684⟩,⟨Z1530,(R Z5146 u78 78),Z1530,Z1530⟩,⟨Z2367,(R (R Z6418 u85 85) u104 104),Z2367,Z2367⟩,⟨(R Z3076 u44 44),(R Z7146 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z826 u78 78),Z4212,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1726,(R Z5319 u22 22),Z1726,Z1726⟩,⟨Z2547,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2547,Z2547⟩,⟨Z3251,(R Z7333 u88 88),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R (R Z7662 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1152,Z4556,Z1152,Z1152⟩,⟨(R u101 Z1996 101),Z5674,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2691 120),(R (R Z6845 u4 4) u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3716,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),(R Z5078 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2259 108),(R (R Z5990 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2929 57),Z7003,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z740,Z3875,Z740,Z740⟩,⟨(R u27 Z1558 27),(R Z5169 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2406,Z6592,Z2406,Z2406⟩,⟨(R u121 Z3136 121),Z7185,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z909 u22 22),Z4288,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1786,Z5381,Z1786,Z1786⟩,⟨Z2571,(R (R Z6775 u4 4) u68 68),Z2571,Z2571⟩,⟨Z3280,(R Z7375 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3568,Z7759,(R u8 Z308 8)⟩,⟨(R (R Z1223 u22 22) u56 56),Z4620,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2112,Z5735,Z2112,Z2112⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6869 u4 4) u68 68),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3756,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1447,(R (R Z5095 u22 22) u78 78),Z1447,Z1447⟩,⟨(R u108 Z2275 108),(R (R Z6020 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2948 57),Z7042,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4084,Z768,Z768⟩,⟨(R u91 Z1596 91),Z5196,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2439,(R (R Z6722 u4 4) u68 68),Z2439,Z2439⟩,⟨Z3178,Z7238,Z3178,Z3178⟩⟩,⟨⟨Z933,(R Z4360 u22 22),Z933,Z933⟩,⟨Z1824,(R Z5441 u22 22),Z1824,Z1824⟩,⟨Z2590,(R (R Z6792 u4 4) u68 68),Z2590,Z2590⟩,⟨(R u120 Z3307 120),Z7459,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35234 ok35234)
