import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s25069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131950724382750) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 9297996781644673400884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513271052884099144) (lf 666609719254876172) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1139548161054703804) (lf 6174670890) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 9740205143286557491204) (lf 1135014320159031342) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538661720085) (lf 891811142040076302) (lf 33538661720085) (lf 33538661720085)) (node (lf 7181492323) (lf 666610812995141646) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 13154107460) (lf 3162395) (lf 3162395))) (node (node (lf 954862087049461892) (lf 1144024265844047944) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738222026797) (lf 2023504) (lf 35738222026797) (lf 35738222026797)) (node (lf 139104396091621) (lf 7231862348601457147924) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)) (node (node (lf 55528894308389) (lf 1116985074618007580) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 738665111987978248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224480056518695862450) (lf 882790195534528538) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9328377880))) (node (node (node (lf 1597573) (lf 954855489308098600) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 1135039055815114816) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879316) (lf 738667313292935180) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70927023808625) (lf 107763951435844) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1206988891270258698) (lf 1116999922052169780) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9002857884217955877012) (lf 9933086740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130307497681093) (lf 90169483231246) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408169) (lf 130855172161606) (lf 3408169) (lf 3408169))) (node (node (lf 1261038683667218440) (lf 1080981571400237142) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570810925) (lf 1048627) (lf 68723570810925) (lf 68723570810925)) (node (lf 1957999) (lf 11812372500) (lf 1957999) (lf 1957999)) (lf 3277149)) (node (node (lf 99517413499013) (lf 1135009369000722460) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 96766150819848) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980549861) (lf 96768029442084) (lf 16980549861) (lf 16980549861)) (lf 125357412614168))) (node (node (node (lf 4630585349) (lf 837764098019508268) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585039) (lf 98415686901772) (lf 61027123585039) (lf 61027123585039)) (node (lf 1761493) (lf 1071953477733564428) (lf 1761493) (lf 1761493)) (node (lf 3416479) (lf 1441884) (lf 3416479) (lf 3416479))) (node (node (lf 11879424137) (lf 1144021520219095098) (lf 11879424137) (lf 11879424137)) (node (lf 9076653869361316282518) (lf 1466410) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108012517094375590) (lf 846754803861651470) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506485) (lf 15838576732) (lf 3506485) (lf 3506485))) (node (node (lf 15944730714125) (lf 1117019164512288870) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 6051171642093026263048) (lf 4362592315) (lf 4362592315)) (node (lf 9372026984762365821102) (lf 1062930883168305172) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178861)) (node (node (lf 11342766243) (lf 1144052852273938460) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 74775381278728) (lf 1794253) (lf 1794253)) (node (lf 13872528070710259515448) (lf 8781496945983028166692) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 95666840125468))) (node (node (node (lf 1105927) (lf 1144021519279570988) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 1112470481216372748) (lf 16174686383) (lf 16174686383)) (node (lf 14698569883) (lf 76974404534284) (lf 14698569883) (lf 14698569883)) (node (lf 3162383) (lf 103362683699260) (lf 3162383) (lf 3162383))) (node (node (lf 15944596496403) (lf 138551552344128) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 882808885621522483) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040943843) (lf 129751902421006) (lf 16040943843) (lf 16040943843)) (lf 3473729)) (node (node (lf 52231030431759) (lf 98959536390168) (lf 52231030431759) (lf 52231030431759)) (node (lf 1441222253865320504) (lf 81372987424776) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 958563) (lf 846761396367867930) (lf 958563) (lf 958563)) (lf 3449251)) (node (node (lf 101716705222821) (lf 1135001672419377196) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465223) (lf 792711609138135052) (lf 5436465223) (lf 5436465223)) (node (lf 17114816731) (lf 11006902308) (lf 17114816731) (lf 17114816731)) (lf 138551552344092)))) (node (node (node (node (lf 548869) (lf 138547794247710) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 693631313797922828) (lf 5704933395) (lf 5704933395)) (node (lf 2089087) (lf 8590589994) (lf 2089087) (lf 2089087))) (node (node (lf 900812293645844612) (lf 107214463828020) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337364) (lf 16577052686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15772442787) (lf 666610815545278478) (lf 15772442787) (lf 15772442787)) (node (lf 3293467) (lf 130855037943876) (lf 3293467) (lf 3293467))) (node (node (lf 2080579607) (lf 1026937276360065108) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504349) (lf 753715) (lf 33539064504349) (lf 33539064504349)) (node (lf 139104396091565) (lf 8781388850795878055956) (lf 139104396091565) (lf 139104396091565)) (lf 3260753)) (node (node (lf 88255274414894044026257412) (lf 1080958476085461020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 96766150393864) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121131093) (lf 84668570009626) (lf 8121131093) (lf 8121131093)) (lf 98965375057944))) (node (node (node (lf 1597575) (lf 1035920282600914984) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 1144052852273938496) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416773) (lf 76971988303884) (lf 16443416773) (lf 16443416773)) (node (lf 70926889590849) (lf 1071964475265761348) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 25840603750407) (lf 102263910039610) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564857) (lf 882803943590625306) (lf 1564857) (lf 1564857)) (node (lf 134706081079461) (lf 9529802766) (lf 134706081079461) (lf 134706081079461)) (node (lf 3522857) (lf 129749620588624) (lf 3522857) (lf 3522857))) (node (node (lf 32437673631771) (lf 1035953267949748324) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714816837451367415836) (lf 5239505895649074839560) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 61030076833839) (lf 846758099980615700) (lf 61030076833839) (lf 61030076833839)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 136347495432220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 846751502910849032) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547829) (lf 1071946878649974820) (lf 16443547829) (lf 16443547829)) (lf 136348770959384))) (node (node (node (lf 2483200005) (lf 900814492802809900) (lf 2483200005) (lf 2483200005)) (node (lf 131404458762415) (lf 693629112828510216) (lf 131404458762415) (lf 131404458762415)) (node (lf 2040023) (lf 846753704350023692) (lf 2040023) (lf 2040023)) (node (lf 3547567) (lf 129754184122462) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 116561319460928) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 108863463284806) (lf 8120639541) (lf 8120639541)) (node (lf 7449976939) (lf 107761669537806) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 15972810846) (lf 3506487) (lf 3506487))) (node (node (lf 51129237069837) (lf 1117024662070427760) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 639585920185647112) (lf 4228341807) (lf 4228341807)) (node (lf 70926084202605) (lf 1071938082557362196) (lf 70926084202605) (lf 70926084202605)) (lf 3309933)) (node (node (lf 15503581351) (lf 9150666016837537234984) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 1071931485487595528) (lf 1794255) (lf 1794255)) (node (lf 16712114361) (lf 107763145932836) (lf 16712114361) (lf 16712114361)) (lf 107214866432028))) (node (node (node (lf 4764803079) (lf 107214061174830) (lf 4764803079) (lf 4764803079)) (node (lf 16174686377) (lf 891811141905858572) (lf 16174686377) (lf 16174686377)) (node (lf 68725718556701) (lf 1071933684510851084) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293455) (lf 130854501072956) (lf 3293455) (lf 3293455))) (node (node (lf 46731190509587) (lf 954873085252239432) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558541550665754) (lf 12617441340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727060930667) (lf 693635709294297108) (lf 68727060930667) (lf 68727060930667)) (lf 3195205)) (node (node (lf 2885984291) (lf 138546786828312) (lf 2885984291) (lf 2885984291)) (node (lf 1630403) (lf 792718205939564552) (lf 1630403) (lf 1630403)) (node (lf 811091) (lf 882802294323183642) (lf 811091) (lf 811091)) (lf 3187075)) (node (node (lf 792726454291169416) (lf 9371846803936382615596) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 639588121490604044) (lf 6375989319) (lf 6375989319)) (node (lf 2072701) (lf 108863462883370) (lf 2072701) (lf 2072701)) (lf 94567328481310)))) (node (node (node (node (lf 286739) (lf 774711504212951080) (lf 286739) (lf 286739)) (node (lf 33538124898317) (lf 9372026955618059157562) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698602707) (lf 8781343810401557757964) (lf 14698602707) (lf 14698602707)) (node (lf 140204578824383) (lf 770090) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 221195) (lf 954870335466537012) (lf 221195) (lf 221195)) (node (lf 101716973625493) (lf 1112473780288176148) (lf 101716973625493) (lf 101716973625493)) (node (lf 59930162520101) (lf 6051225688587089690638) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490077) (lf 1062958370958999622) (lf 3490077) (lf 3490077))) (node (node (lf 14429642899) (lf 1080980471888609364) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 16576938076) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497500845) (lf 882786895388819476) (lf 130307497500845) (lf 130307497500845)) (lf 3359063)) (node (node (lf 99517413499043) (lf 837768490630152220) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520135) (lf 74773099266056) (lf 127007083520135) (lf 127007083520135)) (node (lf 8389566517) (lf 10335518746) (lf 8389566517) (lf 8389566517)) (lf 4496818200))) (node (node (node (lf 1335443) (lf 1116999921246863400) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 9372026969911710318676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098995421161226388) (lf 1071933684510441484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14167680482238421401664) (lf 13288996934) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 9961593105864873598986) (lf 954865384912748602) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564851) (lf 98417296883748) (lf 1564851) (lf 1564851)) (node (lf 1099008066820260004) (lf 96766553456654) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309867) (lf 129749620605008) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 1117018061242564708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139100906021037) (lf 6936606350433440595976) (lf 139100906021037) (lf 139100906021037)) (node (lf 110621361578709332299202606) (lf 8707745989688981749780) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3457381)) (node (node (lf 8412526040113556504708) (lf 1117002666804314140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 882780300064096264) (lf 745551) (lf 745551)) (node (lf 1040503) (lf 96768029753380) (lf 1040503) (lf 1040503)) (lf 139647305891864))) (node (node (node (lf 11074084997) (lf 1026927928967725100) (lf 11074084997) (lf 11074084997)) (node (lf 855780697969049742) (lf 135798813589512) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 2040009) (lf 107761535320076) (lf 2040009) (lf 2040009)) (node (lf 3227913) (lf 1441920) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 125357412614208) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 11811930163) (lf 3825541145) (lf 3825541145)) (node (lf 7449960547) (lf 891790797853736974) (lf 7449960547) (lf 7449960547)) (node (lf 3440955) (lf 15972958318) (lf 3440955) (lf 3440955))) (node (node (lf 51131384569877) (lf 1144046256076603504) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 6051198663690790535176) (lf 12819325103) (lf 12819325103)) (node (lf 1657395039200723052) (lf 130851816718356) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3457393)) (node (node (lf 22542605918217) (lf 9297969755648862617644) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 8389615675) (lf 90166128148516) (lf 8389615675) (lf 8389615675)) (lf 109964249595932))) (node (node (node (lf 13355786375) (lf 954870335063883822) (lf 13355786375) (lf 13355786375)) (node (lf 483379) (lf 9396215820) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 1071933684510867468) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3227925) (lf 891820486949388356) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 1026930679290298440) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610971) (lf 135802840416324) (lf 138001528610971) (lf 138001528610971)) (node (lf 68727060930661) (lf 693635711844433940) (lf 68727060930661) (lf 68727060930661)) (lf 3162439)) (node (node (lf 15235063971) (lf 1116991671687872536) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 693629114774667272) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007251) (lf 1062946279418331162) (lf 2007251) (lf 2007251)) (lf 3539325)) (node (node (lf 25841543503907) (lf 9298276000423524368428) (lf 25841543503907) (lf 25841543503907)) (node (lf 6375989263) (lf 6936642381429482881036) (lf 6375989263) (lf 6375989263)) (node (lf 70926889361469) (lf 1441834) (lf 70926889361469) (lf 70926889361469)) (lf 13086752798)))) (node (node (node (node (lf 1106053) (lf 878300894658461736) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1135023662652096576) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 7231862344203410636812) (lf 1744981) (lf 1744981)) (node (lf 140204243271870) (lf 882808892869345340) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269899) (lf 1035926879670681652) (lf 1269899) (lf 1269899)) (node (lf 6936804533563976614036) (lf 1112496870032703508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 13134604257418382426180) (lf 693632416530776078) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359011) (lf 108860241838150) (lf 3359011) (lf 3359011))) (node (node (lf 31337759285257) (lf 1135023667417153620) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221912093) (lf 15838666860) (lf 35738221912093) (lf 35738221912093)) (node (lf 8855504637150434525356) (lf 882802293920530452) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539287)) (node (node (lf 95119098552453) (lf 1080962874132037660) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 882802293115224072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980582645) (lf 129752707727386) (lf 16980582645) (lf 16980582645)) (lf 116557561364504))) (node (node (node (lf 1089541) (lf 1144021519011135528) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 9298276037806919712880) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 96766419238924) (lf 14430134471) (lf 14430134471)) (node (lf 3227907) (lf 1441872) (lf 3227907) (lf 3227907))) (node (node (lf 1171593) (lf 1116994971498381370) (lf 1171593) (lf 1171593)) (node (lf 1564823) (lf 11812134954) (lf 1564823) (lf 1564823)) (node (lf 131407143526599) (lf 1071953477867782158) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375413) (lf 1048656) (lf 3375413) (lf 3375413))) (node (node (lf 102264984453258) (lf 1144039659006836836) (lf 102264984453258) (lf 102264984453258)) (node (lf 138551150198964) (lf 76974940848136) (lf 138551150198964) (lf 138551150198964)) (node (lf 140203773452463) (lf 891794098670321684) (lf 140203773452463) (lf 140203773452463)) (lf 3424615)) (node (node (lf 3154452519) (lf 1117024657037197340) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 74772965359624) (lf 876635) (lf 876635)) (node (lf 2089207) (lf 1062946280089419812) (lf 2089207) (lf 2089207)) (lf 92368305192988))) (node (node (node (lf 13221601413) (lf 1116999921515298860) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 16577003528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869907) (lf 8781541968785162420236) (lf 6241869907) (lf 6241869907)) (node (lf 3244301) (lf 108864268189756) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 131954482479168) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1441911) (lf 16711622837) (lf 16711622837)) (node (lf 109412288176133265261609002) (lf 9530212366) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3350935)) (node (node (lf 17044242358287) (lf 1144050654123114616) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862583869) (lf 7231790284410349322248) (lf 70922862583869) (lf 70922862583869)) (node (lf 132507124990128) (lf 738675006653104154) (lf 132507124990128) (lf 132507124990128)) (lf 3252619)) (node (node (lf 1333096278779019272) (lf 9297996777246626889772) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8634058124478226382986) (lf 1071931486695702536) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980599019) (lf 11006623780) (lf 16980599019) (lf 16980599019)) (lf 131950724382748))) (node (node (node (lf 7305658333200028598407) (lf 1080971124630487086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532083) (lf 806225706689396750) (lf 1532083) (lf 1532083)) (node (lf 12913288357382577635406) (lf 9396289548) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3424537) (lf 107760730112068) (lf 3424537) (lf 3424537))) (node (node (lf 83418980840616371656237060) (lf 1117002668079775816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126003273486450842) (lf 1112519963132674118) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13429734148749317144620) (lf 8781343814799604269076) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195211)) (node (node (lf 55528088969251) (lf 131948911771676) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940559313576148996) (lf 693629117995892744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056403) (lf 103364428267546) (lf 2056403) (lf 2056403)) (lf 125353654517827)) (node (node (lf 58827831877675) (lf 9298239972726016966702) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714383) (lf 666609716838957068) (lf 16040714383) (lf 16040714383)) (node (lf 114852675792889672658288700) (lf 1071960072789655594) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 116561319460894))))) (node (node (node (node (node (lf 90117) (lf 131954482479134) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 954862082686713908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184725470322766) (lf 792718206208000012) (lf 184725470322766) (lf 184725470322766)) (node (lf 139105000128700) (lf 6308888618) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 9740205152082650513412) (lf 837768496066019380) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 98415820898318) (lf 64324987297813) (lf 64324987297813)) (node (lf 7181459491) (lf 792714907807285262) (lf 7181459491) (lf 7181459491)) (node (lf 3195163) (lf 1071964470836445252) (lf 3195163) (lf 3195163))) (node (node (lf 954862087049461892) (lf 1144024269602144328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738222026781) (lf 129754385449040) (lf 35738222026781) (lf 35738222026781)) (node (lf 132507057823949) (lf 738671708118220820) (lf 132507057823949) (lf 132507057823949)) (lf 3178833)) (node (node (lf 55528894341157) (lf 810742494416699420) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 90169080578056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007157) (lf 107762474844186) (lf 2007157) (lf 2007157)) (lf 92368305192984))) (node (node (node (lf 1138823) (lf 963862688562855976) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 1144046255204073536) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916741) (lf 96766418829324) (lf 14295916741) (lf 14295916741)) (node (lf 70927023808577) (lf 107763951452228) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 9887652997285959254020) (lf 1135006071473012788) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 466967) (lf 135799619190804) (lf 466967) (lf 466967)) (node (lf 130307497681061) (lf 738668412804562958) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424553) (lf 13288603718) (lf 3424553) (lf 3424553))) (node (node (lf 1261038683667202056) (lf 1117010364661170262) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723570810909) (lf 1466496) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129856929895) (lf 1062946279015677972) (lf 62129856929895) (lf 62129856929895)) (lf 3293533)) (node (node (lf 125906229502117) (lf 109955995140124) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 11812274184) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980549845) (lf 846766893926006820) (lf 16980549845) (lf 16980549845)) (lf 126453166161944))) (node (node (node (lf 1409392645) (lf 878304193461829676) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 806221308240166920) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150857) (lf 846753701934104588) (lf 14430150857) (lf 14430150857)) (node (lf 3449251) (lf 129754184122460) (lf 3449251) (lf 3449251))) (node (node (lf 1450125) (lf 109960491499584) (lf 1450125) (lf 1450125)) (node (lf 4362543157) (lf 974890) (lf 4362543157) (lf 4362543157)) (node (lf 1108016365720617126) (lf 882783597659455502) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 15972810844) (lf 3359031) (lf 3359031))) (node (node (lf 33537051025429) (lf 1135033559263707238) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592303) (lf 639585916695986184) (lf 4362592303) (lf 4362592303)) (node (lf 9372026984762097385646) (lf 1071938082557263892) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3195245)) (node (node (lf 11745435815) (lf 1144046255204073502) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 74773099675656) (lf 1925325) (lf 1925325)) (node (lf 13872528070710259515448) (lf 882795692287361060) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 98965375057948))) (node (node (node (lf 1006706695) (lf 810743599766863918) (lf 1006706695) (lf 1006706695)) (node (lf 11879686313) (lf 806234502648332300) (lf 11879686313) (lf 11879686313)) (node (lf 16846119067) (lf 76972122931212) (lf 16846119067) (lf 16846119067)) (node (lf 3211535) (lf 12617236540) (lf 3211535) (lf 3211535))) (node (node (lf 29138736029715) (lf 139647305891904) (lf 29138736029715) (lf 29138736029715)) (node (lf 67623924883483) (lf 882808889044140092) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846282987) (lf 130851414065166) (lf 16846282987) (lf 16846282987)) (lf 3522881)) (node (node (lf 10551816850382935736334) (lf 102258473926680) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 8707529810309797806088) (lf 565315) (lf 565315)) (node (lf 958547) (lf 882790193923702810) (lf 958547) (lf 958547)) (lf 3473785)) (node (node (lf 97318121808009) (lf 1144008871808335916) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 6936615359831718608908) (lf 6376005711) (lf 6376005711)) (node (lf 17114816699) (lf 1062939680603734052) (lf 17114816699) (lf 17114816699)) (lf 139647305891868)))) (node (node (node (node (lf 155655) (lf 138551552344094) (lf 155655) (lf 155655)) (node (lf 33538124898341) (lf 1080966172667019322) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586579) (lf 693631314603229196) (lf 6107586579) (lf 6107586579)) (node (lf 70927023726687) (lf 6308986922) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1138699) (lf 900818890849321012) (lf 1138699) (lf 1138699)) (node (lf 93091568007182266614972436) (lf 98415821193230) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8634112179769926238370) (lf 666610816350584846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326235) (lf 13154385988) (lf 3326235) (lf 3326235))) (node (node (lf 5838675991) (lf 1035944471856726100) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 1466460) (lf 68723570860085) (lf 68723570860085)) (node (lf 132507057627309) (lf 738671711339446292) (lf 132507057627309) (lf 132507057627309)) (lf 3293521)) (node (node (lf 95119098552483) (lf 1116987273641295900) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768226848834) (lf 846751500763217928) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121131061) (lf 84668704227354) (lf 8121131061) (lf 8121131061)) (lf 107214463729688))) (node (node (node (lf 1204363) (lf 1080956278874701864) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 9150666034429723279432) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295802005) (lf 76972122521612) (lf 14295802005) (lf 14295802005)) (node (lf 70926889525313) (lf 108863462965318) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 43433863667727) (lf 107214866481210) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515687) (lf 98416626204698) (lf 1515687) (lf 1515687)) (node (lf 130307497435301) (lf 882802293517877262) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162411) (lf 130849266434128) (lf 3162411) (lf 3162411))) (node (node (lf 50029859676187) (lf 1035953271707844708) (lf 50029859676187) (lf 50029859676187)) (node (lf 95509714830349899516968988) (lf 5460866824533992112136) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 110621361578709332567834702) (lf 103364025614356) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 138546787123228) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512009) (lf 103363220307976) (lf 13490512009) (lf 13490512009)) (node (lf 16443416757) (lf 90168543756324) (lf 16443416757) (lf 16443416757)) (lf 136352529055768))) (node (node (node (lf 4630683653) (lf 900827139401121836) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 806234502379896840) (lf 131403519221903) (lf 131403519221903)) (node (lf 1745097) (lf 882782498147827724) (lf 1745097) (lf 1745097)) (node (lf 3383707) (lf 130853695766622) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 117657073008704) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 12013928528) (lf 4362543145) (lf 4362543145)) (node (lf 7315742819) (lf 8707745986390446866446) (lf 7315742819) (lf 7315742819)) (node (lf 3522871) (lf 1048670) (lf 3522871) (lf 3522871))) (node (node (lf 51131384569883) (lf 1135039056821846128) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341791) (lf 78074452492296) (lf 4228341791) (lf 4228341791)) (node (lf 62129856946257) (lf 81372451143700) (lf 62129856946257) (lf 62129856946257)) (lf 3342701)) (node (node (lf 15503515783) (lf 9372026945722454507560) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 74775381377032) (lf 1925327) (lf 1925327)) (node (lf 136905708437688) (lf 8781532974780047196196) (lf 136905708437688) (lf 136905708437688)) (lf 9328656412))) (node (node (node (lf 1543626759) (lf 900815592314437678) (lf 1543626759) (lf 1543626759)) (node (lf 1080961229026328744) (lf 76973800669196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1567320846287716436) (lf 76974404632588) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3326223) (lf 12617515068) (lf 3326223) (lf 3326223))) (node (node (lf 29139004497941) (lf 963880280748900424) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 135802840121412) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129722712109) (lf 792718206744870932) (lf 62129722712109) (lf 62129722712109)) (lf 3227973)) (node (node (lf 2886000675) (lf 1080958476085461016) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 6936669400828223897608) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 96767358664730) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3219847)) (node (node (lf 828755251310133384) (lf 9371900847131911159852) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (node (lf 70926889607277) (lf 11811815466) (lf 70926889607277) (lf 70926889607277)) (lf 98965375057950)))) (node (node (node (node (lf 548883) (lf 878296496611885096) (lf 548883) (lf 548883)) (node (lf 59927477723179) (lf 1080973869248479296) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134419) (lf 693631317019148300) (lf 14430134419) (lf 14430134419)) (node (lf 140204511772910) (lf 15838576682) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 352267) (lf 963869285632622644) (lf 352267) (lf 352267)) (node (lf 103915996881045) (lf 96766955773972) (lf 103915996881045) (lf 103915996881045)) (node (lf 64328745918533) (lf 7231817309306648477710) (lf 64328745918533) (lf 64328745918533)) (node (lf 3359007) (lf 1071965570347958342) (lf 3359007) (lf 3359007))) (node (node (lf 14429642887) (lf 1117009265149542484) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977645) (lf 1466462) (lf 35738221977645) (lf 35738221977645)) (node (lf 139104127393965) (lf 81369229508628) (lf 139104127393965) (lf 139104127393965)) (lf 3408215)) (node (node (lf 125905692565667) (lf 98960341893148) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093634) (lf 9127149576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564565) (lf 1062934181703286810) (lf 7852564565) (lf 7852564565)) (lf 13086752792))) (node (node (node (lf 1597587) (lf 1134999474403246120) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 9372081013107238862932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 882802293383659532) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1071965574777389126) (lf 3162371) (lf 3162371))) (node (node (lf 927837190347636870) (lf 1026922978950807610) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466535) (lf 12013830180) (lf 1466535) (lf 1466535)) (node (lf 1099004218327990436) (lf 96766553473038) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326251) (lf 130849266450512) (lf 3326251) (lf 3326251))) (node (node (lf 85232590957988797898440714) (lf 1117018065000661092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100905971885) (lf 7231754255613330292744) (lf 139100905971885) (lf 139100905971885)) (node (lf 140203907735783) (lf 882786899415564308) (lf 140203907735783) (lf 140203907735783)) (lf 3539301)) (node (node (lf 8412526040113757855876) (lf 1080980466318344220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 107761266884616) (lf 876623) (lf 876623)) (node (lf 974951) (lf 96768029851684) (lf 974951) (lf 974951)) (lf 139651063988248))) (node (node (node (lf 13221568645) (lf 1080958477897957420) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731410598) (lf 135798813605896) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 136353804878024) (lf 882782501369053196) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326217) (lf 882808887232200764) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 126453166161984) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 11812135006) (lf 8120639529) (lf 8120639529)) (node (lf 8255299691) (lf 108861181181966) (lf 8255299691) (lf 8255299691)) (lf 3506491)) (node (node (lf 51131384569869) (lf 1144046259834699888) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 666607514460258312) (lf 17114325179) (lf 17114325179)) (node (lf 132507192107185) (lf 9933160468) (lf 132507192107185) (lf 132507192107185)) (lf 3482023)) (node (node (lf 31338833158153) (lf 837764092986343468) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925339) (lf 130851011411976) (lf 1925339) (lf 1925339)) (node (lf 8523833403) (lf 90166262366244) (lf 8523833403) (lf 8523833403)) (lf 116561319460892))) (node (node (node (lf 13355835527) (lf 1026916381881040942) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 16577036300) (lf 417827) (lf 417827)) (node (lf 1567320846287667228) (lf 76974404648972) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3277077) (lf 107758314192964) (lf 3277077) (lf 3277077))) (node (node (lf 83418980732527781374738436) (lf 1035937874786959432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221082) (lf 108863664291910) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 62129722662957) (lf 693635712649740308) (lf 62129722662957) (lf 62129722662957)) (lf 3211591)) (node (node (lf 1017911383462019235) (lf 116553870213144) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55530236715013) (lf 693629115579973640) (lf 55530236715013) (lf 55530236715013)) (node (lf 2007219) (lf 1071953478673088538) (lf 2007219) (lf 2007219)) (lf 3359103)) (node (node (lf 32438747504683) (lf 9372062976718496792620) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731087) (lf 7231790286609372577804) (lf 7449731087) (lf 7449731087)) (node (lf 68726792364093) (lf 129754184122410) (lf 68726792364093) (lf 68726792364093)) (lf 109960491499550)))) (node (node (node (node (lf 1138821) (lf 92368305389608) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 1144030862041055296) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 738667310877016076) (lf 51132995625029) (lf 51132995625029)) (node (lf 70927023841401) (lf 12617908284) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1155085) (lf 1080962875944468532) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 98416223551508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13134604257418382426148) (lf 738668407033200654) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227941) (lf 13288325190) (lf 3227941) (lf 3227941))) (node (node (lf 1261021641035644936) (lf 1144030862913814612) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723839311917) (lf 15972810803) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298240007368015970476) (lf 891809493175287828) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178845)) (node (node (lf 125905692598437) (lf 1116991671687872540) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 891809492369981448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712114405) (lf 130852219371546) (lf 16712114405) (lf 16712114405)) (lf 116561319460888))) (node (node (node (lf 872488965) (lf 878297596391964716) (lf 872488965) (lf 872488965)) (node (lf 34637770743823) (lf 9372063014101892137072) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430036119) (lf 96766419255308) (lf 14430036119) (lf 14430036119)) (node (lf 3252619) (lf 129754184122448) (lf 3252619) (lf 3252619))) (node (node (lf 11879440521) (lf 1116999922454822970) (lf 11879440521) (lf 11879440521)) (node (lf 2023615) (lf 103366105989162) (lf 2023615) (lf 2023615)) (node (lf 131407143297191) (lf 7231970431693979353102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391797) (lf 130850474541136) (lf 3391797) (lf 3391797))) (node (node (lf 119857170497674) (lf 1144039662764933220) (lf 119857170497674) (lf 119857170497674)) (node (lf 138551150198956) (lf 8707493781512778776584) (lf 138551150198956) (lf 138551150198956)) (node (lf 9372026984762366017742) (lf 81370035126292) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3457383)) (node (node (lf 6912548903) (lf 1135039055815114780) (lf 6912548903) (lf 6912548903)) (node (lf 12175328519692063621130) (lf 74773099577352) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023655) (lf 1071953479344177188) (lf 2023655) (lf 2023655)) (lf 107213658325020))) (node (node (node (lf 11074183301) (lf 1135001673426501676) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 1112518859460280328) (lf 11879702701) (lf 11879702701)) (node (lf 8255152219) (lf 891789700623810572) (lf 8255152219) (lf 8255152219)) (node (lf 3260685) (lf 12617121852) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 136348770959424) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 129754184122419) (lf 16711622825) (lf 16711622825)) (node (lf 16040960235) (lf 1062927584633520142) (lf 16040960235) (lf 16040960235)) (lf 3375425)) (node (node (lf 34636696870927) (lf 1144050657881211000) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441187619047702584) (lf 666607517010395144) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175186096) (lf 90170288537626) (lf 16175186096) (lf 16175186096)) (lf 3375481)) (node (node (lf 1333096278779002888) (lf 900814488306450476) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 15906480325) (lf 5460875833932270125068) (lf 15906480325) (lf 15906480325)) (node (lf 16980599003) (lf 90168544182308) (lf 16980599003) (lf 16980599003)) (lf 136348770959388))) (node (node (node (lf 1122313) (lf 1116988374428614702) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 806234502782550030) (lf 1466531) (lf 1466531)) (node (lf 12913288357382577569822) (lf 1062926486464200716) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473689) (lf 13154091076) (lf 3473689) (lf 3473689))) (node (node (lf 98966046916740) (lf 1117002671837872200) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998078618) (lf 655411) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788193594314407980) (lf 693635715065659412) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244363)) (node (node (lf 55528357404707) (lf 837761893560287260) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940565910645915652) (lf 738665108498317320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056371) (lf 8707709964190497603610) (lf 2056371) (lf 2056371)) (lf 131950724382787)) (node (node (lf 58827026554915) (lf 9372026949020989390894) (lf 58827026554915) (lf 58827026554915)) (node (lf 130855776862350) (lf 81373255860236) (lf 130855776862350) (lf 130855776862350)) (node (lf 139105067180221) (lf 107757508788266) (lf 139105067180221) (lf 139105067180221)) (lf 117657073008670))))) (node (node (node (node (node (lf 155653) (lf 136348770959390) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 1135006070465888308) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 184725470322760) (lf 7231817308207136849932) (lf 184725470322760) (lf 184725470322760)) (node (lf 139105000063164) (lf 655402) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11342520455) (lf 878304193998700596) (lf 11342520455) (lf 11342520455)) (node (lf 93089501971846011145191444) (lf 9529876494) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15504023779) (lf 6936642382528994508814) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 107760730226756) (lf 3244315) (lf 3244315))) (node (node (lf 116560313360516) (lf 963886877818667092) (lf 116560313360516) (lf 116560313360516)) (node (lf 68723839311931) (lf 8590590003) (lf 68723839311931) (lf 68723839311931)) (node (lf 132507057823917) (lf 738671708923527188) (lf 132507057823917) (lf 132507057823917)) (lf 3211601)) (node (node (lf 88253503491431971867082756) (lf 837764092583575580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 8707601867903835865096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389599349) (lf 882790197950447642) (lf 8389599349) (lf 8389599349)) (lf 94567328481304))) (node (node (node (lf 1204359) (lf 1026913083346157608) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 1135043453861691456) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916693) (lf 846753699786473484) (lf 14295916693) (lf 14295916693)) (node (lf 70927023743041) (lf 13154779204) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 918828891447050372) (lf 1135014320561684532) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123072213014) (lf 96767358427162) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 125909316706469) (lf 96766553047054) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457321) (lf 6308986960) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 1117010368419266646) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 1048695) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129856929839) (lf 1071953478270435348) (lf 62129856929839) (lf 62129856929839)) (lf 3342685)) (node (node (lf 125905692565637) (lf 116553870213148) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1062946278210371592) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980549813) (lf 882795691481841700) (lf 16980549813) (lf 16980549813)) (lf 131950724382744))) (node (node (node (lf 2483134469) (lf 94567328645164) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 806222407751811080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711868629) (lf 103363488743436) (lf 16711868629) (lf 16711868629)) (node (lf 3482023) (lf 130853695766620) (lf 3482023) (lf 3482023))) (node (node (lf 1450121) (lf 109964249595968) (lf 1450121) (lf 1450121)) (node (lf 3825639465) (lf 107763951239219) (lf 3825639465) (lf 3825639465)) (node (lf 9076870067985174806694) (lf 882783598464761870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 1048668) (lf 3408183) (lf 3408183))) (node (node (lf 51129237069845) (lf 1135033563021803622) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592287) (lf 7305550239107557474312) (lf 4362592287) (lf 4362592287)) (node (lf 9372022478413690945710) (lf 81372451045396) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3244397)) (node (node (lf 15503532199) (lf 8855211866882985787432) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 9127559176) (lf 1679499) (lf 1679499)) (node (lf 1693419988264583224) (lf 882795693092667428) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 107214463729692))) (node (node (node (lf 1543577607) (lf 837765197531136046) (lf 1543577607) (lf 1543577607)) (node (lf 132503030833321) (lf 98415686270988) (lf 132503030833321) (lf 132503030833321)) (node (lf 137453652033690) (lf 9395994636) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244303) (lf 103362683715644) (lf 3244303) (lf 3244303))) (node (node (lf 46730922074131) (lf 139651063988288) (lf 46730922074131) (lf 46730922074131)) (node (lf 94902964506261946789871642) (lf 12616958003) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1941613) (lf 9530507278) (lf 1941613) (lf 1941613)) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 4295196696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 8781316786604770230280) (lf 581699) (lf 581699)) (node (lf 958515) (lf 84667764391962) (lf 958515) (lf 958515)) (lf 3506553)) (node (node (lf 101716168319113) (lf 8855337969871575646252) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 639588119208902668) (lf 7449747535) (lf 7449747535)) (node (lf 16846119099) (lf 103365904662570) (lf 16846119099) (lf 16846119099)) (lf 139651063988252)))) (node (node (node (node (lf 286727) (lf 139647305891870) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 1135009369000771642) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 84671790792716) (lf 14698586323) (lf 14698586323)) (node (lf 70927023595583) (lf 753706) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 106507) (lf 900827139937992756) (lf 106507) (lf 106507)) (node (lf 103916265447589) (lf 78073916481550) (lf 103916265447589) (lf 103916265447589)) (node (lf 1876069) (lf 81373390077966) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 108857960038470) (lf 3375389) (lf 3375389))) (node (node (lf 2080563219) (lf 1035944475614822484) (lf 2080563219) (lf 2080563219)) (node (lf 33539064438813) (lf 974940) (lf 33539064438813) (lf 33539064438813)) (node (lf 139104127590605) (lf 96766955700244) (lf 139104127590605) (lf 139104127590605)) (lf 3342673)) (node (node (lf 99517145063587) (lf 1135001672419213340) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 74772159741960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389566565) (lf 10335420442) (lf 8389566565) (lf 8389566565)) (lf 102263909990424))) (node (node (node (lf 1335435) (lf 1080971124227833896) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 9372026963314640552008) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 9395585036) (lf 16443416725) (lf 16443416725)) (node (lf 70926621089857) (lf 108863463063622) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 9961593097067773902854) (lf 900822189384204346) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515671) (lf 12013748250) (lf 1515671) (lf 1515671)) (node (lf 134705543946405) (lf 891809492772634638) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195179) (lf 8590688336) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 1080989264223535204) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399665325) (lf 5682227753418909384712) (lf 103916399665325) (lf 103916399665325)) (node (lf 110620845065368920025317422) (lf 882786896999645204) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375461)) (node (node (lf 8412490009117514285188) (lf 139646432968732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495625) (lf 882780299124572168) (lf 13490495625) (lf 13490495625)) (node (lf 9298276040562678857908) (lf 882802294994272292) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 138547794247704))) (node (node (node (lf 4630814725) (lf 954870334929666092) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 74770213584904) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040021) (lf 882782498953134092) (lf 2040021) (lf 2040021)) (node (lf 3178761) (lf 15839133804) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 117660831105088) (lf 1812127763) (lf 1812127763)) (node (lf 4362543129) (lf 11811913779) (lf 4362543129) (lf 4362543129)) (node (lf 8255283307) (lf 882783600880680974) (lf 8255283307) (lf 8255283307)) (node (lf 3359035) (lf 130857722298476) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 1135039060579942512) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341883) (lf 8707502788712033533960) (lf 8523341883) (lf 8523341883)) (node (lf 70926084202577) (lf 9932881940) (lf 70926084202577) (lf 70926084202577)) (lf 3285391)) (node (node (lf 8486285992611741450374) (lf 6862999537914772619308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695883) (lf 9127575560) (lf 1695883) (lf 1695883)) (node (lf 2056315) (lf 108862657576996) (lf 2056315) (lf 2056315)) (lf 13086752796))) (node (node (node (lf 2617368583) (lf 900827139535339566) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 9395658764) (lf 1466419) (lf 1466419)) (node (lf 1567303803656110108) (lf 9396011020) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3358995) (lf 1062952874743267388) (lf 3358995) (lf 3358995))) (node (node (lf 46731190542357) (lf 963880284506996808) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528627387) (lf 13154803780) (lf 138001528627387) (lf 138001528627387)) (node (lf 68726792478821) (lf 6936669407425293664276) (lf 68726792478821) (lf 68726792478821)) (lf 3260741)) (node (node (lf 87650737709102135901454371) (lf 1144008871808172056) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1859779) (lf 7231817306008113594376) (lf 1859779) (lf 1859779)) (node (lf 2056437) (lf 96767358779418) (lf 2056437) (lf 2056437)) (lf 3391869)) (node (node (lf 828759099802173576) (lf 9298239971626505338924) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5302181903) (lf 6051198665889813790732) (lf 5302181903) (lf 5302181903)) (node (lf 70926889492573) (lf 11811913770) (lf 70926889492573) (lf 70926889492573)) (lf 102263909990430)))) (node (node (node (node (lf 548899) (lf 783718703467708456) (lf 548899) (lf 548899)) (node (lf 59926403964941) (lf 1135017065582231616) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 738667307521572876) (lf 14698569875) (lf 14698569875)) (node (lf 1148555360443678910) (lf 15972810794) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1155211) (lf 1026919680415924276) (lf 1155211) (lf 1155211)) (node (lf 134702859460773) (lf 96766956331028) (lf 134702859460773) (lf 134702859460773)) (node (lf 64328745918501) (lf 693632413309550606) (lf 64328745918501) (lf 64328745918501)) (node (lf 3440927) (lf 108860241739846) (lf 3440927) (lf 3440927))) (node (node (lf 117657878806662) (lf 1117009268907638868) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738221977629) (lf 15838576691) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298240007368016167116) (lf 81370169032724) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424599)) (node (node (lf 125906229436579) (lf 954862082686615580) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1062924286098227208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564533) (lf 84670986027034) (lf 7852564533) (lf 7852564533)) (lf 109960491499544))) (node (node (node (lf 1597603) (lf 1135014319756378152) (lf 1597603) (lf 1597603)) (node (lf 1062952877763625100) (lf 9150621006130030886998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248672278) (lf 891809492638416908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3187075) (lf 11811913808) (lf 3187075) (lf 3187075))) (node (node (lf 1171597) (lf 1080966174479351866) (lf 1171597) (lf 1171597)) (node (lf 1466519) (lf 11006828580) (lf 1466519) (lf 1466519)) (node (lf 1892455) (lf 11812323342) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 15838576720) (lf 3440943) (lf 3440943))) (node (node (lf 85232590957989897410068490) (lf 1135032459752079460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916332548268) (lf 630578720796672008) (lf 103916332548268) (lf 103916332548268)) (node (lf 132507192058031) (lf 891794096254402580) (lf 132507192058031) (lf 132507192058031)) (lf 3359079)) (node (node (lf 1368103) (lf 1135023662652096540) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 108860778528776) (lf 745539) (lf 745539)) (node (lf 974935) (lf 96768029868068) (lf 974935) (lf 974935)) (lf 9328377884))) (node (node (node (lf 10000375941) (lf 1080971124496269356) (lf 10000375941) (lf 10000375941)) (node (lf 1071953480082833550) (lf 9127223304) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794139) (lf 891789698207891468) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 107764756545596) (lf 3178765) (lf 3178765))) (node (node (lf 14161191059) (lf 126456924258368) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 1441843) (lf 8120639513) (lf 8120639513)) (node (lf 7449960491) (lf 9530114062) (lf 7449960491) (lf 7449960491)) (lf 3277117)) (node (node (lf 10478164998020038606868) (lf 1135043454868357240) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 792714907404632072) (lf 17114325167) (lf 17114325167)) (node (lf 16175186156) (lf 1062930884510711828) (lf 16175186156) (lf 16175186156)) (lf 3391859)) (node (node (lf 10920724715757726105608) (lf 7379535393577343860780) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1794187) (lf 9127854088) (lf 1794187) (lf 1794187)) (node (lf 8255266875) (lf 11006509092) (lf 8255266875) (lf 8255266875)) (lf 125353654517788))) (node (node (node (lf 13355901063) (lf 1026927929101942830) (lf 13355901063) (lf 13355901063)) (node (lf 417811) (lf 1062926485121556492) (lf 417811) (lf 417811)) (node (lf 52232909938719) (lf 129751768203276) (lf 52232909938719) (lf 52232909938719)) (node (lf 3375385) (lf 13153992772) (lf 3375385) (lf 3375385))) (node (node (lf 83418980840616371656237074) (lf 1035937878545055816) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1126004373065261234) (lf 13289021510) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68727060930605) (lf 693635712783958036) (lf 68727060930605) (lf 68727060930605)) (lf 3227975)) (node (node (lf 1351717) (lf 1144046255204073496) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266882) (lf 84671522357256) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2056439) (lf 7231970438291049119770) (lf 2056439) (lf 2056439)) (lf 3383707)) (node (node (lf 58827026571307) (lf 9372080991117006307372) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714439) (lf 7305577262904345001996) (lf 16040714439) (lf 16040714439)) (node (lf 114852675792889672658419804) (lf 12616957994) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 109964249595934)))) (node (node (node (node (lf 1204357) (lf 107213658521640) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 1135032458745249856) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327672045637) (lf 90169349013516) (lf 64327672045637) (lf 64327672045637)) (node (lf 70927023841393) (lf 891820490170613828) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1206980094170578948) (lf 1080971125033140276) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9002857885867424759956) (lf 135799618895892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13134604253569890156580) (lf 792723703900438542) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309861) (lf 1071965570348073030) (lf 3309861) (lf 3309861))) (node (node (lf 1261038683667218452) (lf 1144030866671910996) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311901) (lf 15973376110) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298226494919463764140) (lf 96766956109844) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195229)) (node (node (lf 125906229469349) (lf 1135006070465789980) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 96766150705160) (lf 1646665) (lf 1646665)) (node (lf 16712114389) (lf 10335813658) (lf 16712114389) (lf 16712114389)) (lf 117657073008664))) (node (node (node (lf 1409359877) (lf 810742500255236140) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810447) (lf 9372081028500401651824) (lf 61026049810447) (lf 61026049810447)) (node (lf 118211661586583) (lf 11812306956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 130853695766608) (lf 3318163) (lf 3318163))) (node (node (lf 1450127) (lf 1135009370007896122) (lf 1450127) (lf 1450127)) (node (lf 1368215) (lf 135802302988330) (lf 1368215) (lf 1368215)) (node (lf 1108016365720846534) (lf 846754801445732366) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424565) (lf 770140) (lf 3424565) (lf 3424565))) (node (node (lf 119859250946186) (lf 1080990367493259366) (lf 119859250946186) (lf 119859250946186)) (node (lf 138551150149804) (lf 8781280757807751200776) (lf 138551150149804) (lf 138551150149804)) (node (lf 9372026984762366017710) (lf 81370169344020) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539303)) (node (node (lf 6912532515) (lf 1144046255204073500) (lf 6912532515) (lf 6912532515)) (node (lf 1695949) (lf 9127460872) (lf 1695949) (lf 1695949)) (node (lf 2023639) (lf 7231970443788607258660) (lf 2023639) (lf 2023639)) (lf 94562496643100))) (node (node (node (lf 13221666949) (lf 1135014320024813612) (lf 13221666949) (lf 13221666949)) (node (lf 11879702697) (lf 1112519958971924488) (lf 11879702697) (lf 11879702697)) (node (lf 6241869851) (lf 76971988615180) (lf 6241869851) (lf 6241869851)) (node (lf 3293453) (lf 12617220156) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 136352529055808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858458792) (lf 129754184212588) (lf 136351858458792) (lf 136351858458792)) (node (lf 15906726115) (lf 9530228750) (lf 15906726115) (lf 15906726115)) (lf 3408193)) (node (node (lf 52228882915343) (lf 1144052853146370172) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705601592) (lf 666607517815701512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175169712) (lf 738675009874329626) (lf 16175169712) (lf 16175169712)) (lf 3408249)) (node (node (lf 97318121824421) (lf 1080958476085624876) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758931085) (lf 5682236762817187397644) (lf 13758931085) (lf 13758931085)) (node (lf 16980598971) (lf 129753378816036) (lf 16980598971) (lf 16980598971)) (lf 136352529055772))) (node (node (node (lf 40134926082057) (lf 1116999921649516590) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466515) (lf 98415820488718) (lf 1466515) (lf 1466515)) (node (lf 6913040483) (lf 5682263785514463297550) (lf 6913040483) (lf 6913040483)) (node (lf 3490073) (lf 1062957271447470148) (lf 3490073) (lf 3490073))) (node (node (lf 116558232961156) (lf 1135017066589290568) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 1466448) (lf 1548349) (lf 1548349)) (node (lf 13429788191944845590572) (lf 792723704303091732) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260747)) (node (node (lf 29140078370853) (lf 92363272028188) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 7231862342004387381256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859795) (lf 846761400931418138) (lf 1859795) (lf 1859795)) (lf 9328361496)) (node (node (lf 58827831894059) (lf 837768491032854580) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271052884099144) (lf 8707529812508821061644) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139104664527037) (lf 13153894442) (lf 139104664527037) (lf 139104664527037)) (lf 125353654517790))))) (node (node (node (node (node (lf 286725) (lf 136352529055774) (lf 286725) (lf 286725)) (node (lf 90068884532266470469812234) (lf 9298239976024551850036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5839167571) (lf 7305604284502109274124) (lf 5839167571) (lf 5839167571)) (node (lf 139104597409980) (lf 129749620490282) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 13490266249) (lf 98965375156276) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337380) (lf 12013649934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15504007331) (lf 7231790287708884205582) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 129755526299716) (lf 3277083) (lf 3277083))) (node (node (lf 1677910035) (lf 1026937272601968724) (lf 1677910035) (lf 1677910035)) (node (lf 33539064504365) (lf 8590909520) (lf 33539064504365) (lf 33539064504365)) (node (lf 139104396091597) (lf 90169885884436) (lf 139104396091597) (lf 139104396091597)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 94562295316508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 738665114269679624) (lf 1630279) (lf 1630279)) (node (lf 8121131109) (lf 108861986488346) (lf 8121131109) (lf 8121131109)) (lf 95666840125464))) (node (node (node (lf 1335431) (lf 1026927928699289640) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1144050653250650176) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 882782497342308364) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926889590897) (lf 1062957276011003972) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1171471) (lf 1144021519816441908) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 96767358984218) (lf 1515699) (lf 1515699)) (node (lf 134706081079493) (lf 846754799298101262) (lf 134706081079493) (lf 134706081079493)) (node (lf 3506473) (lf 753744) (lf 3506473) (lf 3506473))) (node (node (lf 17044376608787) (lf 1135024766928781398) (lf 17044376608787) (lf 17044376608787)) (node (lf 95507501207548606221221916) (lf 2023552) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129856897071) (lf 7231970434992514236436) (lf 62129856897071) (lf 62129856897071)) (lf 3162463)) (node (node (lf 125906229436549) (lf 131948912050204) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1071953477465128968) (lf 13490512069) (lf 13490512069)) (node (lf 16443547861) (lf 11006197796) (lf 16443547861) (lf 16443547861)) (lf 131954482479128))) (node (node (node (lf 4630618117) (lf 107213926957100) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 666607515064238088) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761481) (lf 8781496932788888633356) (lf 1761481) (lf 1761481)) (node (lf 3514795) (lf 1441886) (lf 3514795) (lf 3514795))) (node (node (lf 96766553849992) (lf 116557561364544) (lf 96766553849992) (lf 96766553849992)) (node (lf 3825639449) (lf 107763951657028) (lf 3825639449) (lf 3825639449)) (node (lf 1925227) (lf 882783598598979598) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 15838576734) (lf 3424567) (lf 3424567))) (node (node (lf 33537051025421) (lf 1117024658312331376) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523358271) (lf 639585919246123016) (lf 8523358271) (lf 8523358271)) (node (lf 1974385) (lf 9932865556) (lf 1974385) (lf 1974385)) (lf 3260781)) (node (node (lf 15503515811) (lf 1080956277062369320) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 1062924286098636808) (lf 1695939) (lf 1695939)) (node (lf 1693423836756623416) (lf 882795693226885156) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 102263909990428))) (node (node (node (lf 2617319431) (lf 95666840272942) (lf 2617319431) (lf 2617319431)) (node (lf 16174686381) (lf 1112496869495832588) (lf 16174686381) (lf 16174686381)) (node (lf 51133398294557) (lf 1062926485121892364) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260687) (lf 129754989428796) (lf 3260687) (lf 3260687))) (node (node (lf 29139004465171) (lf 954873081494143048) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665770) (lf 12617932860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129722712165) (lf 6051225691885624573972) (lf 62129722712165) (lf 62129722712165)) (lf 3178821)) (node (node (lf 1335331) (lf 131948911755288) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 693629112224530440) (lf 1614019) (lf 1614019)) (node (lf 1007715) (lf 10335109146) (lf 1007715) (lf 1007715)) (lf 3539321)) (node (node (lf 828759099802173604) (lf 9150485875051465343020) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465167) (lf 78074720927756) (lf 5436465167) (lf 5436465167)) (node (lf 9372081034554964132026) (lf 107763951239210) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 92368305192990)))) (node (node (node (node (lf 548871) (lf 139651063988254) (lf 548871) (lf 548871)) (node (lf 59926403964965) (lf 9298239979323086733370) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 8707556834106585333772) (lf 14295916691) (lf 14295916691)) (node (lf 115457138711701987074490430) (lf 129749620588586) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122891) (lf 954862086377865268) (lf 122891) (lf 122891)) (node (lf 103916265447573) (lf 806229005626982420) (lf 103916265447573) (lf 103916265447573)) (node (lf 59930162520133) (lf 8707529813608332689422) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391773) (lf 13288210502) (lf 3391773) (lf 3391773))) (node (node (lf 5838725143) (lf 1080980468130512980) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860077) (lf 2023516) (lf 68723570860077) (lf 68723570860077)) (node (lf 139104127590573) (lf 846758097832984596) (lf 139104127590573) (lf 139104127590573)) (lf 3539285)) (node (node (lf 125905424130211) (lf 1144008871808172060) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 74772965048328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389566549) (lf 84670985928730) (lf 8389566549) (lf 8389566549)) (lf 9328656408))) (node (node (node (lf 1597579) (lf 1116985075893731368) (lf 1597579) (lf 1597579)) (node (lf 130304812884109) (lf 9298239993616737894484) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470204565) (lf 1062926485121482764) (lf 134704470204565) (lf 134704470204565)) (node (lf 14167680482238421467248) (lf 108863463080006) (lf 14167680482238421467248) (lf 14167680482238421467248))) (node (node (lf 9961593105863866925062) (lf 900827140340645946) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023609) (lf 84670986248218) (lf 2023609) (lf 2023609)) (node (lf 1099008066820260036) (lf 96766553358350) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244331) (lf 770128) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 1080989267981631588) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 630578717441228808) (lf 139100906021045) (lf 139100906021045)) (node (lf 110621361578709332567638062) (lf 107762072190996) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391845)) (node (node (lf 8412526037914533249156) (lf 1080973869248479260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 110514207752328) (lf 882780299929878536) (lf 110514207752328) (lf 110514207752328)) (node (lf 991351) (lf 891809494249029668) (lf 991351) (lf 991351)) (lf 138551552344088))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 10000343173) (lf 10000343173)) (node (lf 131404458745999) (lf 135798813179912) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711852233) (lf 882782499087351820) (lf 16711852233) (lf 16711852233)) (node (lf 3211529) (lf 15973351534) (lf 3211529) (lf 3211529))) (node (node (lf 82814444134824463330082835) (lf 125353654517824) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120705081) (lf 11812135004) (lf 8120705081) (lf 8120705081)) (node (lf 7315742763) (lf 891790796914212878) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 15838740588) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 1144046255204073483) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 5682263782215928414216) (lf 4228243487) (lf 4228243487)) (node (lf 70926084186193) (lf 129752305074196) (lf 70926084186193) (lf 70926084186193)) (lf 3309935)) (node (node (lf 1384489) (lf 810742495222071340) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 1062924286098653192) (lf 1794243) (lf 1794243)) (node (lf 8389615707) (lf 8781541981979301953572) (lf 8389615707) (lf 8389615707)) (lf 109960491499548))) (node (node (node (lf 4764852231) (lf 954858787842981934) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 12013633548) (lf 434227) (lf 434227)) (node (lf 1567320846287716380) (lf 1062926485121908748) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3391763) (lf 108864805060676) (lf 3391763) (lf 3391763))) (node (node (lf 46732801155093) (lf 1026930675532202056) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 16577495108) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930565189677) (lf 7231817312605183361044) (lf 59930565189677) (lf 59930565189677)) (lf 3342661)) (node (node (lf 11208532131) (lf 98960341893144) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 7305604282303086018568) (lf 1613893) (lf 1613893)) (node (lf 2007267) (lf 11812421658) (lf 2007267) (lf 2007267)) (lf 3416479)) (node (node (lf 828759099802157192) (lf 9372026947921477763116) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449862223) (lf 792714907673067532) (lf 7449862223) (lf 7449862223)) (node (lf 70926889492541) (lf 11811930154) (lf 70926889492541) (lf 70926889492541)) (lf 9328656414)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810740301231980584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 1080980466318344256) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 792723703766220812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204511772862) (lf 1048618) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1171595) (lf 1026927929504596020) (lf 1171595) (lf 1171595)) (node (lf 134702322458773) (lf 135801498402836) (lf 134702322458773) (lf 134702322458773)) (node (lf 59930162274341) (lf 84671925010446) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490079) (lf 13288308806) (lf 3490079) (lf 3490079))) (node (node (lf 13745439023113) (lf 1135023663659057236) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311925) (lf 15839158380) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298240007368016167084) (lf 9932455956) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490135)) (node (node (lf 99517413531813) (lf 1026919677798285340) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 74775380967432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852433461) (lf 84670986043418) (lf 7852433461) (lf 7852433461)) (lf 109964249595928))) (node (node (node (lf 7158066364012550996100) (lf 1144006673658003496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 9372026971011221946454) (lf 1433647) (lf 1433647)) (node (lf 12618104419007622332438) (lf 96766419140620) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 11811930192) (lf 3195139) (lf 3195139))) (node (node (lf 11879440525) (lf 1080971125435793466) (lf 11879440525) (lf 11879440525)) (node (lf 1564839) (lf 16577232932) (lf 1564839) (lf 1564839)) (node (lf 13208400242012121219110) (lf 1062946278613024782) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506479) (lf 15972810832) (lf 3506479) (lf 3506479))) (node (node (lf 120409073868947) (lf 1135032463510175844) (lf 120409073868947) (lf 120409073868947)) (node (lf 1135011022429913260) (lf 630578720930889736) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140203907735727) (lf 108861583835156) (lf 140203907735727) (lf 140203907735727)) (lf 3408231)) (node (node (lf 2751782947) (lf 1080989262411497500) (lf 2751782947) (lf 2751782947)) (node (lf 876611) (lf 891787501600555016) (lf 876611) (lf 876611)) (node (lf 2040055) (lf 11812503588) (lf 2040055) (lf 2040055)) (lf 13086474268))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410574) (lf 12013600776) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376104027) (lf 108861046964236) (lf 6376104027) (lf 6376104027)) (node (lf 3195149) (lf 882808889648119868) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 131950724382784) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1466544) (lf 12416622761) (lf 12416622761)) (node (lf 8255266859) (lf 78073916162062) (lf 8255266859) (lf 8255266859)) (lf 3309885)) (node (node (lf 10478164998020038606860) (lf 1135043458626453624) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139650796044462) (lf 6936642379230459625480) (lf 139650796044462) (lf 139650796044462)) (node (lf 132507124990128) (lf 792723704705744922) (lf 132507124990128) (lf 132507124990128)) (lf 3473779)) (node (node (lf 1333096278779019300) (lf 7822257251347178405932) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1925259) (lf 8781713103371979554824) (lf 1925259) (lf 1925259)) (node (lf 17114833147) (lf 11006607396) (lf 17114833147) (lf 17114833147)) (lf 125357412614172))) (node (node (node (lf 13356032135) (lf 1080959577409585198) (lf 13356032135) (lf 13356032135)) (node (lf 1482931) (lf 135799082319884) (lf 1482931) (lf 1482931)) (node (lf 69825364418591) (lf 130851279847436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408153) (lf 1071964470836330564) (lf 3408153) (lf 3408153))) (node (node (lf 83418980840616371454885892) (lf 1080973874818842696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029082) (lf 16577511494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68726792429613) (lf 84672327663636) (lf 68726792429613) (lf 68726792429613)) (lf 3162443)) (node (node (lf 24741763391523) (lf 98959536406556) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953868501719538221060) (lf 8707556831907562078216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056419) (lf 846761398515499034) (lf 2056419) (lf 2056419)) (lf 3309953)) (node (node (lf 58826892337187) (lf 1080959575597252654) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893165199) (lf 666609716033650700) (lf 13893165199) (lf 13893165199)) (node (lf 114852675792889672658419772) (lf 1062952873400696874) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 116557561364510)))) (node (node (node (node (lf 1335429) (lf 900827139132686376) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1117024657037197376) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 8781388846397831544844) (lf 51132995510293) (lf 51132995510293)) (node (lf 70927023841345) (lf 107763951337540) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1206988890263601156) (lf 1116991672963498036) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002839869819446395028) (lf 12013699092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13134604257418382180388) (lf 7231862345302922264590) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375401) (lf 129755660517446) (lf 3375401) (lf 3375401))) (node (node (lf 10330428896601853558792) (lf 1026938372113596502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661785629) (lf 16577839214) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298240007367613317292) (lf 96766956126228) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244381)) (node (node (lf 125905424130181) (lf 102258876825628) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 96766150803464) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712114357) (lf 1062934183045595162) (lf 16712114357) (lf 16712114357)) (lf 125353654517784))) (node (node (node (lf 2483101701) (lf 878300894926897196) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 9372081032898448162936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108003719927611542) (lf 1062946278478807052) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326211) (lf 11811930204) (lf 3326211) (lf 3326211))) (node (node (lf 1155209) (lf 1135014320964337722) (lf 1155209) (lf 1155209)) (node (lf 2023591) (lf 417834) (lf 2023591) (lf 2023591)) (node (lf 1108016365720846502) (lf 103363622961166) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473717) (lf 130849266450524) (lf 3473717) (lf 3473717))) (node (node (lf 981886983751221386) (lf 1117019160754192486) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 630578723212591112) (lf 1564735) (lf 1564735)) (node (lf 8855513644349823500462) (lf 9932767252) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539307)) (node (node (lf 6912598055) (lf 1135043453861691420) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 1062924286098538504) (lf 1679555) (lf 1679555)) (node (lf 2039929) (lf 103365099356196) (lf 2039929) (lf 2039929)) (lf 107213926793244))) (node (node (node (lf 13221798021) (lf 1144008872681259052) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849705) (lf 806222408020246540) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087579) (lf 9395896332) (lf 6376087579) (lf 6376087579)) (node (lf 3326221) (lf 1062952873400959036) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 138547794247744) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 130853695840366) (lf 1531963) (lf 1531963)) (node (lf 16846266603) (lf 1071934784022495246) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 52228882882575) (lf 1144052856904466556) (lf 52228882882575) (lf 52228882882575)) (node (lf 11806492703664705601592) (lf 666607517949919240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1007733) (lf 96767358353434) (lf 1007733) (lf 1007733)) (lf 3424633)) (node (node (lf 92919941079177) (lf 1116987273641459756) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480269) (lf 639588115719241740) (lf 15906480269) (lf 15906480269)) (node (lf 17114816747) (lf 130852890460196) (lf 17114816747) (lf 17114816747)) (lf 138547794247708))) (node (node (node (lf 9740061028098481635332) (lf 1135002772938129454) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482805) (lf 846775145766289422) (lf 1482805) (lf 1482805)) (node (lf 6778806307) (lf 6051198666989325418510) (lf 6778806307) (lf 6778806307)) (node (lf 3522841) (lf 107760730210372) (lf 3522841) (lf 3522841))) (node (node (lf 116560313360530) (lf 1135017070347386952) (lf 116560313360530) (lf 116560313360530)) (node (lf 35738222026805) (lf 974928) (lf 35738222026805) (lf 35738222026805)) (node (lf 139104127639781) (lf 6936714443421567451156) (lf 139104127639781) (lf 139104127639781)) (lf 3293515)) (node (node (lf 55528357437477) (lf 1080956277062172700) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 738665111048454152) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859763) (lf 882790194729222170) (lf 1859763) (lf 1859763)) (lf 13086457880)) (node (node (lf 58827831861283) (lf 8855274923874838855732) (lf 58827831861283) (lf 58827831861283)) (node (lf 184723389923400) (lf 8781316788803793485836) (lf 184723389923400) (lf 184723389923400)) (node (lf 139105000128748) (lf 13288128554) (lf 139105000128748) (lf 139105000128748)) (lf 125357412614174))))))
set_option maxRecDepth 524288 in
private def p25069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99c063807b0112156c225853701fa239c41987ad1e9e1e2443f48e78c521f2c47388c69eb32114314885a9eaf026413c85e305f53d5615286c30c963d4e3ad85c48ff7042c08487fa9ea3025c04a807b018d3d3e08488089e9b1b7c3b0875e927f0c4c49f4f4b813202540f98ded1abe05246114d05813202546828ce702922fb27a4c5a10c053d1e0908f459e521d92150c27705413cfe0ec85c51e4f1a943a987629e1f1404300493f85a616bc137858b02fa1ee62e282870f3b20bc3ae44c384ce1572142c79d09860a143dc46778b42140425782c58aee17fa142c89f058a09bc3ed87a901d624fc17e8f270cee190435d8285051205d40be81810b06164442b893112aa143c78785fe9e4f048c08e807d021623e42238922927f1f6c44f8099127e0c8c1848f26927f1f6c44f8099012a00ac00d87a901f603ac5f8889999da0524694479d89861e743ed488f8b4a180a38cc5a50bae180a324c71906b61924371479d8f3a00ac00d80fd0986223c47c879d12261ee444c84470f52248c16880ed0216047433a86790c96190c38886df05a211a44aa84470b4a248c46d88050b6a042c1a28ee508ee25642eb860305fa0d6a447c4c30f72223c3d448e788d2226604c80951a8e36440a08c64911f006c1ce802300fa022443d87da91171d8433c487b813202545ba8b3902922f123cec4c30f721104491844b11f20f34011802f072a006c04487a900fa239c49f85bb0b6a042c2d5802d11b61e744ac86250c3e0d1c4a38955102221ec0dc888b0c0617fc199850110ae24c40d6817f1705222e2dd82d10aee177426088b9055609c415286c30c9619d434f811f03aa037c0ba829e8f3b130c3dc84411246112c47c83cd004600bc1ca801b01121ea403e88e7127e16ec085879d111614cc30a85770979222e3dc84c30f52112c47c8441079a008c01783951246042c00d808900fa239c49f88db0f3a16ec4a3862b12aa175c30b479d80fa0d5443d8789837219ea261c44d09861e743c487b88e771d4c39d47899e6e223c21983cd078a00bc011801b08a202241ca837f0f12222c03e88e711323d0c79f88949e8716dc2cd88eb0556172a79fc37117653cde2db859f05b2172a261c5b70f720f14017802d0056008c00d827f0986172c2cd859d070a06bc228810101123cdc7a1879f1e7e23ba7a1c1811e861e540778d069e870dc46e44b51920a0472261c4510985242e78a8674920b20bc33b44c3889a130a475c4850981239e1c48bb489871e74011801b01121ee4162827f0b6e00ac08084c30f1e1e643c083450b2e09bc3be831501e23d0a417c76f0d75130e0178433079a008c1ca82ab058a09bc2da810b105e239c463807d0986048433a864b0d860a941a287f690df178c30b44c3837606e4485886f0986204429c890f0c4a246a417c099012e03bc41787f31a9a32340ae8cf69127192c36182a48f3b16dc3dc802b0046006c5a885cb05b21134224845102022414449879d11d6022479f4f4385123d0635d86410dba0d6a351c7610d453cfe077882e9e7b1dd439a4b518b3e2d44224889296a311245a84f378f32241c473818100fa2e0a5a8c7b90b36247c0c0859d120a00b42cf801b035e00ac011845102021e7404488eb01de01f45a84f359e6e0482417c07d16c11ee63dc882e904704741528ef90ce91ee679a882b0046006c226844908a21e0c04488211046042c3dc4811839214d426147b9812e0254063826710361f9c3dc8811059a0d1479dc0ed1e730c6408e8f3786b619e43b086de9e6b206c2db862b0c4a20cc41b85990bae172c799c2a90c2d3cc62cc85ca8ea31d4c3a8457b8af60b0233dc2d103b2048435287530cf53cbe2d4829e9e5b1b6c1ad4f2b8bae17fc11286029e53191c33e4f2792aa3c4445c4f2584f216e42f18580907b20f40bf817d112920f6427818110793c8e467817f10890a6e13b829a853f09dc14f4c3f987e37cc10c8c22987f08341078c3e9e4325544ac861f11b53c7e10d8de485cf09c41734f1d9b72305c10a8da09e371cd43ba86749e3305fc0eb4f17842a133c27d4f158eea1c4212bc5d70c29095612a82b704ad3c4e0b781cc8ce71d34339429984ee0a62303c6070ada1812788c2790bba0be2787c57709610bce13c82f286c30d0c1b082a51df21b6a51cc5bb038e121c25f4a1f943e28e430f8a3a9e1b169c25747458e8a1bae3ac86ea9db7016476d4245848a0a9435a8f0b8ec21b1a1cbc369072d07be0e284c283d307a415581ee9e130724783c485097d080e04982028d571da4355463b813e196431d86eb06f13c162378f038cb63c063a687208d630d8c24b804d06f118f631e86b09dff136c1ec469d8e521a72356c76b0d593bae77586ac830f01140c3809f811a027a057c08f015d1c4e21a856b0e263bf63b787548de31da43784efb854a1ae477cc7750d853bde35587690ca93bd603780ae9de71954778c7690cc13bbe3b486809ddb1a0c775c76b0cc53ba63a487290cb9061e0c3869b8cb21d6434d4ee7868209c40f9830105cd3b9620384349dc716ec0e282c09dc309c40f9830105c93b7e1fc80b29dbb063c0cf80369db70f741c04ed98392131276bc1c5097d3b5623e849a9da70b0c137818306260a1a51ac5b30b6a28d20ccc47d096d062e0c58199006d25c616182cd12e1) (q (ReplayFast.packedGroup 6 0x1e1c3c6864b0a1204a43668ee10f09158e3d28097012a076c31a885f0b46112c22080c700f61fec2b188c311f21fcc3e78623059e0d1448081210bae218c3e086750bfe21ac456864b0a1204a43668ee11091158e0ed863510be168c2258441079a0f5c011802f072a15543d287fb012e0254063807b078a006c1c0856311b620143ed82cd068a048433c86430dbe217c2ae850910ae0c641ad45638b460b5409086750cfa192c32387110eca158c2dd81c5098215dc2be86030862219c16b829303cd158e2d785c50ac6161c49486a5123d1e960ed82690c691dee2eb881b0c8919260e284c08aab14042ff855d0aaa15d42eb825f0fde151231ac1db0c92235c3bd844d128e188c4a887a511ae20043e088b50682168c2eb860305fa17fc2dc844d128e0b541eb83c50fb204a442286170c6a0aa4075889b102a0ccc42948458b46175c2ff86030b720f5c1e2802b0036109407d82770666160428c84851089214e0ce85188ef719243ec890f11ae026442982450ef622d413c8f110bba0cbc17e82fb11360cfc16185971e821e0a3bdc649121e214c46b834106061e9416686350252200231ac2710ef6026404b808b19ea33c463e8cf307c6115c20187030c6a200437b815f077604742ea88878cfa0ba432386d290a703b43d247ef838a23aa3f1c7db0c421f8a35dc6410d761e0a324c64903b60f14017802b0036217c46d85af0c42238c2dc85d70fde214c2b785830b4616942d088c7110e0e1446782c90b8a1d6c32587110c2e211415b84c1070e227c465844711861e3c08088a986e203bc697489f821e101c21b48538bae16e479985d70b720f5c1e288530c2e211415882b7127d214e225802f00560f5422384170bae16e41eb83c50c2e250c422464983b60f54017802b0c5a22a42dc85d70f82214c45c834111fa112c22389130f52248c20b82cd021616d42038617108a0adc4a5856f0b4a130444f838705fe192421b494b8b72175c1eb83c50c2e2114154894385620adc2c084850bae180c4a185fe91fb16e442985d707ae0f1442281c50c2e0aa4158880511fa24fe30185ff127e250e28c822b1e56079a49fc3cd005e008c24288eb0b0210e41ca48fd91f20f1404c8097005e006c2d185a112260dfc49888df86e2360c664815d1d0121162eb85b907ae0f3442248d396a21e0a454c6250c5a076c42f895890f716dc79847b984de162c3dc48778b4214042ff47b98b5e0b243dc48678056006c07d486386aa14dc0e1825890bf16dc429c2db1e61211630b8645107b0d5429f48378b423c3a419c2b7055207b2415c5b705b6172a414c5b70b9520862d785891dca171441987109037154c2ff481783ae0a9477c869e902b169414f47ed82ca0a9478586948fd3054c69547e782a2302a3e0c3531ead1e0e13782888d4b0e2421b46458b72175c309460d9236188c46346058f9618b43ec45658aca257431488e28acb188c30d88de850b16242e241db83b60a14011801b0aca18b43118951106e1ec4302891b08960224480807d10f61f8a302c2cf0b121834302812301da1f8a302c5af0c09183604b809500f601f448080c7088e20343f182670ff60d140768f3910bd15960ed82850b5e238c3c7881b05aa159446386450c1a01f435288c30cea111c32587ef11961fec38884771dc918362c482d50b5e048c302c67d0c8e1d942e2456585aa16bc1e6802f0046112c22083951186232c03e810b024219d433e864b0c8e1b0c38887650b8a158c2b28587086a10dc467860d07120a9446981b5069316ec47542458056006c07e41db850a076c1a485d70b72185c309833f06a60d5429086050f0609143c7862d0f491e0e40d862d1055091608482d50b5e02643c185a10bfe143c13587c10c5a22d443b885304e206e40f982451abe05746f747c19152219c4228f4b0f951e0e2d787c10c5a22a44338783119d1f062d788b510ee24b43c1c2710372161c7aa46058fde18b440043498bae16e4016802b0036185c30982b1067e0d4c1aa85210a66218c30288fd069216942d087e70fde1fb43fb87eb02021ff40d782ff01de24fc0c087e919fe142441e46058b5e1e0c3c787870f321e8c16981b90b1217143ad875f0c96190c39a86df03320d6c3cf82fd0a02181a1a4c8630a4216bc015801b05aa042447e85a50b4204041a48815104220a4412881701de06fc23e811d1e3612da1a4c02d0b4a006c2d081af0b060b541a487c10c0a20f604a833504ce08ca3e0c26f0b4216942c18509107a1f040758d0491fb218c1eb83d5012e0254017802d0056008c00d85ff0a02154c2458581082e111c04480c690c7025c04a80230036168c22585ff0112154c06347c185a616bc3e081b91ea90d262d78863110606e41a482711ea920ce3ba875a8f1316bc7a941db850a076c33dc67b0c52189c46b467b929618b446f41db850a1e247ac81db10661eb47a788df05a619ec7a8807d11fa0984225887f122e0d0c79d87de8cf7250c7a7867a9287025c0da81bb0372250c43f853306aa09620edc2850b5e18a42c2881b0f1e0b4c2e287650c8e19f40ed86a580fa230c2258447118e232c085811d0c8b03b43e541db85a616bc2e287630c8a1a942dc8f3f03b606d40dd8f2311a614cc7834f3f85a616bc79f48e78ea61a923c4c285012e025401580230036) (ReplayFast.packedGroup 6 0x1be639487768daf1ca436b46398eb218e237ac7590de91a663b486988c671da431946f78ed21c9a2b5c7570ad5136639f84d887771bf41dd46c98df60eea363c6f907751b1637f83ba8d331bdc1dd42a58d920a92337c6c7054919b636282a482db1a640b640cf8cda033a31bc66f019d005e31b80168c7f18fc00b46398c72005a319c633002d22a61f6808f1de9228e02983808dc70d9c3714711812a1c42324c5bb0c91095e2dc82568e030d9c38048118b76204244dc5bb1e1107be2dd81ee827b026409e4139813204e209fc099027d0e6e1b4839a87270da41c94887812e3b7a059c0970165184e2dc861291070b3c4b842fb84f20bea17cc27905f118562dc86148277026409d441786d6105a052c09501490dfe1b3837e8c3316e430c40dd84fa037214ec277053913062dd84c090ff16ec76c44c58b76131225ec5bb097921be2ca8ed290d716ec76b44bf8b7612fa1ccc36907310e561b4839489170db4245437d86ce0df21c2c36707090e0e1b3838287030d9c1c0417384f605ca21fc5bd087d21962d78a3490b70d9c76d45c3811a050406585c30145073625d81cc90af172c327485387ea0f623a7c7290e9d2126305852e908b011c10c84970c752056046881490831e54040881785a2205a40ac03b1029194e36c8652902b2054406481b8086011467f48158e0a195c04e480d87461002404c5f308dd06ce034879483570a942b58efd0d89007e0d9801f03551f0e3e183e907d63aca365c2a50dca1b2a341c76b0d05201632786578ed6195a400c36700be0e023a6ce530bda395a390c7210e9a1bb23fdc5e10c2d1fde2f984fa85ef09e417b47398ec21ce23aac7550ad51fce6c782e11c111fbe01381ac8d2f1cac34b47eb8e3a1c123a1c7430ed61c123efc0f70ce31d6433846818d021da437347158ec21c52129c1c304a50bd613c82f48f9f0f64270c4e309c216023e5c36700a60eb41c047c38f6a3a4c1f78e8c8f6b0f941f18e9c8f6300cc1ec47ad8bba0bd23d4c36d0b011b563a686d48cbf1b6432f46b591161ad238ec76b0e391e9601d87988f4700ec04f479987661e1a3cac03b01051a1e3a686868f1f01c41d483968f1b09442a247878ee2027a3c2c42b01f91df62f9877c8f0310ac069805d01f91df610d815309f63ba4050477b877e0f143b9c27d04f600da3b8cee909f51d26394874909f5126602384988ebf06ec0cc47358e521d22388c3dd01491c0602f83828dd316e41a9886e8c2f16e430b46e380a60eb41c146cd85b607b22b2c5651e4119ee33d88db12aa18ac4a3418782d2061a330c0810cc21da432646c38e020eea35ec5cb0e091a960238693813e19f61ff86778cbe1b6438646518eb21942325c76b0e850ba6138812905d1191e13882e88c831dd43b9463588be0574097460d879a027a2e5c76b0dd1170e09785639dde195224cc09d06ee0f3632f86d90ddd00be01781db1ca10a2637186e50ee1058e3b086bc805f058c2dc82db0b96166c2ce85831e6e1f0404b8863079a0f5c1e28095003600ac063855d020201ec043851d05121264017878c89330c1424c42898056006c08087c10c1a0b3401782710ac6170c09085d10cfa228c48b872b01de1b04144402f805e0f1400d8385115a220c45888a91165183601783c500360e143ca87990f3e0dc419c8e548b8709c43e082cd0ac6048433a867d0eea1cac36686c10b860ba22e3c0ef0f05170e1388095067208c40ba82870fd604a43e1456388921fea0b1c7c1012e218c1e6809502c622e44aa8271060a174406387a900f60b3440287db021204a444381208aab1dd43664163859e16bc3e0809710c60f340b18555117a12641af86df0ec21d7c2e34499812a0bf417f83011146126442d4555859e16bc04a85850b861d7c3b086df06be0bf418283170636220c4208499832e08c21e6c34106862192172c5af0b8d058e16785af012e218c3e080950c5222f443f82710682031c3d688090fbe01ec7a781290606048433a87750d861a4c36682a502c608e4172402383b60f1404b8095005e006c31a885f0ac6008c13480c700f6021c1bf88f90fe6230c3ca86770b5e188c167810911de240409088630c8a14cc33a886b0a4223cc32581bf0e6a0662122c19d0669008e2b1801b078a00bc1ce837f03b618d442f86770046244c498837100360f14017839d06fe244c3ed8245079a03b43d443cd813202546968bf3050b0524677402380460b54167878e8047158c00d83c5005e0e741bf86350132025401188c70cee233c1b88e7b1b0631440a487ca80471264352856300360f14017839d06fe18d40ed86230046183404c80970cee203446f8938804716f41ce83cd0046175c30b864505520adc15c8533072e10fc14285710eca1dec323867d03da01ec091812102121ed407687f689331a942de8563073a076c31a83d7079a008c3cc85890f1e188c3d885d70c2e191415c8533072e1e8c21f82850ae21d742ff85550c8213943cf872f06e211f424c46a5873a158c0ed885f08a519e604c832f1e210a162d782850bae17142c185870b1217fc2808906850b16bc142891a8c8738e4718839f1c49158e0ed863510be0f5c1e68097005e008c2d1844b08820e542aa85630f1e1e043cf87a90efa188c16783450b0e16bc3d885c50bae218c3e0875b0bfe))) (q (q (ReplayFast.packedGroup 6 0x3f7e1d284ca9fbb11141ca4fdb80de0e3a7e1cfc3013d3f66305847a8ee31dc40514fd780de0e32475c45d11d53f5639084708d171a2c3924fd38e4211b27e8c67708053f3e01d80630eda02b43ca8081069e04240dc873e9f9b133c1034fcb8086053c04e46ff899e369a265cb83018a36da0adc06907190566020836308ba024438287030e0e172c3638ef10ca20ddc26584cd015a0204041841d08361bfc0ac815b05a206e43364fc98d7a0dda7e3c1491f8b011c04e4fc3842a369a7e0c3ab0111147e79b81a88a2f145c1e1851e9f7f072425f45d98bb2176c1ec4fbd896612c479dc05d074e3cea7ddc019004e06c27dcc39f07fd3ede2eb85fe9f6b162c2e24fb38b1e11a42fc4fb18b1e0b3418b85c684af0d5429b82569f5f162408e8f450b813eb608484ed81de0472217c629059e10ba1bac37506c613b434c4fab87ce10047ca80ae9f53136c28d4fa78bae185a7d2c45708dd3e8e0228fa18432027a7cfc6f50e5d1ce62a683fc8e2b1ce438a84b70ad210d2307c8b50c1d1c4e03484570e253e7647386be8d43075c350849a8df70f4c28c46a18df61a82217c5c11e9a0d72213c42f084d3e6e7c783fe9f33238c3264f6f8d5a195c04684cf042a1b1c04f8455000e3dbc09f412d8d5a195c04684cf042a1b1c050809f025a001c1034ee58a3e14642ec8ee49bef08646fb4959811a08340b489589de73bcc4a34bf1807600f45f84f9791c61c0a7cac66b0e193e4e34c87029f23032c22e88bc9f1f194c3864f8d802e18de31b866c830f08340c34429895608841c284290a311bd637a87069f1719dc04f4f8988ba1b1a7c3c043013d1f3e1b487ce9f0b00940444f83834603fa7c0c4db0a813dfe33586c29efb03441604f7b8b960de27bcc4cf0d313dde03783ed01593dd621d83949ee701047b983768e27116c22c804107420e34040810b0e253dce20c80fc8e270ddc1bc838d071e107423e87129ee3133c3634f6388563d8a3e7c3f50f9d080e26782029edf0b7c1034f6d859217027b5c23d115103ce079800b01012576025895c9ed3118c7b3c4611ecb128425385809ec70e9c1bf4f61838e121c0b94f5f8dd60dda7aec5a109613d6e1f786989eb30dc44684f57849a093c1604f538c9e195c3bb4195832a00da7a8c4d504053c861ed8f209e9f017c1e0846308c221041c24f4b87b6231a79fc05d1e770f6c215837e9e733bac0584f0b86d23c2a799c04f01113cc603b82c09e4702b4779809c9e4312ac4914f1b80c6020277ccef90139237e24688de9e1f0f7c116805701493c2e26d88529e130f341bd45c382ba170a783c3f102ba02c277ec09901a603ec0c680369df30f341bc4ef589be3b9626e85809dc316ac14d4edf8bd211542384edb8196050431a4ed9871e08dc25a853e9daf0834458c4d502d222c2769c36707b60f62759c05b01f93a761f8876c9d27073c041410587b6041251ac3f11469200601881ac820b12ac40040ff820a007407f4e5788c2160239bc47d037612dc2c987370df6126a682c05b035a00c407e492389b608844914cf5829e107c24c4b518b961944480c9010f451e1602e8784946b057405647538cba195431e8ef10ea5003600680ae92e30f6c1d484ab1145257620f837692b318cc4aac6550145185602f84ab07090d4e1a985e30c29254624284be8ad7126c393856a92971db41d98202928f0fcc11e876c92870ef41e58518927f10ac1c2492989b6248e2a985189237123428c491786c601a41d0863f0dde0dda214c4df09ba108c214858092271174099490f8cbe027208ac43b0229240602383a1036623f60bf8378918f014c21588c691f3168c30148f38c7a080a477c3a710b523ae0658145025d238e77880ac8ccf1a1c33380ac91bf17a427e48db8dce117434c48d789720e041bf88cb8b4e12c2463c3ad06fd230e0388036917b133c0b4863f0d85215e42b8378917310641bf46b38d661b0a45ac6ff0e6d22c611e8202915b115c361489f82de00da098c45d0261109e2138580908b053c02180a290831294256858086f7107c1bd48158b361214258480d9dde117409980130d311f0e22e87b5819604ca3d6c0d302751dde01d809c8eeb018c056476f87ea0e523b6c063015d1dae1fb876980e602ca3b0c0d301f91d7e2f1835305e91d660ae8635001602b23abc03101f51d5677880ae8ea702bc00682028e7f00ec4204499811a126231dc0470c75170e02185c28e630f8440a472f87c22032395c36310891ca62da889e8c6b024431a460f8b661d7a100c0930401081e0498206833316cc0cc44b78b6612da1bbc36306ed0816049820486f70d8c1bd437586c60dd21bcc36306f110d62da84348b8316bc2e045c58b5e171221bc5b5086d16c62d8860e826b024409a4133812204ca098c09102610e2e1b2838a871f0d941c7412f812204ba058c08f01610a1e1378286851709bc14540ad811e02b21c6c36507190276046809c8143023405040a3811a028a372c2790f591b663e183e10f691aa637286a88cff1b9433f466f8ec219ba31fc6d90c7d1ace36c86b28d171b64345466b8db219aa363c76b0d8d005e3b580168e2f1cac38b46918e561a42393c7530e611bfe3b787548c6f1dbc31b46fd8ede1db237dc76f0e5d1b3e3b786ce8d1f1dbc347416d8eea05b2067c775019d) (ReplayFast.packedGroup 6 0x4142032c2c306ba1b7c0b1809500ca30843ea80cd0f0603ac3cf40cd84fe025400d802b050603ec600406585860d7436f888b02c601940a087830b16165c4988907088a1e7c48f80a982160472032c2c306ba1b7437e86e10ea21b6c32085550dbe1a8c0b1826f1c2e07cc4278779012e098c12d8267104a21cc49681b90aa202a46518a8d0cde03344ac806503b1154601d804503a902a611e87790116028c32a87590b6224e43e088b30152154219fc5550d7107ce70b820907ae0f1404c8c7b0a3a355443981f3116619e478885dd05f6225417e82a9067e233c43d82c312620d742c585f89aab31ec1e283d7041214641308e5098f7082404c8095005a006c6f18dab0362418463d8d9f042239b41498d5502821f52830c02d003608240d881ad1ca2418449a8679116607cc12e8872a0c313d4134892c9bc708341078c7a9b5702546f18dab042a308282fcceb02922fba6d1c2ff1b4541760dc81d68bef16443c1435f84c60d74165882485130b3c2c283050ba20d7c14485f6a0b722cc3e089389bef162c1434da3862e22cc7c88934984b225404a802d0036213c0d881f3060e368c6fb8c249937085464d4f6d83c606b2732c3550c313306660815d1cc93d361a885409e57166479545f99e9a3db2054c4cf042a027c32e86550e6a3bbc27e85d10b22191c2fc878308ba23ac06580a889d713ac3bb4f9181320cc478846ab80923e42102c6ab1dde081410083b9002204ca79cc3f31e7222c2334c3f30cd141667ca8f068d371c2c201442f8d360622055c585085d02a605480ab0c6607ec34c412f88ba04bc2b180a09ea700ec0318f530105403e2a9900e80db0b5c2d4819d053d01ae035806d0cdd252e32a8ef10cba18f44a540f7819603da82bc2d90539415611e85508dab0b642cf829a8d0f0fb43434329828e0b8405183290daa196a3edc3d7078a088428d46058c0a1f6a829c3d7078a025416b8197046208d414d82650b52169428a503f85e60be4154856d05353bce7798776801f003c0574067842a028a032c06500cd40661f89018876f01a41d183b70e5d1aee33685950d7514ae039870b207e1d3c1dc852a8cd319a405747eb8fd611ba813c76d0372018c056803b010204241a790269f273e4c1fe50518c721abc1034f999f3202023f7c0190fdd19a6334874f0a5d413e0388396a09b121425e468987ce018c20083b79f1e020a1dac3a30e5e3e3c0d94013876a004c1db904b05c21a2431e8206a0970b840a58132a093035c09d429985ae0a62823c293035104be0a4812ea08b3c0c050502b89aa40aa821c4a909461602820cfd11f9540fe1fb870b0e061d3c37b8479086602cc1cd8237096a14c281ec3e308053a0e1f283e31d051bee1e086faa07717cc26487709db30f944ae86bd0e711ec6138834b0d951b161f2854b080515ae04c846305de1ec2269c4c909a615aa343c06f1de21bc476c80ae87770244267821305c20eec36286870c7a04cc0088fcc89f31d0c27c503980820e941bb48b5808e0dda266c47d099a22d40cc503780c63f3c0bf8794a06b01a41c7503386ee243e390846a89db226c1be42a388de243c3924123858e13b208dc1230546046a818c03b1e4d3cc603a8f30a05f0f741bf42bd857a07b2816c7590ca940ae305852aa0533ad41cf8e9ea04f0b444115025828e1d62811c05907093c9e03183e71f3602024d2c06907420202033c067112525ce0eb8f270b891c2638483fe92df26944b780ed12e5280e33e809c92e703ac501496f92de2592429c36910a525be4b780f112e5408603983f707291ec63d8813ea03f0e941ff479d8f3a0a2a80ec031035d3f5e1f68fd6934b25944c980ef1349406e1f383fea03305743ba5017842e028a2e0c5890b8140562d185fea0273284664849719c12fc62d782d5021219ba4e6c319063e0c344fe4987939a40444c182ff130d206e40d8bf1166140464e683030612273a807c2211f5140360318f990105274e4e98e13043637d24e9c2150422399a4e6c985139a0c544e949d9a01a27844e882ff13b1403680689d30616273a806c305062e273278fc2151e3d2bde580839f15ed402e1d2804101014026023809ea00f0f9c057466180c61984057500594ae0e945764a8180c601a454047599dde3bc41f88758a007195c38284009df3011c77c50018dd60de27ffc111006d3ff60dc83609ff70f9c0584ff987ce10027fbc40100963f227fac58b1ed91836023860d06ed3fce1f084009fe316ec2dc853a9fdf018c0414fed828e02827f5c05b01f518ee1b1863a8c6b3bb431a4f7d80b603fc07e82771ef93f8e32a809e91c713241f2869889d7018c471865486eb37641ba8dc907ba30746eb84eb029e052468387811ab513ae1ba8dc91bae115c6ea83e307b637741ee8c1d09d63f8c23744eb811a1c6c3928f010cbe1c2404e80a108060024275869886eb37546ec83751a0e375c20f84571fca3fa660e8fe7818636da7f2c14f1f963c0c2364fdf8e0a172c4ae43759fbe0dd437fc3e7194202f46db43759bb2375c1e083ff08ae1c14381865706ea30747e387ad1ab50dd67f285cb0e3a0d8c1ef80551bba0dd4235841901fa034c6ad80910dfe1b1a1bac46906ee000c1ba4fe58e3a195c7e2846f183a0f7c6ee8fe38bda37827f0c45707c61b1a7b8c0931ee1)) (q (ReplayFast.packedGroup 6 0x8f43a9c753013d4196624813e801b0f9c04f865d0caa18f4778800d04053f267e48400922f0aac12c491382a6245a193c913064d08161708147040a25527c8c2931f211b360e186cc96a32d4471c5063888203fa830c3a1036503960728080a0b70db40b88036a0ab125c6ea4b5196a20e94475503f873e0e945da4b519c9a3e8481f8e4d20a2011c04f86570e0a101239bc7050e0e2d4439b50538862114a828c2151be10a3e14780fe91d702e45d1468ba0961a2c475472192ba1c84825c45d083e05142365047852203fa81fc0b518793de60498f7889a70a4c07f44d189a2134a1fec3e307f940ee05c8b388e8b0de43a284fca05f0bac160502b86c61bc4389869887d713241f586c6a0470f9472741f3846e07ca808c4bb07351cde03483e100821c1438187070b961bc4328903906f240d439b8082a01705c42454d55812635527fec4c909f53fb60818fe3806206c2072c0e50c651cee39d87628f133cf43c44ed58b9640e2396ced503323cf43964fdb8c1215127e9c6ad04053ed61f083e31c5d3ece02780d101f93ebe0f281df05810eee22e814b07753eb62a58e4e9f43153c7284df9849e1daa367c3f71bf119b6367866c9f23034c7f54f6d9d1e0e845de4195834e0652400c01d10013d8e13b827b03613d6e0f08291003d3a4e0308e930fdd3d4678180a29e7311740a4846e9e130a4c19e4efd87820f4c28d4df98b7616f4039839a9b83107c7e9895c9b5337e46e082111b513ba64ae868111d539b61f283e31d7d39862a68ec49bf3085c1068df88aa315444ae4e57808e37de7c584009bc716ec1cd4dab82d23d42364c3bd0d91368e5c982111755367e6ea8d7d841a38126aac45709aa3d6a524c1e1149133d6237847307620dc41ff4cc187ca3542612c05b1849328e1cf8ff299331bdc23c4c7b81a6016c14981029893118c72b45638ac62b5235ec6bd080930960d88c2180623faa584c3c107a61472557c70520792a367808fa48ac702f42b14a859fa2027252ac4390b012936010803503512926146801e948f16a414d49cd8ada15dc259495985f60cd249fc6330c9921261f7884892731684259493586be1c0a498c379125b1af42a145638ac62a1248fc293003d0ca61088328922f086c81d491385963ff2483c041122d2036048880c919f191404548b3847a3ce2097c149025d0a263148288913f0fbc8154895939a4042439c0711f81170e22f85c290c70b547d7484f858e3eb239cc3e50e711df6046877c802b11748254013802a004a41ec5870b89209610d8fec8ffb0d8c67a40cf84ea033a0b6c27302d90dee025837a8fbf0b246fb47d587da3f6a3e1c2c91f691f0602e8f628f5305143e1479f80b240ba3bcc3dd20451d462cd882a8d930f2c28d466588021af41bc45638ac62c220e0c07107563ccc1b4804f0132034c01b81c10ea1191e2d484ae8ac7158c0628ad48ac72bec36485630c8e291c3328a488d930f9c0238363011e09d413980630c661c0c80f466595f6011c1b1808f04ea09cc3bc86331fc60f9c1b1808f04ea09cc31986390e06199405787ad08aa1b240fa901f14991d4602780d3018a022407d82d71dfa079a2b1c1491f8e158c3a8477980c629523a8c27504e2244a388c83d0a751c360288f6c8e130eac7994647808e09d41378fcb083e191a370c05b208d1a8e0238f091f9519e61ce8ff88c8f053c3ef86588c830d8c24c461587ce0d8c047827504e6018c1d28041080218fc38645f980b21c422e0c3a9114516c6034900a8b2b0f841d190348abf115c7f24551879a21122a1c3e307fd14f61b587a889f3034c7b9447187620ffa222c4f90e5d0fa61f2854b08010d7e1b2845707d21a621aec05d127d0cb622b847085c711b41f18f010e110a0e1ed861484cb014c1d4837e84c7257408e425b87e202b211ac4571eb507ce2a183cb0a79076e1ef80a482c7034c09c40e786d201dc44f40cd829e05345d440ab89660f6c258408b8dd20cea035c5950f05019616a85c0805f0194011893501161f040358065004624d40ed88cf0c5618a44968931005e3cdc132833680d70194011893503b60f5c1e28097015622cc0358939119e18ac314892d1262218c0178f3710e6099428e8c2480d70194011806b126902ae01189350f82022e49c806b8c3e233a032ce51013207cc4278065043a01ac6be809719821ff2035c1f3109e01ac4598f91126a233c18e87d480d707cc42780650442385c04c809505c2304c6cf84cf119e0c1418184fd1dd20282032c1f3109e025403282fd046a233c6d188950daa24c404588b3060a24d4284806b04b621ca045c099207d01ae17e81f3109e414c41282d309ca385c1eb83c50132025c49685151f220b94459876305c21d4482a8c9880cb233c0328341068e416a032c7d500d6019444a8e1703e6213c04a835f0dbe1b7444586fd011631240a48e6081170ccc196893511660b8c7d989070b5602ac49882d9088a0a7c3cf891f01be0b34054406b80ca385c0f9884f013202546be8d5d1826089402281691b3e062434e865d1f41019670b81f3109e1de404c80950116025c13782c306ba1b7c36d81630aaa01945578d7d1aba304c64c8225008a05a40358d9f099e1f54066893509fa3e443a088b30c66191c073855f0f05033613f85e90b220ce43c182df01ce) (ReplayFast.packedGroup 6 0x1cfe02390370e091cde1f0901f07c2011c04687050e061c1c32b85cb0ca2240439b837906ee40ac2c9841b09a118fe40280631fde0b4407281b782f206da24ccef90932027432c86510caa164c04680631ea63c6c072817f1a0905de031804706c6023437785cb0ca61cfc78d8fef02ee038431f4d05823206da086c0c50219295e0a48758821b34140868a57091e2ef252bc10d1a0a037c2b1848f008e027c32c86510caa3bc44028aff1fde295c3464f0985520962346c2d100c61db405681b90d19368e069813e9b3f0ec41d981330022081a682ccd5021a011c04f86570e0a150c66e4cf5808e054c7a88c9499bf17c467a4ca18cfe047264ac5f11f492b0e11b820090470f9466f447f89aa3e620dbc1b708fe1a82346c109069e208a086c0c5192a043410b821105fa32842b18047013a195432c8ef10ca2368c7028ac30d193286086821102a6383264ac10d042232a25c1c5f108e52ba606980fa95cb0834706470d85261af63ab86e0821b031408641278d7a0de2086c209001a011c1b1808d021a396c7338bab197e2b9457483e7170605d439f86570b9602741bc848d0e1a151c37d8df51a0a073c09387ad1af11c361f38ae515d205d439f85cb00b61c340188f72970736fc1068df4821b04341498209001a011c78483350bba41f45c18ca11ef62ef47538c951b3e073c3278f530b9605241bb8d8d083231ea7bdc293008e30942468ab506f1367e0238c95039e3fba650ca89184a410c06a8fea970705d4104804717a22c5458c8eb519c230941f3848d1ef61cfa346c3e71f9d0436023868d021a0de46cf8ab58dd61c1c80d410d9b3e011c086809d0cae1c1480d410d994204345c1817b841a2e4a086c3e7091a082406f8047156a08340bd817f021a1a242a386fb0f592ad61048563008e0d8c0468da7156a0dd46eb873f1252172c6ef837709aa119c3634ca1801a37741068e128d1b32841068ca883ef08345c6410d9fb2011c1b1808d00c6020c32786510b96005c3838377081204340a4901b1ac9043670083e70219049e03180830ca64034093812b03ee1b0a086c0630106193c00b900d024e04340aa80cf0d193f665b38149171d24fe1f9845f02ba3f62093c063201a020c093893e8e1301c438441f3896a07ca682c37906ee123420c8d049d67091c7594f99808e41a27afc27704f606a2759c24905810d6610d83589d2b22a429387d4992b0a4c61086e0801b02f40064bb7976e3a541d08bc0976f0e7c1d28bb6964b2bf41cf8af49643054c0a38d88957f11941ec49559aaa054c4aa4a49843a2922546c0d31d6525ce0dd82d385a625ca1e6c845079a0dea2a4ca8d0cb50e661f8869882db17b42a4400d87323ae41cc80c5177a00341cc8e05099e05b43d1865d0cb61cd47808ea70bda13f41b8846b08ae3aba52bc3f11d5d0e6600683a5211a00340b680470a9e0e644c5c09f07ce3f4231dc21d04d50e661d280c516950d6610a8b8a82db08540628b93001a08541d28e0482d701c41cc400d8c76295c0b68c9502ea011c55f898b02d62c845928f991d72385c051800d0cb208e411d86511ebe018c1ac880482d7011c4c5817506c641e48458e5b15fe2bec8418e050146197432a86590dae1944375837702d63d7e0628f5e82d7018c0b58804957f33946468cd5197e32a480984cf1ff918ee55f8c95043a295c0b68047018a18ec7afcbbd20f22f524c5cd3f20f2354a31dc175008e02341b180630f46201431d860d0caa196432b848d092619443828083039e0b4400f8f371ebe03b4072898b036e25ca7afcd3f2112354a55fc16d191a295c2a88cd894af085464a817520da385c7028215157e2b0c1f390890e061c1c77886511f9e03145c948db91b62572357ca5914ae0b020b6cc95210e3d7c0b68eb9091f0f9c352416d8d5e011c83c908b0c76011c83c86af00b605d40b680c5177905b62478047011a0d8c03187a3100a183432a86590832194407f876101fa020c13f80c905a218cc0db81d70d3e05b48388e5aa11b03145ea508b8bde396a357c047043a0a4c19e83350bd20b7c3578e1720f238127afd08719ca3d7c65f8ca9099e17bc023908b0ee2054c66c508b99ca153c66a4f5fa10e3254023821d05260cf419a85e905be32a4357c05b099e1d1424681b10062059c081820708323d7c3575087a10e13944e9470d95ca2ba41048175008e3fe438287030e0e172c778865106f23f3c246870d1755421e8368215192a011c84383790dd61c1c70b8e052113153c7fc508784120a4c24684f3003e073c0f18b930d123812842c14d1cb91fa63f48d46a107396c0a68d3e9f3341ec7354c9b80c63e6264acc95193542060a98bc4992b41cc64a863aa0ab115c2354c95a0aa011c046836307ce1cac6f090790a9e3fe438287030cae172c04e837906ee13bc34c84671bad322664a81411911404e2a78ce4993713941b79013193541fe197813ea06f172c381870706f23bc432890368e7f193c3318fce86b3045c39f416b811a053408b80ef01ca0cac0b583590e7d41f613b8279066941ee0a681531a9541e62a790749ffb17bc0a687708a9315247fe48058f46201478d507788321d8283ac3e71bed41ce10a82191b4d41c61948d8ca0df08747844c9b8e56326c31d506d842a32a2835c4c90a9613ea834c3f320cf)))) (q (q (ReplayFast.packedGroup 6 0xd34173442f808e10ba266c1eb1605124e24984cc917b024c45e452b87de14aa079c03d01e510a61ed842895170f9c0318f97203d123e1cf848e891705c425c848a95071a540b24a7f88023e3c78d48fd8e0a1b1239ac0410ca21bac47e8fee8d371cd434d47118afa12c2128c71104a11fee29d87110ff528ce224902087970f2c28a4a2f87421a1a50dc21520cd285e50b8a2f143618ac5194a2f8c3a189450c4a17945e285c30f8a30908b053c782884494f7011404f4549829e21142f6854884a7097c1294a3f93de287c51ec9ef147d28965128a1f13de28f2512c6210c4a18745124a3f8c5628fa4f7c62d0c4627ba51ec6210c3628824f7c629147927b6310862513bd27764ee89ed0c3e27ba1bac3751ba9132e231901686eb0dd426546ff8832157a1bac3751bba1bfc382865714f63fa21bac6ff0e0a195c7f38c1d0eee0dd46ad81491bad0dd637f87050cae3f9c60e87770076027c104808d0b9637641ba8dd71f96054c6838dbf01a61e146e48363074a22d41bc8fe10832123426380ff0a3a0cbc0b14a7d845e17e2072c03d01c91bfe37f8375156e2acc53e839d074a0e8c6e48dcd0f82341c6f084030a8e153c2a68db71bba377c5418c1d14fe375a541c4db012a1e7c1138f0b0846146c2ed8f6510b529fe6ec845706ea3f2c0a7865b1e0232542378dbf0bd208947d44a7d8dfe0ffa53dc03b1f8529e65a880c6948b011c1b1808d08ba29e2379c6630de61c145224a798d3219543804a459d2a3fe237fc6ff1ba9267e0a48776890f071c24384c085170b1c077828a8c1f16cc23e860e930f386410b8dac912b261c44a899f13220c044c9499f86260c1c4cf48df842e08346f2477180b60a4c0d8448b89ba122a3a5c44f1fb9174e7e9866285cf174c173470182920272088c4130222037212dc06304b51ace02290748d5f3e7c2ca4337825a0cdc0f5800d15d90cde062805f03d60acc15882a704f60ad413c82770d5e2c2c359865d0cb61cd47808ac1042a133c3808ae7043a0cdc46f81b08e030e742f9815309fa123423984190e011ace01d81eb013e086c54f8ae6825b427409686b31ff22ac438246b3a13e07aa096c1eb21362a2c53d8a7d0a9e2a7c53f85ef025a054c541412d83d63c5c3a5865f042a1dc43bb8043148a3fb453c412b87ce04b433184cf042a02347dc80a1000e000400480ad025204ac3598fcc956309e413e8ab102722ab255dc65707ce3ee40048f6e9563195c1f381eb104a04b45588a9f157504b632b8fb9001204b284ec1eb213a427e2a78b22a13b01140f5821920ea2a1a84dc4cf14f9426603983f7072d3fb6027909883d707ac7f68aeca13309dc84ac27d01f5423e1f3876c9fdb07ac56b8fed162e41a605e80e8a09b02ec0744fed818a4012784c22109652c5e0618a6e961b2a1c32e863d15662c7476b8ac095eb02ec5a84a9f84f209dc10e833491730f0445c855e83d72c5c57a906921262b5c061904d211e00fc0ba8a6f161a2b0404f8169129608f432b823703d61c14573901b07b60e747f683811e122a7a847cab320e30acc1539071211e08840f65093818a2b5a834d06915ad423e13d8277095606ba834c0bd150d2bd68488af520d22c5a0f5c2b3054e07ac112826b0aa62c72834c05300b209e413b80c7044a0cd257ad09315ea017c5594af5a1222a1c01c9069013e425402e8b17153e2b9c1ed8ac102d2028c246909715ea0e9c847837ca12f195c38283a320354256029904ca12701645375091817a2b5a847c4191626157c585508d8856040a845c22b066d27fe18b830513fd1dce04a836700b21dca844c42b0f3d421e10a8ab0a1070e7c074418982d201240c4507f8e061b1283cc21108fd369e1108da6a0e309ec13b84ab036141b61d280e89b4f078c6d35069841a085c55d504d85660ac415382b50d5d280e0218a02918709ec13e8369118540de4d5830b133d40ae11781da92ab08444aa501781a60bbc09f501381b62102806c6510365400683587350e161cba7fec70507fd07be0f7904d147206b2222c4c90a9611127f6c39d1e7d3f6625583db06b93ee610a809e83670a4c02d81b3039e1af27ccc5b320693dee383872e9ee7152c5e84f51874639d2784c48d01451aae04986aa9def011480b4e5f808a37da6d5cc51043237224dbc9b712fe06044cc4851907e0604428418985020622217c04500863402051c14d050210bc051493986da0efc1e8851b127214626d3c0511ebd364e1f283e318e107c60f88da7042236fa6bdcd550e05226644c814702a633ca586cac1041a2aca39fcef71b5515ee2ba857a8cc30a4c19a410d8526016c086464f8c9e051c0a98d928c9f35ec0a48e5e8c1b007c400907e893307840ee82c0821b0de41bb848d08323fb2074c10d1e1203a400684990aa218340bb44999a7e011c04f86570e0a150c6a640e99e12043407441f1841a085c6fa40e981d207c43fe8ea683e334fc074c73f0ffa00341f380e902ef03145e240e98ffa2c342b1804706c60234031849902ee0ddc07480ed1e361984327801703e2383239fc563018a0f9c5b0873f203d3c260868c8d0ffa3362550c2111c091cfe5b08aa10e7d18fe1f08fb88c1b011c1b1809f0c1a19648008593013e19643288655011a18fa24cc04706c61262682c0310275240613582ab1e11) (q (ReplayFast.packedGroup 6 0xe94238492d925a3a045408d2e925b0e943518379125a3532543cbc516722ecc3518b609503053c15a4a7b9faa0dea534c019003a10e420b83c90729299621c904294c7379465a4a5f912a386a469c4b3044212ba361c3630d8522064f98c03187108a611485f890fb2204314887c90c716242e247bb82120d14449478b8b2205f41438f9d20b90c8e16380eb0b220c8c469472d837e1cb23b1c10b02450a660cb82988e77400c05046fd817e2e7a348cf31073517d667989f318150556348815513e6055a2b3c0f101da1e2a0c0c7bb0f8a06043eb44f18e7612da24fc1090f61019631384f100ca218c3b1875d0e4e1bf424d849f0ace107c2fa41c98b7607241604a4b8a7607242a04a4387b612ac28c49e3808a085c04f498387b60dfa0e3c2c109323c4c0e381a886170c2c4c149df93be278a520d059207927d682180d501f50e4e2de85bb072527ce0a0814f1b2127c62a98fa893c303c43c144ff89fe14341ec49df93e2278430d89de93e3188c30f89f093c727d44f1862913e528fe48d851a8ee308ac3b84a298f12066248dc5fb0bfa14f2485c4570bda11aa459c5a505391d4e10688b28d371a6c72a44718dda1bac780870708e211aa236c41f06c611b438d871f0d321bac263891b06f50b8e22b82e2840713241f38215047a1d4c00380011566080a23dc47b046e18242a049058ba20ba242bc2ed06691a063d4868106f51fde02088571fdd1e1e03b84bb072d1dce26782130fed173e2fd85808733023c1cc457f84de0d1477d857e8b3f0b3c2c4884f120a171a2bfc591062e0a1a145c28b120a048a266c59f20ad12c62cf82d9053d044e0898ffe886f042c20380ef086e242c08f44958bbe191428d449187ca1534201447f84f60acc576440b9e121452159d01115ae00341598a6e87d7083423f4337847a011410687528567030c56b427b95ae031456b80bd056609ea15ac45705450ace13c827d027109ee56b8b1715fa09ec13b827d056a05240a082b315350ad613b827d1556053c54782b380ba423213dcad7162e0cdc13d809d0caa2ab45438759162509ee01d8045149509b60318c1c843f289451f8a2880f32b5c56580c3043e133403c826d210e298a136c079099a083c10c8a64843f2b2c2668079041209b402f821f14de0854560426d8afe15cc13d8277095e2bb40d8800d00ae29ba03ccad7017a01e20d5c3a7213104b676b8eeb128d01e657e8ad701862b5c8498079025a29ba03cc07915ae2c5c19b837480f31e1c0ba8079161a29ea03cc175212607ac2728b1d0a8e15fc2b9807914de12c4477407983d60acc13682b500f21dcc5218a5f148229a4222803f15021cbc357808f06ca0edc1d1849509221c140dd81d302f23eac53f864b07d6005c120810720d6173c20581aa963b1e1c58e4b0b874a1a2210fc21f04d23d7a3c3cad701861e1a565c4e520212ace7759006825b4014096478795962b5c53784cd1ff21334848854715fa0cdc559804516461e1c2f68b0a959713942a981eb159540460f58afc9ff3133c56046ab86ca0fb43554c1d9de2401a279c3a50082018c1f384f308023eac53f86890e0606e41688ef1183a02b434f8fed869e04244494fe9874a29fa169c58505a53f9e6f38215186502ae05584b29fbb3014626814517e505be028816e99370f9c1d28c9a980705146014fd3842a383253fc3e714fd3f0e5a88e269f3f08546f6416f83be05ba345c15d0d15352e6a58149028a30026a5cc6b0282352a7cbc3bf07a214721c2c3db07093e3e20784309caf0e9472b42e986960ba2017c7d7005e00da7b7c3df0a293db60a88bee96e72dcc59a814717513d4670d81530296300a102c21104093c7603b83f520213c6666680e917d13c5e05d8be7209a3322782cc0d188a052c632416f82de06b277fc14702a6364250dc3f30992286a776ce5517560e9434d47e78fce3b6e6958c45029e397270cc14f1a5d378659c83a518bd2fe65fc874d1ccd2fe62f885ef1cf92fae54f8de11ea239ba44cc3670a0212ba3f3c8990fce2fac0a58bf88fcf050c3f34899829a22626f2c0e91991378654f8bb2900b00ec402472d8a4e1cb26efc04107e23d4c3fe809d0cb2194432a8ef1204d377622b8dd4815702ac1bf495188ae107c4ae86e70dda1bac1af8f010e0e11ac27483fc89c717b47d241cb87260e5424281cb0b02254423184e310a5376629190348d3703a4622468d9de2194434687948bbf177c30944fb8d3613ea6ebc3631aa9375620f8fe49b9b13546524dc985de179a6dfc09707f23bfa6dbc03f00fd2afe6fe82e11b0512262be857708c905ce01a81730afa15dc2448abe9ab739ac6ce82e11c2d056620081591f55341e02387011407195c5014c3f9eee3e5431f4a038e0a18fa471c8e320fd274676d8eed2031221e0a78a028d5701bc355424f849e221a4e7c701029240b218fc9d1139e0c9418f8a04939f27444f08323139d274618c831d062a274260ec1b91e312c0e0ce833c940309dc16b82c0861b0c341838321063e2682186c30d13220c94500430d861e0c344ce49fd86420c3c4fe49c98c4618944e44ae7987e3c7250fc30106360c4c50049ef944a287c4f78a22956f125c1ba4a258c122892558c05f20e124e61b38938953f40fc7b6428986820a22245c4a309150a2e2cb828a85cf) (ReplayFast.packedGroup 6 0x1afe4288858893b23440ba836d006a00841b48889035e1f7c32486bf11aa1c9c23e849c850f216441f8813059e188c316858b02fa218442a828704ae1afc41d88e720b91d261aa853704a512be2cd84ae85cf1edc3ee82e71e6e1f12173c7b70fba1f34060868107a20efc1b3802106d60f1c019827f05861dfc07d890f0fc2181c2cc82fd086217fc7db87d30ad617743f2859701de171c19a87c90c4a34c46968cef0d72082422e855508de0b9c39184cf0e91243e13f87b70fba1f34060868106da0d9c1b585e90c3e2fe43f283391d0e3c942f6859d1a5a03bc3e947b78f9a030434086290c461f843f286071f6e0bf42d185a50f6e1f4c3e2859f0efd234e7f38e2690ff00d401085a116190a2e084828a90fb0d9c434c28510bb008401980fa90a336ac74344bd86da0da425e4285850a3f7239fc5a308611b561b683690a6a21fa359c1291ae905f6428817d02fe225a353cb8311fd16a64ad861f12ad15ce7148cab047a379a205c7510815149e3d586290f25030606083671c4912f629984bc88db16e42eb853c86430d9c1b48087075d089e4c38c3283ab21f443440c183aa09a40ea82270a021414060868106ce102c72a8ac108da0c84423862910b90c861b6836b064222fc47083130c462294293895e86430db41b583210636186c44488ab11ca149e2d48f2488db11b442c451f8d4e20d2236c95706362372205c36d06ce00d4010851f0b3612ca113c1d5081603041b38035004239541348261017a099c23681ad1bfa20ec105837483ab030420583d1077e075428c85150442089c359820911a615cc1b38e551d1237f41ba8e7b18a21b540a985270e7e3bda359c40b0d020db41b484bd06ce24f4744854d1ce915ce1b38aec83ab0f441df86810ae6146c06081d50d65234e1b38aee8d671a042b989390b9200d4010890e8b93254c340457386da0d9c469850f0b362532236ce891bfa08f4664440b81821a041e883c706d2154c205857308da07544a6457386ce030472a83d10aa60efc28c89230a2a089c73d83750bd2314458e8a8f1ded102e1e383d10aa63fc41df836d06ce0da479b82a70ae60aac16d85c9098214f4359853b0bae102a359c3bf06da0d9c1b58a4d09663b922b9c3d1077e21ec414859b0a290a9e1538573105107562eb8f4881830d9c57789a103aa09a406045858b0a2512060c36706d203040628bea85a708344c540c1844a0f441df89a100f2246c28e836706da12cc2d483690a8e0b4c1d780c106ce39d41ba8c511e2e1acc4a0c20d1bf90b4e425881f111a05f41ba41d5844a0f441df89a100f2246c28e8553006a00845fb851f02ea0da41b684bd05a607540108029073a0222353c81d0c5220c22c2c9410c5223520eac0bb06d2151c340836703aa255c7448e6f1bfa332447084d500de08f4311866883ab01ec0ba836906da12f42c288fb128220c40dd88dd0596075422386a7100e24943d58f29021e04822c2c1750d02161431488d512e62072169c36706d20ebc5f5881f11f623d447f81bb05a52fde340836706d2078c3a883af17d62c8e46288fb0c5223fa4d0c36715da26824a9c62112a6252431188d88dab082434088d90daa252431189530bae1d7c4478bf711391b5636a8599113a14f42ee8bf6929b2c8c4a689490c5223625fbc68105fe210c45b86250c5a230479588ba8c431884312862d12b52ede5db86250c56257a5dbc9530c3e2532310c8e50c4223725c1c07d0f5d2c8e59188e10c4e2372591c62d0c56255a58ec3cf06ce00cc58e813b1ca605246ba4b1d879e0d9c0198153028e04ec6c04b1789d20d7a589cef10de23a52586c5a5035d2b5e7ac88c895832b04180830510b92b06423830f11c11e363c68847060e22223c6c30105fe20fa15fc5bb05760afc2dc878c8d03394434080c318f128fe7f6869f03ad1a063408369147e029c72880c5176e03a2501ca031f8928fe340809b06ce0da472880c5017a2edc78c49a187a20efc1128a3e8d030d9c74541a18f9a22ac18888e0832306440d080368bcf30245fb814518b9137e81b82ff062e26821bdc12d1c09005663684ab18a20d8c246801517f631941bd86e7158230b46aa8c77083e1bb4780846b0dd61c1c26f822b14e6179c1e0904b14de3032235c4570bd211aa2f3cfa90a8e40f462f44df98a22fec2fd868118ca0dec3768f0109be2b5c2f384632096303256bc5e1209604f4606468197f6314416f82ef181a1a046324ac1988a31942558c51002a2fec20f8151091a0dec3768f01170631e2537ca9b02751af602d829304561af2487c7510a3d00562558c5114e62ab459c804114de123463c8de106f230f43738eef002a10642129043121e17ec837490f98ca31142f8890e802b319402d8761181a03f407f80c90526311400a8c2c925b01044964aad818a30f2555c6111f012a6e13e80db2085243e4878c6c951f196c7808fa51d01243e22b9032850b27cc1428d2c88db292c1a4853a8073016c0288057007212ac286850f0a0217a42468a8f121e11b473d8bc51d7a24b61d2893088db24b45d98b61179a0f8c2364a8f80b6015c25585e9091a2a3c487cc6517f631446368457083e243c1bd446d88ae02340a7846c951f3a9c69f8e751d5e053c20f845714f52a0662f8ea71a7e1a8c73a492d925a2fec628841f06f6))) (q (q (ReplayFast.packedGroup 6 0x37fa1a0c68101e200bc4af834312990cce35487670d3e3cf425b85610b890c164a681bb0372161436a81d485971a044a6836d06d219242c282cb037e1d240ea42cb92ae1a044a685af0f5e0b2c48c88630ece1ba4405849f117d0b2e1b6836706d6169c7868f250966141445f8175033a2b043dc88a484a700bc078895706ce0da41d78447089601ec3d789271232042c1678f4710c503c6017895f06da0dac1b480f10ea2166c7a188351e4a251416581bb117e16cc22482710682249c3d7810b11261a7c0ec84510d4d03c6017806b126e114447f8371089a2462017c02f01e2094c035844d060a0ccc22882c306870d5429b861886670c14340862b00d60b9c1a343058d0218ac1b6836b06d21d442cd8f4304de2edc488882d0f4e24f42248f250b1e0b2c2d981bb124222dc085827106820c1444986b90b8e3cdc44e42c3920624ec1b8891c84df0ccc205402f81e2094c035836d06d20f44228802f0412102c7cb844d085a3cdc324826f09ee40a443687f511ea22343cb85b3037e0b0c0c181090afd09be48488750ffe24ac44b87a1068616cc0df826f05863ec40848efa885b03c41e8802f04a61144035802100520da479b8089153e0c6c40f886d111a0b2c3c543d184a61a04315836d06d62edc43c8803089a11241a18911124216d41e8892f0ea2166c4168f25059606e43d388b704e20c143dd8f2c87a31a04315806b06e20d1e22888f6805f03c4129806b006a0084014803308a21efc3e88333005e0dc422687d28667141425743318ffe0dc43fc432386da0da447a8649103d0c7634b86b684a71a0431487dc8447055429985370b0a06fc0ea4155836a1a044a6836d06d213142c281bf0376075428f835504a503c607880210066055479b80fa82ab055406f831d0d0218a41b6836b0b5210b42208f250f56249445d82cd0216047433a8555120a201a0aac021006603f2078c6810c5203c41118155122a11a46a341558d0218a40aa8441114224943d5810b06450b9e49783711221088e11180f11e6e113418e806b0d0200841b4845105ce351c6958bfb0bda40ac814422381e2088c6a342e7863a223447482c30bee11243cb86c111da3ca43b142238292243c67b40f181e23cdc340862902aa2454076852682ab0d9c1b585ab086103c634080f1089a0302078c629114203ac29340c18ace2244075879a80d71a041b380c105ce03c419881550666088c743806b12be17b4696844d107501ae06080f10d02088c1e884af05ce055430f8347114a24dc16183150f5e03ac7a0806a87a30b9c111833302aa0304340836711c2222474385ed1a5a03ac3c9422381e21664199815505ce03041e883bf06ce0f1c30385ff0ad6177419a82850446215468c433382aa2172198c0f11e6e008401980fb06660cc444488e101e20b9c060868106da0d9c1b58bf906723c942ce88c908d21c9a199c0f1054f1664153846c86630cc40aa8021006603ec06083671d0e1a042f682e7063a0d9c69688d50e990cc61738155004200cc07d83670f5e229407583151a4e1ba419c41559e6e03c617380c10d020d9c0788155066225344ab8e87066617ac323893309ee130c42c45eb80660f3c09f887c86630b9c078815511760cc401983cf027e0d9c4038129155211b42d2860082ab055419885eb0c4220fc13b85a508d917ae0aa86810c520b9c07888bf00660f3c09f83671b0604a4405415580660b9c1e780f1027e030434083670d6623840d08e870bd617b40aa87f08d672374198847f08da169439f46218f862172198c03305ce0f3c078813f0d020d9c310833111b20ccc43486810c420cc446c833311ba239430d88e10f86239a199c0c1077e008426180a486631a0407885a90662188c460833310ba20fa199c6810c4600cc17383cf01e204fc1b386b30f860a12198c6810b5200cc17383cf01e204fc06083bf06ce0084198860106661afc369460186ce0dac3db849d8b46217421843318182181a078c0c10d02008401986e90c4203c42d485dd0c024054081883f0fc22522078c6810dd2188417380c106ce008401988dd11b2239430d88e10bba180480a8889020623242c580f10c0e21dc17e8331093a23443ef88468da702941424155915604a417481550da5243e1e78033027516a62d486290c46257a359c2770b4a11b41df83670042029419986b3101d239e01982e7079e0304300813f06ce0a123e1c0c10d020efc1b380210c0e0ccc14987c3014a214431188468f8709dc2d2846d077e0d9c01083330526029442888608e7f217417380c106ce0dac41f88890592162c30382fd0f861d7441789e10e7e232241fc68106ce0dac311873f05ce0304303883f1076235617383cf00662154374813e90ab0efc1b38021050a029411183671c420d9c0a28d68907f030430382e7077e0d9c010883f01820d9c6988607079e0efc0108033027e0bac1988d11014a2fcc10a8fa710c120fe14280a504463462359c3030d6520ee48e80f1114d18062d285dd065e180235fc3bf06ce00841998293014a1afa3dbc915004200cc450810301e21eda3f0c9150182181c1738367006a008401985ff10ee169449988a1020603c43db8331036221643efc1831a011ede1b383cf006604fc45d8cef0252201a393c0f11a59191e1b683670c8d12be1b68367095d) (ReplayFast.packedGroup 6 0x8422580fd0b4a0f3c01a845108421a0412b811b064203040d682a1065e04fc05281550c461eac45d8859025224ca0aac8c10f66218449d8129825203b40bf8ce6823f03c4225810111ca1e4c464845104a6111c466810b11ba208423b87f0818320e44188623103900a60788101005203042ee844b0fa61f143e6877f0b2e047c165882f0eba11443ee82571fe903060608680820733ac70d814b1a390306078844b018200a42ee85cd0202114408d80a50206237444488ab0f26162418482e9067e0b2a081c17d1106040c31188a70b3e1eca081c8a11176165c3c1833f05d1029640387f10c46203a014c2b301e20d9c1b483af02020664340895304ae00a448783bf004200cc07d81030a12029419a87e6820700cc01080f101f6021c08081990d02254c12b8029202a03041808335106e040a08dc91d122a188c4644103806a00840d7818102aa33fa014c68104f20664487810101e20e742f483bf004200a41e3803304ae254c138826704c209a40528a4d05f60aec29e80b30b461684074810302aa179c60d811b17d909c608082790332254c12b890f01e20efc0108301014a09c41a882f70aba246c2fe83a110ba03045488a6102922a72138c279033200a41e380b305f60be406382bb05fa021c29e891b149a16845738287108d06662db85990a7906063c688ab062622120bec11f0f8a0c0c442411f862a0bfc3e4411b883e11c44ae4101806616e42eb82cf01e20d9c1b483af00420e7419082a705660e24080853d10fe05f42f4837502aa08240c08af5023e2adc358811b12121e8444b86e7096a03bc3788d370faa32320c0c17d0b72175c167853d10fe0dd401980210712040448d818101821fa405f8bfa823f00cc01081011a9e03040c0411b86ea013455b8745121224cc41387a112561324240825f037613c2078c11b06d22a7c07880210052022416d887b01e306643408953023e066407885a10841095e3f287dd0c461f320f1c4d51489047e12b82710b46046c0cc836706d60da454f807b03c624ec499843101be1e8416182d505ca1d94794811f02121ffa0f1c3690236095c1388af70646168c1b58a9f06ce0084014803308623ccc07d82d71dc2078c321432386d22c942d1836706d600cc48d843120522adc173c2931fd50b0e31188d084e30664078425782360664161846915ae188c3404199805e16e41b3836b0bae0b3c24e868104e2095c0cc811b05ce18b423442cf86da0dac205427184ae046c159838915ad095e01782b302f9066603c811b005e095c236838902fa160c2d2833108d22b5c1678345033209c4448890910e20c8c42682670a1215642908533121a06fc51443239e8221ba138c11b03320dc4214859f085906662d2827106e2066444842718852066618a87d306e21f5a0bec5a108d9046e191817d11f6046c47b8681054e240c31288c482fb046c47b86810c5a231208dc19904e223ec08d88ff092605f4180c509098505f640f88f1006a00840d6817d109509c640f807906da0dac2db844902361e5c47688ff05a2042c2da859908da160448185cd0bba22bc138834d118a0c04130826710da212c0dc866d1dcd0c0608d88ff0b6e01e41b6836b0b3216042ee88af0aba142448d884b0602386a0ccc19911f6217c191c11b11fd066608d88ff092623c44628587023623fc34081cf064609a403c82cf0c461714481875b0eba095c2368f3d105e21b42d281bf111a06644378521109614242ac449380f21684340846d1206188c4624469922a23ec1b88932885b1e5c1b887a0885316842d2889688430db444c440b84ee0f462d2858086270c4c42143a186ce00841b5803301f610c21c4c5a308d90d1e6d48c1f041630c21a1cfad1c990d062c582c8866732bc11e8dea857b0ab415e42c985921e747fa425385aa0b3446e402f805e046c47040f1823603c44af40a38092028a0d0c25303410c1602089a485970b1c2e340a985aa02a215cc31b13f9060e312818284df011c1bc425f85aa218a129cda71561088e1fa8786823717a408d41d987621c4a0eac39f0e6d06d626484928147085c05141a180be10a20c1c547147905f60bf837482ab05f441388190306204a08dc02f02aa1134464858f0892233403587cd08d21f344648407004200cc1b4879301fa03b469a84210e1e114433f88c50742046a0aac0f1005e23943748155005e1fc445585d10f9a068417486d10f260d2c13880f1005e2394340894d04462fc20aac02f11b903c6017868101e2055430d88dc82ab00bc47040f1805e01ac34088e10c3a113446c88c904de11444688371118900be0358681005e182430f85a9176e1144226826f11fe24641b88936805f00bc4af868101e2255c16781d9126e161c0aa878904a50556017895f0d0203c44ab82cf03b224dc0aa8b23088e249c2c385af06a6202c45f834504e2043c7aa8681129a0db41b481b5060a131428f8585037e156c12f81d482ab255c035868106e2246441e875b0ece3cf4129880b06a622fc0aa8441124d05562d7810f02aa1ec2129c94d0a4214dc29981d50b0a06fc0cc41d9805e03c44ab82cf0d0225344af806b06d2094c59182cb0a3e0c1425e85850682075415c85210666076403d8a9e85730dac01483c706d202cc1a18389124e10fc15c861886870da47508cd3047a)) (q (ReplayFast.packedGroup 6 0x3e20bfc1b51905050e0ba814302fe1c142e5895d17322b1c56282a71bcd050e0da817516aa2a5454982a11a31012605f80c30286012209ac0c3026907fe1c38bea837b115c3f5903c826b02fc09a814387462e8a024c0b5196a01240a18134809304d45d182291c3617cc04780490bf2082409283e103fe37c4267840b021e1c0c1ff413588e2030c09a417f84ae394209ac273026a17e41048468821f3bc4378810e826b06f413981351c8a38846d98279008206d468e806f011e0f841b282cf08022c4c3268ded010605fc129413587c238941a18041083e257409a8e4e84e706f42908e4115b22b541ba8e470596150a0ffc54b200106f605f8ba282873c3c72640cb9f8632da024c0c30092390205bc0bd195101260618049016e3c3c6b783e106ca38941148e1b1c9a0eec6f840498686050c05f8d6f037a012405a8c9c80930f84065845d06ca01245d18e4d00d222f46f841bd86ea39343558df0828702fc1a180b71c4a35bc02c902b1c360d9422e837500922e8c03481431be103ce1748542816f030c72080f307c20d940ff804b12ba107c37386eb1f923bc437887070a9606f42a18d6d021e02dc64b41ff836a030c69041bf8a86043e7bb88a90faa3f5c1a781bf021e059438a8694837b107c048845d11b6051427484e714f503ce06180f304e606f405a8d9119b207fc71f427381e61bf20a1c143019602440b482e10c721a143da41ff819601041398ab502ba40e40768c9a837b06d46a340f381860c046b7804100d20f841b280910686257420f80cb028a3ba446d86e70dda1bbc7e489071dde1bc40be86730ca6120c3d4838f071a03cc2ea834b03fe16cc29181bd0216046436584d884e701bc1394301818602fc0da8b69173e0c045aa4343836a3482138cfdf0a8506d60da80bf073a0e1c8448bea836b030c23681b5018639020dac0bf018609c404781b506860dd47268e2507ba0d742fc8229091a082470d8df10be6133c27e874106be391a1a1c0551746393471283dd06ba17e42468209088a391c037808f0a861c0c16a8ef1176628d4215876116e909c6037808f00aa02fc0618f0f03b60dd41048ba31be2094c21641b5817e030c0da8e4083b3411c7be41b5818610a45a88cb508520dbc1c383af07c20d940478ba3008212042ab8343135e328c34486af0c2a19947e48467037616cc20d8f93036a076413844818902393456c8ad505433e8415044818a42023c216c2d5085910a62148471818611b605a8cb4885301540618f0f03b6082423484291c8111a61ba8e4f00de094c6f844298186139429084290a8e328c1388ba28853136c78780c306ea10a4216c5431c8d10a6290808f0e060b5434383c90f5a2e841008b6884e3010404787050e060b542e58ef10de209c481c837911521f5420e872c88430b542a1440b926a150a150c04100d20e8c7d582a1187d1016115891e87b316e406990650ebe3c9463d840d0f590f3e5a88e7c878f2d446704279809a0e7c13c83e1073e0134332438b8b6616d41c543bf89ae1b1a1dbc01d1f090e865e48f6b171d0e267d9828f05810dde5d585f117a90db66eb8d5e86d702447c443678aa60d9a1b4c21101410d9e11285fb1f510d3604682b506be13a481e41918a9e2a12010c02103210d2601084fe822700840894341804236fa0cac02103290cfe01085d88663008476e432380420f620c5c021031500de010803686433e8c32b88fc86271c0c81e416d82da1d0c2484309875a04120c0c0210a3a17640c0404f809e1c32182c6fb0275082e10588b084e718d451a413584e63f22008c2e108be057478386630d061ab4008813486030e7c39042f79f2a150a174c7590e0508060ae8c3e8023004410041318cce04c2172c5e505f1004e00983ba85ab00fc03483650e0605f438182cb0de216cc2ca42cf807e1c1438187070b9619441bc8377010605e407242b38416094a120c08f007e0f841d183650e0a1c0c77886f1162622a47bb859502b60edc11f85290482043c0e986c7046a0aca0ecc08f07c20d9438287030e0e172c77886f10ca222a42ca81d90a521a62165c08f007e01a41f083a306ca1c1438187071de21bc432888a91eee16540ad8083037e0d3c08781d30cde1b2c34a873d096e12043638fe108ba0592161c20b03110ace337845d15050a9e01e819883e701a477886f1200e07cc2ca42a18d5e06fc1d183b714fe0b4451f429f80820f841d18199203d0a1e1f083a30cca3f2465186af076e11f42c987070376194435082d1060909e61bc827396261b9a138c04107c20e8c65183b70cca3f2435787030e0e164c20f847d0de2194424d815b060a1ccc08582d1194109a60a9880884c3153c2f687a50805095e2a7840484a708f455988b0838b15c423241298ee204a4370419980c60f9c38187071de2194405780ad1fde3c6c11d82390212205a0c0c1ad003e05c42d5858082fb09cc13a863282ab16ac16b829e825307141a4411f82ba0fc40a48f228237388c07ccb51196503d607c800501e9040616b819d148d01ae59c814f16c10086010806a81e302e4655402f818a3892010c021005d03be12e86cc81830f8431f86f5071d02960208fe8806b150c6eb87028067070c29f402981de0d02010c68101e2114401081010602254a010c02901e2040408f85c90066) (ReplayFast.packedGroup 6 0x12407c83a314c6020a024c42700920e7c834808281f302f4024c0f9010601242368083029a0e8c1f0867d0eed053621380f981f20124720845b010503e650180828093120c0a680f9021a38841008083016e01241f08149088a0e8c01d847511a61a4a23ac3a3010602dc1f0822b1f3606ca222cf9116d9043673d8e19010503e60a68201010602dc1cf8047088a075407c822b021a1bbc32981b3178907560418047073e080405b83e102921a94104810d0dde194c0d98f9116e903060348083073e03042d981d4829b0534712442784022eca0a6c083016e0e7c320841909a608042138b9f01063f1405b81750299109e041839f0ffa3482100c0c5040106d60a981490369080623b80b70402109c712420188ea0802241c4e50903389423ecb511969109e1d6842b0f0a109c371819d076d11de6908083063a023472081ff1c8d11d618e808320a2123a1bfc42306fd11c6647814f19b511b673d846982a6395222dc1531c351116041839f1a421ff4720431d818a0c72216cd4f029e3b0218ec143063a3932213c42b01fd0da6265842718f50c7618480b686271fa40a7908485ab054c1b4429f8a2a14742a382090e750a1e3b88293184109be0a98e6284cf386c1088df0840302e465a41439c4a020c501839f016e390468387fd02a635bc0a18d2083eb2ad413741b59ad2050e7c88e1a826b227c614410f820a112c14140838286020c02481f5062604d40da81430746020c14f85210092318c26783e106ca1c14381836b021d06d60a183a301060f841b2813505aa06d47b8831283eb1cbc0f9c54f18f106d680d87031de21bc47bb84751fad020e0fa81f3053e148402481b514ea30bc63380830c7d06d605b81b504420a7c26d81f503e605d402082870a8e04d40248015128628bc1a641f5836a012421681b50092031459b813503e60e7c55a829f036a154c26d8049166a08042a1895d165a1c0c595868707921eb20f9c049016e0a7c0da81f307460c720f9c135088a116c0248c6f0092319c14f81b5185e04d4037808f06ca102c2a184c70e061c1c77886f10ca222a47bb8a351fae1f5411b81f503fa07ec6078477096a099c0f986870dd20f2409e426784ce11a4374854513d20f2422587ad12da27ac4c780ed17f911a60b189d517fa112c07289d688b706d414f80b700923c842a98221189e012453384db00de02dc2a187031de207cc3438a3507921b244a18c050bae29ba222c1b5053e02dc024831d863a10b60628b3a863b3c840628b32826b06d40248134812710ac26940838126010403483a307c20d9438287070b960c74328903906f20304041841d0836183a214c4630f590a7e024829f18ed108659a8b33165e375c59b43bf85de04f214fc29f009206d405e8be718ea319402483650a96023c264830118d90a7e1df8387016e05d402483e102860e8c0da8a6d17ce10845388c51053e30b2210ca6d14e608840ba83db00be0414255828306ba110c22781ef10ca2fec0d0803d0a8e10041e7c1991859050e0a180c503690f1e00e901c877f01241ddc0bd18790c7622d83be85d30f6c3e542d587c23ff20b2c243063a0592120ccfd0f02355a09ac0bd17cd02de05b804918da29b4538837505aa0e8c09a8c650a8609041744135816e01245f380bd02690e361d1864d0ca22c4c7bd434d8e0618fa174c08f0746108216ac135016e01240628b3882ef153c2f684fa829b0e7c1f086550cb21bc432886eb206a41842d888b504de06ec168847d0b261a8205bc135016e0e7c83440b786ea04d4174813507c205dc0a6820d018a02dc5c983a305aa0ffa05bc20d016d0a8605e8ce0831335e43c087e8829b04d40bb8045013e195432b8705029a0e34062818917562f3452c8ef1115201bc13d8045011a0d9408f903d06be2dd42a384c70a4a2f4c5c98169099e18cc5e880c907b6089409d83671ece14620c4cbcd02a6011404f86570e0a197434e8655011a150c81e835f069a0ad41ce8547098e2f442f483db1e7e14540c48b60829b011409a83e1018a0a840a6417795ca0e340bb438f817a3362174c941070e03145f582e8871b0e8c17442d5874601bc022808d07c20d9438182d50de205f47cc824086971534764434399ca15346714189891a06245c9414d817a2d2a07ac281029a03d2174c04507c21a4a09ac049026a30f2165c365059504d61ba82e9026a158c1cf872b15b22e8c0ea8e4085d304d41a182e9091d0d0e09a839f06de02e45314313809230b2180cfe1155d0ba61068df0846b023411a831285971a643788dd8854f15cc05741359c4a06d409a8375008a390465a80b917460e8c1538d2100ba10ac3b08d6f1c8e1c0433b8542854f0e8c1f0888685430e8c3494135826a390213cc54f131504d60da81351c4a0dd4723804500a601bc047811f1ade0eb413c8e4d1e7e260c37f8d2084f307fc3c08d2084e7054c64a4257808a027c1068de683ff115c1f08043029e3f2c82082a3162e19520dac049187905fe2f68433121611dc20c862f0b7e114a0a1c049167104d602480a7018d03e61e78cda8093030c72080bf0186050c07c8049026a02d478783c71995050e09a8f0f01f201240ba8add1c4e2b6c6f9829f174903e60a180f881c3038400b4143809207fa07cc049026a02d40a1817f09ca32ac652809312a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1469083cd083e157c7318cdf1d950b2e0a98a848543237c6d94227955a09bc0fc81c1085e03141138e7b013e196c7808d19029e39547408c951d1508c6118851684df0314128c06f1c6107e60fc83db04ca0ea4100c07103ff11043b741f980de3a5c03780c500a60f6c0fc83ad118e260c20c8e2f0abe346a0fec20d1bd107e60378c5683eb0f8c1f38cd081eb106407a41ef80a60eb4211898283af115c6e041bf9c3e30dc6f58d6b0367011c10241a18c4626f20b9c0450086340a0b3c14b1811050e04a80c680df01247538049028601bc0b981a102ce06cc7ec81bf03ae01140c441d796fe35646e981c58076047a0dfc3db06ba09ec0248b011ed21eb20d9c1a11e9605ca0d0c1730286059c0a68f2107b601bc1f6808f00920d940d08043029e3f2c791865d0caa196c34e86d71de205f478088a915fe0dd4757815f06be06cc72d8217050232540df8e04836708940d989f0837f05a40fe8327030906ce2f48fa48343012469f41899b1a047c757413182ba04c20b9c14d0286029c024838702ce05cc5f5818181d239d20b9c0c50299059e0a680490186317a0a6c0491c71050e0248cd5017a38e2094c487025104ce2328173082a00da07cc0f911f20a0a095c0d501a61192070c2510a7d030619f81c50c0502de04c8f690645020e2d1833f0c0502060b9803700d3105406e40498106030402480e1007601a484b8fb91c1901a60708e4101c20e3a024c0e1016e0124060808300d2425c04087a31fb2383c1088132810303040418069212e1ddc2168049016e03041f083a300d2050c200854701c20532034c081059601a4095408181c23b02034c0e1009202dc255808100d2151c0a6ce41161e0682040c0e11a8d01a604180c1007601a41d180b70092017c04683e106ca0ed439884011bee073c3828707041206b43288167010104ae1508e4c81f3136c1158a4281c303041d183e1031204ac1f0808301820e8c01d818101f206cc0a98149009209ec05b81f501c20604060808301f2054c09581bf0292012413d8387016e017c0eb821d0a9607bc58f814d1b3506fe7d681d71c3506060c0812b837e020c095814f017a32320dfc0830256053c69040e181820e8c1f0818907c2020c06083a30076038407c81b302a605240a7804904f602dc0df81f5016e0384060808301f20f841d1803b0366053c0df8093009107d655e81f91ac1075e04180c100760e8c05b83e1080237dc3838209201906fe68680bd190106ce10a869281c303041d183e101c206260a183fe81c303840c0c083009202dc7ec812b02a604ce0498e66825703e406040e181c203040418049016e3c8407c80bd08e10386095854701c104ae06083a307c2020c44380b701060124060812b07460f846a7828307b6136c20c8a43041208ac3d1865b0626323478081be82570e8c1f084ab110e353a070c1eb0106030401d83a3016e012402f83e1076a1cc46fb81cf029e05241048a9719d6348c641809909560a0c1ed84db06820fe42308180818308045e2812b016e080402480c1010602345c98215099e038432a835f179904ae0608201010602345b081ff1799038606f80a10292054c0498188818302dc02480e1073a041406040e186ca0f84041820103ea038409987050cae04ac0eb413381c206cc100826e821b0d345a940e181c208045c940e1810607d416a86f301c204340248201016e0f841b28fd902662f1a16ac0e1036608041658bd681c306cc08681f50092080404180b703ae3fcc2a380e105aa19545898a5d03422f5a16acfcb17921ce45e541d7836607d410080830e0a1c0c32b8ef103ae3f2c1d041d783ea06cc1008b651ed62d4a095c12b172506ce1f083ff03ae02dc0fa8083009208041f083650e0a195c1a682d506d2024c1ac81b301410da632b812b82563dc422a87ad16e90d360218fcb1f722e3a16ac1d70402020c0468b5d16a6133c2058b5e83af02dc024810d1e4208045e380b7021a01247908201172a020c1f083651ffa04ce09981d701322dda165c0491fb202da14fcb5702a62d72137c3e917a507d60fa82011695075604c81d483f31eb421483c11e9e1034420835c83eb02f408641d78cae3f2c5b18a5b02662ddc0ea82d51ccd0756069827b00be0874149836920b612947dd41338d06195c0a4845d06d61c0405081f9000a04ca0dfc4db06823b7c14f41bb96ea05245b941b39716054c5c7415b9e3e02820a6c7ad06d20f4c252900a81c308045b0408181c202020a1c083007601a41d1808d016e05d41f083650e061c1c77886f102fa19441c58fce821b08045d1410b801a2f42060c20117a10126024810b018239ec1d180a7010603a472040c182160e8c0248083016e03e40a4814d0286087406081b30c9a19441c68ef10de21c1c0df40c18092042c07c80c1021905360418049021603e40a7815301820e8c1f0806f04de2b8c570854320621c0c346870681830e8c1f08083007601bc04683650d4a0d34378817d0716030427981f48217012405382010106042c5d7908304022e7a085c04904022ecc05380832106020c1cf8a0302a61ff41008b5503aa386a07cc083007601a41d1808d016e05d41f087770e62195432c86570de21944382815b206a1e54040854303760b4408581d70d3e3cf478a84350ad2116416584b68093) (q (ReplayFast.packedGroup 6 0x6627281eb0032041a0b2ce551cf6054469741259c82386c0a88d20820f03d407181251c82389456c8ad5196a089c72340f5816a020a071c0c30107020c1ba40ab85fa018c046803f02d208343d1865d0caa19644a5869d0c66194411b823b0472090c1068169007e061c0c28db701c60b1c08386ba8107020c03780ab1d1d02de6248f0a815703d40418c5f0156020c01780b7175a07dc05e8b47008a027c5dd86551772059452b8b7082cb154c23f8019874e006205bc0830156059200cc3db07ea136c7f88099016e3b4c28a838106fa00642d18397097231220b2ce751afa3a9c02283f5013e196c78080bd19aa018c0b2839d03120f6c75384db0aa63fc423f80b7125214541be83811d5e08942f4841900ba0c4c1964165808a027c05e8cd500c6196432883f5100a1e540e981d10312027c32d8f010caa3bc432e86d707b62bfc57d84db0aa63fc423f80b71252145475782250bd20fc412d8e5b0eda057c0a9827306c23fb4196832b0cea213a055c08318be020c0178bbd015603d60418e388157020c05e8ea701063354031804d1d5e047c6c680ab0cc6195c6be900881573abc22b83f10aa60fd405782371f021ba40b18dd51a7d028e5ba8bab040a2e4a041c375005e028c5e2817b0106028c16a84e503d600bc1b480a702ca0b0c06383f5073a0e4c02284db1cf60f6c79d80ab1a8e39740f889d113c60a047068d910cba19640b480b70d3a19c407a818485870b0c720436981460e3c720416582ca3902161c55307ce011480d86930e061c1c1048ef10ca2423c7f782370487073c135417b81463af20b2c0bd20d9028e1b4802f018e028c1b4808305aa0fd40178b4b02ca090c22b83e709b6154c7f8804509ca07ac5d983db02f6027c34986550cb60e741b58f0102ba2dd405b837d0a2a1064235424396960fd422b8dd5008a2d84121817b013d090e2a984db0cba195431e836b02ba2dd40b182df0dd22e4c2a08169041a2b0a0b2c02f179a028e0b2808306d20b5401780c707ea136c2a9906d008a028c031811f04860e741c583db07ea136c2a98ff1008a13940f580ab1e760c4c3bb82b50cba17a434e8515091a02dc6bc8cf70586359a1c5c4db07ea154c121839d008a018c08f8d830716250404f438b8aa6115c1f183f50caa3bc437b908f046e3e04304847908661dbc01286e90271090e22b83e3008a148444385430d2640c43818707041a3bc41b58651211e057c0b08fef03a6074408e86b50485028e27281eb19920f6c1d38f3b0156323465f855f195210640b4837d091a028a0b2c369005e031c16a8369010605941d28e8107b60e7402284e503d638440b4820d1e7602ac3d18d4d1cc6197432c828101461a743388185091a03d603e80f506f905962908cdd008a0f9c0318f2720361a4c38287030e0e083432b8ef10ca21c0405680af1fde04241a781d102c90da61b4802f017a2e8a1b4c2d501060e2c05e876b046e0da41ce83a5204210cc22b83e31c4a37c479f820d1a421e8c42290411ca2195430e8c9886d30da46f8438b817a391a1c4c3db0a290da60228169041a1e8c34983690cb9020e63283bb01050e1e219847886d30ecc4794083805e031c6368387010631441f1901f0e062f9c1b1803f011e018c137817d14e2089a041cc6d05aa0f6c2a983f509ca07ac26d8389073a2f9c3e080ab17f630b4622815107b631e464a87230e361a741b482c3181a123404c851501060df21c4c45707c60b541ed8387007e0fd426d85531fe213940f5806f0a861c1438187070e3a3bc437b865117ce29b4538806306d640647f780af02be058460681d303a208dc15280b70a821c5c28a86090bd211e43949054870f00bc59c436b87ce3bc437b847b1ff50da60a5875881570f6c1fa84db0aa63fc4112836712523d9425084a7084629a405542d585aa02f412842d5805e01bc62b82d506d201bc74b806f008a0dac6c3899f029219543ac8cd286d72dbc4e78b4485ab01bc16a838706d638ba1c3c563024a01bc1b58b9b195a38b4564822686d740fc07442d585aa0da60378e9a85ab01bc718806f1d2e01bc737845707c601141ed82d50d26027c1ce865d0d3a3cfc69b855f108a10642f4837d13e212341128e59058637fa16ac20d1bfd09be0ae8a8a844f0e941b1803f00c6023c2a18a8b0e0a1c1c167815f02c2172c328903906f23fbc20d81d303a205e47c6402f817200ba0fec3ab209d002e0058f2283f307f461a402f817e00ba099c13308ca104478e402f84de01c41d5876f07ea0e4c111822703f200bc0628afd05aa317c7538eaf1bba34fa0fcc22703f2396c0628e7518be36c410b832686bb394471a8cf51c6d0c9e7538eb919ea3aba113c4e503d609bc1fa807103f22ab41138327018a0eac3b78223072632ac16a8cd919ba37746464327955a09bc01780c5064e39041accd6f1c8e0d360a4902d1f8d0c9e0e08e411a42107c2af8e46805f07e401742d58e12079c15484410711089e55681f9044e0b541a680c519b20c9c65f8cdd19ea33921a6c1f9155a089c66482d5805e031416a82a12012195472e8d911d7a3bfc3ac42d586ea237c8048655069a36740a482d4869b237c70d8cf51c8d0b566ce87591d95089e556826f05aa089a193c8df19390b560e080c51c82011c1ba831311be027432d86571e02) (ReplayFast.packedGroup 6 0x266c2c6810900c904561e3901100e6020c08a81c905ba114451940fd86ae0c1a041c39b088e0e5a02dc01101fa01e404183f500e20c1405c897100b60a5c07d848b05ea09b2041c0fb018e004407e86cf00e60fd40598df90a6a093404181d880b7004402d830b15d2136c43380fd1fd600c40d8850b10a60b9418681af07ea021c82785350a660d5a186c709061506be008830b09b603ec17f81ae861703ec07e80c707ea01cc3b5853520c60e6a182c5bd1bc50bfe1fa86cf057d0bd6069818685ab00444b880fb04d90a2617880f4840b0814735408380e6020c84c41b39b1e382473c81b318c108166ce8e1717aa3a2c63c804104090a0662f83271ce907fe4ff8a0705fe283a07ec0fb002203f46fc824312e207fc069826c848f3c1477f8d79029239720ffc01103fe136c121807100b6091c384426d9c8230f471283591969091e0c68197006e0f1428c424381fa37e407d80c681fb00440ff83f509b63fc412180fd0e11059e0b38e5a81fb0a4413b8f3101fa3eba121c01103fe0a4413b80fb018e03461fa84db1fe2004412180d105823d5c25d853e8487025c1b04033857a00cc0f641af80b606bc0ef81e504864254160424380e203f20d7c05b035d07c60c181479cd6051c0f841af8eae06ba0ffc0111fd603fc012844b03fd00ce7718032828f051c1c58c6a828f054c0a38d9483e3137c4cd8993133a0a244c840fd81a2045207dc3f50022154c11080fb03e203f4113836b060907c60f880fb00223c842a98189091a2a020e6cc611d5a35143518e78831309fc72d82210a2e090c2f48c5f1cea36347028047065103f623f83f509b6154c7f8801101f60a447988221039a016c0f88e5b0916062407e82f30e96059c1368195048e1f6c3ec87c70bae1f8c3f9426d88fe0fd426d85531fe200441488221039a248c1e2836082cf2c840b38c5c8303060462f40fb83e2396c1fa85530022088407d82491f021d7c44a40fb83e203ec0088e5b08fe08841fa826d0442154c77e82d505021f9a16ac2210aa63bf418582f305030b5409d426d8dca225207dc01104420fd426d85531fe203ea123c425208507c6008855307ea091c0f8824906563e043af828083e307c4179826c8503004406280bd04423c841b9426d83e2091c3f380111e4209b424680c5017a08842a98281033a09ac11b82f50266005454380a320da2afc4bd42f5891a0bd2123c553002209b41b4822108fe0fd426d8ff1033a089c0e6829104d6091c183428184da123400880c503e202f41108f210aa60fd41b487e7050209247c0875f112a398c12d838f02660b8e07982e31aea107c676428183e209b41b48011018a02f41fa84db0aa63fc41108f2105e60a02185c30d131a0c2c4c242818fce123423f88951cd60a040f0818f033e12643a88f310c0a044c1ca839d0d350a0609987e704d608dc140438f975234a462189d11aed0da600883f509b6154c7f8847f0442016c07d82491f0218444fa40fb80b611fc0e680fa84db07c400885530442145c78880c5017a3c841b4826d06e72254776426d8fce3c4426688b303c209ac11b81070146075c074826d1765075e5fd8c6d18ca075c62840a38fce04cc1c78a8716722ecc1b980a2871f0e9403e8abf12c504ce0998baa871b26bc4d1862d13610da600882210aa6145c1fa8c2506d60da21c5c14b18250dae2a982490e323e021b4c01107ea08847ad855312460f1426d8ff108fe0d840e6c05b004a00c4068849903520a441608eb303990d8602d80e7060f0b047988114857341ec600815118d507de0fb89d9057228141838a0c83b7034c02d81da85eb2a1c00a826d8eee298c1368654843f087c77c8e851cfe34cc161c3e3110d0a0612d82f5203507c6008822108fe03140f882c307ea0cac140801d0062136c2a98ff101ae12640d68099091612a462483491e42133405e813d0ebe060c196cc7917aa41b4745421f98e6314c59f80411261060e512821f13de060c3138a26865708842a982a9044e22cc182c19d0a2d0a061fa84db0aa63fc414042c3802211fc1fa82d505850bd638287030cae3bc4803800100c6027459842d589b6154c7f88221003a00c406b80db035206c482181e109323acc55542c380220fd426d85531fe211fc140c22109160c14254818684b732f465d8c850d462f8a0f8c3f509b6154c7f88011091607c2121c2210a2e0c1445981e11001089e2a9824904d507de50f89d883e3034c02d847f03b703ec0c4c0d3052e061e624813a82670e9472a40e3855220a2008c01101c638e2041c443073500be2fe851c80230dd4017806f030e2ed40178083002213940f581331746061e0c48083002229f40c34133812a0f7c78583f5045e136c2a98367125227c47f887fb0bfa12e42598c490b020164206813307221e7a008c011031301bc0718e3082f709bc1134011805e038c0088ba281eb1d7c7a682f4810301cc84c84470735006602a81da8023020c0c3817b01060f7c071801901ea061c02c8f3b09b6025478583f5010201dc07083910f3e103423285e10a8208dc19f851b041235bc7238e1b196a00446f8408187ea04cc2f083a70a76292c3b78f61022602020c3c0f50032038c6b78e471c4a09bc65a413387ea04ca083c97f12f625f44c0862d1ab5006600c8083020e05ee2fc850511dd))) (q (q (ReplayFast.packedGroup 6 0x154c79083671246403c23f8ff1208612342548039016e40ac21c803d00560f54011806500b7036c083403d89160fd426d85531fe2248c25480b706ce410c807822b1e161fec20a803d07220cc40ca822712b100f61fa84db0aa63fc48218439007208ac3b78027007a150412480fb05f60a3419a403d84563e9c3748245044d008600d808b0bfa0fd426d85071fe217ec008848b00423e9c158858104560f041ef83db0a1a04543748df906aa031c21c813d066a18ec2f4805b007a0184142403d84fe073c01e81d701b2298c7a98bb2807b0e742298419007a11cc6c88cd9178a31946a389d11d7900f638f87250ce2197c07c8bfb1672303401e80f681f31ddc7e28bb280c3018406cc0e917f630343908c6480c30e743b7806101b20e940358bc481b3179c4f98c89008e34f4678811f1a7500861fa84db0116141c7f8801b0a1a17ec2fe83c1002208ac2458a4b01b22b2c2c0843901f20af44198a011f760e542258021082d03e61e088010fde03e208acf371056007a06dc0db1d71036626d808b0a0e0fd42a08a4b1fe2006c28685fb0bfa0f04008848b1492092423f8f310582160421e80d901f30e5422584168117022c2a983df0065030641982bd03da3b8c0e185448117136c00d801104560f041ef83db00b6145c24680f9051a022c1fa8ff11496150413b8f37030603046a5833b039a0d441609049050a2de44968d96820f03741428d4b0bea304c3518cfa8183060c06040fb87ea09247598f3102260e5207cc011003608ac19e40f59e623dd41604065884a105a02dc01100360a4c115833d00360044149822b0a1a309200dc01b1e1e004200dc05b00e20044028801b00ca06747e0406581ea016c008801b01f603e41fa8051020e122c254850300ca140403883ab209e1dbc04485330222063c01b85651ca1041e3a8887281f30fd402d8071060a0044028801b09b60eac3b78089087610e40cd90931f5e410c3a886110a820d4444a8e6b03061434011833e81eb03d402d80110036067438440f580b603fc225820080cb0fd403883050132230c05b405b80ca016a06ec21f039903060e680db043d016e0608011003612a407d83f5018e025c0398df904862b2c02d80f5099a0a740ca82ad01ba15e420a83491ca2185c0c140f58486004407d801b0182031c565805b09b60fd40d78a5e80b7025c1fa84db1fe212a42458c49027a0d24824813b0ebe016c00e803101ea133406840f583520b6c068c1831ca1030626d83f50022122c00d84a91fe214442729011016e06bc28781a50346064c07d80c7012e01cc1a08037082a11942f080c101ba0ab441481f0818303ec06384db07ea006c28883410022064c04b81a500e600dc20a848b09523fc42729011016e11942f08a4b1bf2068c0cd80d103b21d2c16e40b7813202da034c2b91cd5016e07a85e305e2292c2bd4021803a3f8a00dc01b0042016c2a385e901f601a403cc0791db501a671c8e41037a391a032c0fb00670194063401b80360084019808700b603ec0348e1b00f30c4c5fd815118c901a6008805100b60794459807101f601a437d8f63049a3c4452f406980221dbc42f805b00d23c44088818b0c0a356c3e340698412144c2f480fb09b6026442984551c8211bc392865f014230f2019c0210036016c07d83f50022136c27280c710660af403986e500f201a4808803305ae297a03cc01101f620cc372885f0bd2016c09e84550df6176c10480f900f20e7409280c081df045461b40c183ae028432d8f0108de390203cc12500f2028c1408ba3074a3892051c1331cb501e61c680ee80d3025c28980690315006e01083f5002201e42848507003e223c19f801b005a06b203cc011049e0fd426d8ff10042016c07d80110916031c6fc86e500f21f9c06083db0a26007c266888f0bae150411b820501460e740eb826701af26244f6898e81471f9c10281071c360e3405181be818303ec0638021012e0fd426d88530022122c7f88df90dca030403cc13d027211842ed827d07a20f1a010c05b00f213340a383f5004200444b880fb05120a6416b8087053a413c2d585331ca2277c06b8e1b064a0c6450e8a1514320dc40b240d781ae386c18d89bf0c46270206bc9ad1356186c4d4407980f2008405c82d480f30084008814707ea0724043904f0a6a14cc0288079161234140d84079813201e41fa8071060a142c0c58f0b026e035c1ab8fae839301c400880511f81051e0088517004201c402881470042004428b805100e2136c28a877b07820f1402d824d03920a260088021049f0144439424d87ea01c418284db209204ec1e38faf051204f20e4c18b010e04443b741af8ebe3d341794147832e3f02010c0fb018e0194010406980d20d02032c07307ea02cc29a80808043004407d80c700e6025c02d84db0a2a145c1e083db04120194266802100e60fd4059814703061d7c29c813d02220e6a0a3ce8b17aa3ae41d280ee822b0d7470f40ef9aa63a2c63c85511d89036e74583a517a9019628b801101f6031c039809700b60fd427280b3049e04540c580ef00ca0bcc0888147073614e40c1406589b614541ed83c1002205d409e80db0ebe03d40c1856d1cd610c415c8029805201940d7859112de0b244d44029933a26d44df802912d106be18b8065933225844cb8977132a) (ReplayFast.packedGroup 6 0xa40278069018e004428b84a9094612ac019861906a60aa4044829d07b209b2044c4e503ee064c18e8e5a806700a4034803301a101a628b84ab018a2fac010c02100920602019c517095200443a8882905560aa401985170ea23cdc06380510352009c22880888067096413540299e1e00a42db85b903062c9a014c04f002200cc110825501ba039c12781df03ca065c036801101e625c40ba8087209e21ac2be856f0aee184c0c18e6b011603e407f8069005103e621881c105f20d5a073c03301ce0372079c0e700da093c41583ab0ade21ac82740e780a2066c43940dd835e00ca06cc6190c260aa42b68828813303640824077889211441ca406d877a0f2a019c0110d92145c2518033049e21ac0fe4033818e145c25484a30956123477e86c9009e00440628033039e21ac415810100da060c1a981f71cb6398c0518083027a00947f5825b0fce0b8c1c7406d8a2e123477e80111cd6036c18f80dd0f5a01dc0368ef9167e02645f4407783663aec66b823d1c1101b66668e8501e63612019c0c50a2e12a42558efd009e004413582371cca00cc15483511052060c73581f7053a368c03640338022145c1358e65046e031425484ab091a013c0738183006639ac25184ab03b601b619681b2809f08ac28b8b0304563c3c03b806d018e004428b84a90956123427280f9055220a40278107119e060a07cc22b1e1e01dc03680c70a2e12ac246801109ca186407c81830d7a041e0a3831d039903e61158517095220a416c833c80db08ac28b80111e1e12a4255848d20de01b45818619018a41bc07c8183006503e631d80e7922e20a203bcf0f00ee08ac28b84ab0d920e4c1828071073a3c3c06385b90b6e41bc0c18a7715462bc43fe8b1080ef041c03b822b0a2e12a477a83d709461b24008906f00da03e419e863b034e0a347df82591e620e6c20980e680ef01dc083c22b0a2e2c0c12780c680ef08ac83780c500ee01b628b810704d601b419e410786a20cea03bc22b0a360f1428b84a9094612ac2468efd0d92004407c80770c7503e60c781e110d612640cf81130d2101de30c82591f7e0aac03b839710521a441ce81830872041c6e4858081ef0f243fd40f591be33f2066c09b03750306066829e81230bf41a3404b8122012a04cc3a50fed02061fb808080df02640e5406584ea18da025c36311b500de1638436805b07d474683f1199d006e0a982a2802300447878011005a01bc00d81c8805b01bc00d8011026e070c037801b00ca03dc008802d1d4600dc0a180b910be02dc1d7883313ce276c7d3862313d100de01680b909ca01bc00d81bf00ca17ec2fe81c3002200b41fc80f710be06b426d83af057a20cc7d380c101f20abc7dd80370a0e0d0405988112016059201bc01b075e004403285fd10be136c29d8649025215f407a402d838601bc00d802d028604aa016c06f00360194016801101ee063414985fd0386031c028885f1d46008c0428087006d00b6037801b0022070c02580c700a2151c0d681b100620a1c01683c90276062a070c1a313e634da016c4db00de004400d84e5037e019407b81c30096141c06381ad00a206c40b8802d0bf617f442f82bf06461604206841103b1012e0e180f7035a006c032801109b6250c28c83c5018e01440ef81d70096169430185770bae130429d404b802203dc0c6801b00ca070c06381df00a2217c26d85fd05260384324857d009610c40ecc08708a5075e4a184db0362121c07041c3817a070a0e4c105073a3f647478e9b18ae3a5c1618d3681ef03dc0d680110aa63c84110892304d60f7c12581c38036004403780c5016e00820d6c01b00de38c4062806f0036004425580c3035906fe0f58af2835f088406341ad816e02f401041a5986a116c71641959442269c1888a0a831706540c541a398aa2fd40a28c06832b220468d419383ee422c72c418b9c5630d470e8fb5008e2a120a1c18b1c3500de01b81431f1e114a0c5cc35042237a20b2c5810822103422941479d32316c73886a31a71050e209804a826f0824115812b9d4603ee62b8e971d3639bc67a8e5880cb019407b40f985ae030207bc01b04a103d621f905281b3113c14140b7873a04145f54065818a0044790801b201e0f7c03780bd17d60082025c113087d008662b80e91cdd006e0108011016e0794028801b045601947b1816f07ea01c4182848b01b2020c1d5808b0ede110421c804b0a6a14cc1ab82ed0b020a542fe85ac81b3008400880b703ca006c1158f3710f60cf205bc011049e0082045c071060a0eac07a40658022006c11583f5004201c4182805107561dbc044843b087241f40ce8faf10ae410a02dc1e5051a0b72025c4db1fe2145c2fe85ce80670cb40e6402f8082012c0238b2a80570fd4111839301e90086008801b0456008426d802b1e1e00bc0198518807b01846628d2d175e36044e88c4c805f004400d822b0042043c787802b005e1234032803d00b6198417385e50255019600884a9003600ac11580211e1e2b2c017848b07ea136c03285fb0a02008c7f88f0b0b02105406380731bf206544ac40658022006c11580211e1e00ac0198fa880c32ec43bb8c4e807b008401584db10a60d040a1402f8022006c115848b09b6026478582ff08c2118c5658c49208600ba015c0110036008424583f509b6)) (q (ReplayFast.packedGroup 6 0x355a028c0111b7632e4028801100c231dc0248e451c6607041a68d7280c32c6c02dcadf1c8a05ec5d34051802231dc7228ddd1a4900f60148e23002200a427281eb002a38a42a68e8308061c1432b870b0e9e36b401480110ae6212426a8257184d00a606180288067004475b401b8be2006a014c0c5005100c64f18f0304e500a623f80150052016c008808900620dd4026803d00a22ce45a583e7150900c6741803308061c1438e803118a20114542405b9cb60a041ba821718bd00f601e8051167100f607480a3074a4202019c46d18a100c66de8dc71b8a09cc60c40298022089400a80c5006200a46258bad1b86330c73b812d1bf500c600a8011018a00c40198375009a00f4028c37520da2f9c6368c6514e229b40bd40339d06100c3818ef100662ecc6288dfd199204b4744403d96722d2c1698b928073271c4e489ca806736946e58c9f128e2df2018c2250022022473a802986c60dd457d8aff19aa317c70280ab1779008e008802307be08bc01440238022008c01780150062009e00881830cf6031c30c85df0c26014c15b82a90bc2079c0138ed28063031c029844d08a2260a017c3db044a00a624a802e8047005401180110062060c1a986130bc204f41364023802200540188023004a09541048f3701b200cc22684510892285c07f8339007215cc01483331d56107c6a140299e6e03fc00a8011009200a40798751010a100c03680770e0a315c32b842f013d00e64fc89fb0c3e27da014c3b71e6e03fc2db801500220124014813b07920f041e984610a2a166c03786d918ae100c2178f8a80533cdc07f803900da00a4070807100ed00a64db8028807327342cd80e305f500ce06380318022089428b89cd0c2600be0c180239e6e0cf200acf0f002a008c728402992ce25e44d9828b133100960198e388047008c00880151fb200a40128051005e386c0188e31038209b2018c3650092387c71a8c371c6e37ac71e804712a900be11585fb02020a1a013c87307f5008e01280150052009c008864500460c2470d8051005e00e40f288b300620824077803300f2022a018c6fb03622254018813b1e2100e6028887300e900be1848e1b00a212342878f49005e17747188895033a21ca011c5990c06176c028801110be0264439802307f601a41a482090229009e01480270046009402d80290bf617f41158051002a004401c816f0df6250c01e8087010a018403ac14d1c61018607c80b7072a044482d403d84561bec184860d04d900e6184805100221234251802f1c6221cc1d5886b02d616f4532402f80922a02013c5b7005217ec2fe822b002a0094028801110be026408a9043004621cc1fd834908c209b2012c015018d00862ee832f0c05007e5098a2b0c4628b200ac10f002a03141968eb8802b03140108011005219141108027002a1bec4a1802f0442250c008801f1cb608844a180110aea15dc2ee889503120a44012826b0fde3efc041402f8c8a03ec0628089011600bc00fc88f0c06007c7dd856f10d6020a017c5dd005d00960ee825d10d603f40128082802b0044322822101f603147a485dd0bb600e472d8221027a059c06b8aa1002900e6044808b005f04f41234027805e039c00880290bfa17ec110802f1286191407d80610a32137401c81dd016e097414386fb149203140448075004d00e613587ef01b9009e11089430df617ec2fe80d1004e077405b402f805217ec2fe8011044203142f4848d00720404540848d011200f40178127074a2a1a01ece8308061c1432b871d0079040614986611fd603fc57482fb081e0aec821403d894600f40808a9b030d04065758a6720822a6207dc85f120221ea030c0290a1a018407340f9a09203e4197813c81f33eec19a8305205d039e1438e7503023a9c7578c5f1a7e2a041b8855e80c300a411080c50022022403085fd0a1a045452483c1077a19142f480f9039e077412e8287005e03cc20187050e161c0c2e5874f00ea0c1404184b501f6039c045802f020217d40838141026a318a083cb5d1616322a080cef1005e040421083a50d1225745ed410193e6052463e8b4f128e33a207dc13d0276412419782eb003a071a03ac0f308061c1c3288703005e17a401280751f7604ec19780e706ae0b041c9839d1d26293c5288dd714a503e611085fd0a1a0f0c1e083bd0bf600442f4826b080a1fbc11b802f0c1a037480584b501e6100c073870b0e9e14b429884d50c16382c61590411a2903ce1d88cc11cda37546c940e788061c1438e80e718d22ffc6388c11028a3e92073ca8513e635240a48cf881bb3efc06e40618bfa143408a83c1077a00443228e83004e018451c808280c3100c382871d0cae14341e085e90ee2018409e803c80c317a419781b1003a100c382813b0cae1c7401ec28500c23e9401e40b7897e0372013c025004e3eec3b8832f027e02da06ec30514aa0e6a068c4050c1a02de142808b937206844d340898a9a31dc744906d17a501a670d80ef009238b470e8c3519ea38ba027c1ff0329008605b802080533c3c01440338a9a393a014c033044200a402780110112177c03484ab071101a6063820909ca01a2044c0330442031c01484e50112060c751831d1d7102260198221018e0824014804f09ca0264034ce5100d203ec18e828080d3396c0248e588067) (ReplayFast.packedGroup 6 0x3a8403a8f3b01ea410415040278022008c322802f004200a42fd810f004e182c00f4027809213940f583db002200dc01383ad0b7a16ec0b58af8806f031c750808100e60fdc1d38769072a226c220837c804f07bc7b282e8804700bc01c860b00420124011807b00520f6c008810f046200dc0c1861906a6399415480270ed6020c0278e58804700a453e8049002200bc01c860b00420f8c27281eb00520f6c0878023006e060c30c83530bbe399424a82a90a2a08243b583391e5e3cfc1ce8049186a397c6d74039804200bc01c804d00f700a41ed801100f6060c30c83530bbe0aa428a8083009e386a03dc44d08a21e7a026c011005200bc01c804d041201a6087807a809b0f6c24a80688073012427281eb00520f6c0088023012e3a841d3902107ee11240268182805f00840088024804300e4305802f07c60082041c4ab148d00862a684e503d600440418645017a005400fca23137a007c18a8303141228442d280208107153400880c5009200a406183db021e00dc0c1861906a6184c154867b0ada178414d80bd009a04f402783fb1e761f9c40d8a85188900de06c8f37089a11440418449141225d45188a2d0ea228dc4e5807d006d020e226845106f901ee1f1801100f631a462385f100e901ee02484030e0a195c04f8f87008a342479d8dce80eb01246348c4718b206f40a88f3b17fd01a628b84ab13ba02446d48c46807300bc00880c31cd231dc76185f1018a115c0a982a300762f4a017c06900520044017810f05fa0f6c11284950c16007e51189bd12ea270c166834502120d6c36f888b0242047406f80eb01da282451884b10896055400f807d007100be01480c3002200ba034c029018600442a6802f821e31dc024802f1d863a842f48f3b00d2053c6a840699d860dd422b80450545016e02083a50cc901362ef86130bc20c8a01fc069046e1daa014c03f1d5e00a401f804d016a31b2026c011005200fc041804d1cc6016c7368ebf0a9a38fc05d8e0b1786084472b406d87620a8a02dc04700ea15341f282ca809b00a401f80bd1c7e01341f28029007e01ec043806d0106016c05e8db5041a395c05c8ba080b700fc02d90411f22347a03dc03f005201ec05e8e3680f700fc01480b518da00a401f807b010f02f46f7407b809a135403d4083817a388a03dc04d07ca00fc02d8e3f1c4629146b64075802202f4725406d807e00441a5403f80b600fc71c406987ee01cc2a683ef0c161c2c381852b0e9e1bdc25a884907360ee41c3403f807e00a4008805b00d2399405c876b00922e6a034c05b00da00fc0268029017215343058b9f129e2e241b184d5060100fe034804d0a9a0fbc3058029002200fc02d806d074a0ff438285cb20720de424680750bbe19147328f6f0a2e1dac104804900c230d203aca2d08a2111c4ba8a3b146e26f4076825f1e8a02a2036c029009a182c2a6805b07de01242018e1d0a5612d4040406980da01a403a802880db01a4014806d00b602d460b406d80da01a4026854d005202d402d8c33074a0ff438285cb2072106461c854d07fa1c1438e8e1b1db232545f78a8d1ea101b6034802900da01d605a903a80db00a405a8069009a15340368c1906c60e941fe8c151af6306a036c029016a01342a6805b186601041d283fd0e0a172c1bc848d18723b641438bee80d301a4014804d0c160fbc2a6806d00b623ac014406d8076100c54287050e16195c37c809f017a386c19283190c6101a61ba8069009a00a403680bd11d501b61158563008e15341f7860b00220e941fe86651f921c2c383848d0b261d3c37c86510a2e250c74988cf0bd228b43178447016616bc51b8237080e13442974069805201a405e8dac80d301342a683ef005201a403680bb1c4901b605e8b9880d300ec54280bd1c4206d48208d1880cb03548214061874a1a9202dc0bd005101360148011017a393a01ec0111d1100a601e804d005238da026c04d00b600f40148e1f06c638d422b8caf011e0fbc05f8b9d00c60ccc6f580af09aa3dfa02dc029007a11fc00a8db1186e32bc0268e1f07d637aa026c03d0052004471e403d802200a427281eb002a00f40268e4b0a9a388c6da8cb307ca100c38380bf17420e94031873500a3094c6f7404d80a200a40268cab1962153481e87031bae3292026c02909ca07ac00a803d00a2016c2a683e30022018420187050e061ab437b893f00d2386c026820b017e2e22026c3e308061c142e58707009a0d8c04783a500c62a2c81c86650d120b3c159816102be074c0e881790c722ae4204806480d3182c2a683df0136004417e822f092a26f44ba89c3144604240b082cd06b61b7c36e888b0d1e04740908157074a3b62030c54d07c640f43818ef1017e2e6403182a680b736cc6d68363011e153418084d51b41014601e84e503d600540148011163638a465c8dbb017e016a01ec4e503d600540148011007a01447258db5196601342a68c3b131608346f74051805213940f58015007a0144030854d06c62f846588dcd04690186030803d009a00a427281eb002a0144305854d06c600440348c39011e153418084d5184501a64c58209042e237c46780c71386288c03d897502c2057c1668f3480c300a427281eb002a00f4028854d018e0f8c6d98c1708ae011c5428dd50092052467e8daf0382)))) (q (q (ReplayFast.packedGroup 6 0xc466e803b0a960f9481e9041150a1c140a486571f46021403f403180620e9c04180630076152c1f29041131608641f280670126354a041c0630a960f942f6849101061c1438587030e3a1be477886f7015a0dd40448093010d01b62a5803d00d9022622b860b02fe11e203fd041150a31fc0a487811921019e6ed811f208235743c08d0a807b152c1f2803b1fa23ee2019c03d00ce3bc408287030cf1008e0188023185a00cc7098f3b00fd021e8208d4c80ff0f9404f40338a9a385a011c023006601b65f3805d807a3bc4381903d18d900ce2a68c7880470e9c29080331e76041402e802300cf04b41ba405d8a420dd40968342806700cc4a38ce08067198c32b899f1f9636643c08d4e806302f401880490186315a018c049006600c402486551de2334c4a38dfe8067012402e842b0ec2361c4cf86570e0a124475140319f9634da010c0bd006e030c033803118ee008403f803b1d92115c0198e69012635440a7806d1da101fe010803b06ea086413c8ed0804331dc01080491d9a04141d38ea080433b340108375041a3852010c7a30cae1c14764903d0a8e008476840318112021c048803b0022018c1f3808f16322c541ba8ecf1d8e00c4709820d02d21e8c349894b0caa196411d82391de202b40af80970f461964328865d0d3a00ec03f8185058e0a94794811d0246157a04bcb15163200ec03e81d311261b6c1ad879112ca18e40a780c90f0a353a048c0870112024401d804906ea3a8c10c827881230e9c01d806306ea3e8c32b87050cba18f410c827900223b2c70b811f207a05a46ce85471f9a0b7c09e813907820f4c07b801d11ad021e044803b00220124031847f01223a7c0088ec708ae021c733801b1d9d021e0088ec7023e021c6cc40918076018c23f80910092025a048c3e70122115c08f80330132385c6fa854f0126027e8208d168133085413c8d9d010e39aa048ce1101223b2a04bcdff1d46024610a8278811300440618c7501120f9c61684cf06ea31e41078176811311fc0f9804918ae30b4636903d0e0a1c0c3258ef10ee640646228c0d010f0fd41d38393010212942568c49030e0efc8094081874e017c524838100560f040134067806e030c04080668067086c0194085951232340ea8c96810302045f3406d8bda01b40c84081807633741f18085191a01742158761192e0524040408587c6053c040c19119c900be1fa83dd012a0e9c42d879f072600bc2d380891195019e671801119c100de0618036807b018c11e90068027084c009403798a22ecc01b80bd007a0dd46fe812d199100f601b803d10a21e8c32b87051d0e09847454037806e019c62840718992152c3be4067976601c405e8e5502a6019a038c0bd08d201c2033c7770caa3bc40338dfc80e31ddc32b87051d1200444e98e8704c20cb2029c54b122500de01b8c51017a3e445d9807100a6124419640538e0a1c0c32b8ef1133e014c6b14071843a198416f8e89002237f46648d831d0e0f9c0a4899f099e203432a403798a2386405e80371a5e01c41f383e3198d01c60218e8703223a2a01bc03d017a38646fe80371f9619547788bb300cf251c664405396da251c6494037990e3bcc5ac401f9ef21954033400b803e002a012c3e30121008e6718c8d07ca410200fc55d0022156a005c0230016014c1ed85c10942129c4b880b9017e394401b8011004a3ef400f8091187638fc8208d1e806f002c01b8e5080a7002c01180b9061202fc71c800b00223944012814d195a36bc61a804503f2262a01bc0211c6d008e00580291ca1002e72680bf1ca238e42a7800b0172008c04380370bda17bc6588c391c36024c68e8043010100de0298873012e0214029887300e200dc0cd8b02812f014c43980710c0e386c4dd80370336067418f40878092153c61a8e2d195a0f9c82084031a361c140498657034a056a042c085006e12b40cd819d0bfe177419a4037875a014c1c188a3088200da011c0bf0045020e02282191f461e647e840238016020c1d480b91ca238e42a780871872025c61d85ed0806115c38287030e3a1bdc82a84190dc609940118453077a10cc8278479090a3d7451240878a9e021c6d98c9d1b6a17b41f381bd208205241204087843201147d1898b0cae2abc65940839c72021c71c80830172394471c8219008a012413c8cac812f0f9c1f18be4801702fc7268097001638e4728854f01e230cc1f384030e0a195c7f38f87014234640da8e20812f30f471c8481008e39442a790511315002e7128c3d15ea38e47288cb5008e153c1ba8219131500160a4812f000a002a048c3e71045015e5d28e3b07c62b6c56e80cb1c4e05ec13783a5203e36e46b8870500ae172c4ae903920ee348a044c4890f9d021e0248dae807310ac01c4003899e000c7dc4083809230d2040cf9f131501ee27a8f3880eb0124718406988ae00ca027d0250caa2092026c041161500e62fc8f830ef1000e0018009060100de1de83948067054c8228268805f15c4388402785d604f2011c05304ca0e0c1de88150f1d008600f8e3901860084014827b003e317c05e80c5002a33545de837b06e90086019801f804600a400f80210a1e17e2010c059070a112c42d401f8022008c322802f00520084305810f003d008601380230bd200bc010802900920f8c008810f00d2) (q (ReplayFast.packedGroup 6 0x2f5a01bc019002e003c001847f007202f401b803f86ea2964837828705ce17ec03240398006003c00b80bd17a62e4c59c83eb169500de5e28b4b179a2dd43458b60806b2e1c5cb803d17b100c659b800d179d006600b80c30006003c00b8019004500be59a800d178d008e5e8800d1671006600b80c3001e2ce4001800f002e0064008800f17a6000c00b800f06de04cc05e8b4b20f22e4a00cc0bd002203a459a8b3d166e150c3818dd7165d005e5d1800f801e005c720400f801e005c0018041074a0dbc00c8b5100aa00d47d084011f92016c382841f092e172c0178023152a2a4c0cc8d0c805f0e9423e802f006100d6001836f00ae3922018c03100820e946b68aa5154e150c0bd81991abd00c6031836f00aa0e941378ad115a639247d081588033003c00b800300820e941b18011204602d400c8023011e018c0188f0f006a257437386ef0dd63bc40be86530e0e1dd48038f1b1fde150c0dc834f0232045c56987ec806b347c54a8a9302f633f2018c06320460e941378e4b1a3e257420f8ff700961b9c2928754804732cc1388c828033004400b8003074a3c3c00c82090062018c01a854300461c1438185cb005e0db46b940359c9601446da4031996632e401a8ca4801f005c0018031187229e400b8e5100060dbc2728011005231042a383a50e7230ec024800f186a00fc5f04031802e000c02083a500622b345678e3f07c6018480f87050b960de401b8e511c7e0f8c80f87070ca21c0c7788061009238b45678acd074a0044722803f008a32c2018c01700060dbc01c8055203e0134018405587ce0f8c08d404d811a01041d2836f06c6018480f87050e061c1c32b85cb1de219447e2837908ce1b1c27780cb15ba2b6c022c7351f9d00e600180171ca20dbc008855b005100de5a88e4309e632c2019c2e10426367a018ced50e0900be02a84f8802f030c00183a520d202f40018c6500820e945f38a7114da31b42a1817b079d003e031808f07ca01041d28363080219947e4804d014a18543828703083a107c20d82d10b963bc40db8775200e005c1a78109047e098c33a8893019e09bc5354003800639040078003178900862e980ae801f030c05e8021001e000c66c80111d823f4c01d82791d8900860018c64801f000c73d80bd001d00761f2854d1509003e001800f19b231947e9801c801f003c7308ec2803b1e8c32a8ef1211e383411e8ec2801f3b046328cd91c1a00cc761400380062e8c0018075001e000c712400f8006003c00e8021074e408421c909900220fdc03986cf08fe1dac05a85350a72394401b802f0072011401880770115011602f844107063d3c1df8840807307a41198ae712d6279403e89c4805f386c303802f0be226ea010c76b0f0210ac1d39089204210ec84c80110d9e11fc7ab85351ca200dc1478e1b0be2008201bcfa11c9900c6440905e805f054c7b640219ea2181c4dd401d803a0fdc03980b309ca155c7288e65004206ac7df856f058900861fb807300ee060a00ece4d07ee01cc05983a7213240842208030801f000c00e8cb5018e003c01b801108fe00bc01c82291c3600840a88102806f0044726402385ee4062010c5f307ce3e840de8d6d002637ba007c0c7002239347d0800f0452391c70d85f3037a1e04092400f802239347d0806307ea01641ee809508fe0e9c036885b0f3e0e4c2d388cb09c21f3c03784b908aa10cc72383e7207a003c381401d800632d4001801d018e17e41048e511c9e05b4726401d818e01648158e1b0bf208b4727807f1be1003e77886f7015e11e411b8fda8007008400180491769000e01b8021017a030c00140098bfe0bbc19a400380120174007800316722d2c5e88bcd07ce00740118b74803b115c52c8b93099e085400e8375043a07545b0806b1f961ef41cc8654803b085426783e7008a3e8c0b486930cba0e7431e820705be058c09c813d16c2007445c402382ba295c002871b00f5000e004805d001e2ce40118b4d1692000c5a1402380462f3481e87050e06295c0018b670cae3e8c033810c800740f438286570005019e0698abb16f6293c0ea402394b60f9c5e78023207a1c0c52b8b7703aa2e540298b8480bb2eac0078b3917a2086c0348bcc804741045b1400f80222f4a004c0c316720e9c0048023001e0f945a5805d1ee6410202ecb6304062d4a007c10506ea2d2c5e6804507ca01ac5c9809d001e1952029c04505a5008e1d38f3f0126008c5a683211681008e1f2805304061b140118b9080a72e545c2803d89aa0cda011c7050e06195c0078b7b1f462e52007cef1047a003c6aa400980120f9459c80230a9601c48208b5680472f445d583a7020a008c5af8b4917023f2c32e8b910c7a082a011c0c116c2010c1bb82b48013008c3c0803d00e203345b5845d011a152c1f288e300122a1201ec54b16622cb42f9814b037a2cda011c78107ca3cec5a68b3b1cce2ddc3278bcf204a057432a871b000a02747d28001061e04c2010c037004202f4011403187b613b2011c0c30062008c02e80670076014c01e8ca680cf00ec029803d0a960f940318e63023e2a1403387811ac101762a583e500ba2f8c2f98bdf0ee6004c3a38bdd1e022f947d281510f022f6a02ec54b00ba30b203fc06305660dd2036c3a706fd019e0a781531a1d00c6011806d185a) (ReplayFast.packedGroup 5 0x2e04f802280133f2c03d4005801e012a001c0110116001405580970436000c04d82470142197432a863d1dde002402a8077002600fa004c0ab000a025c027800a800b0024055800d012641cc024800b02ba0fc4055800500f5002e001805e801302ac001800f00be002403480650042019a004c00f0156002405189d10149002605585c30091000e00180a70156026c00580c6800702ac00687810022023c001839d075a0e9c004808300fe01f4044808708ae010c0a7806306ca027432a86591de20d7c32880851d3a07ec0728fe48013003400183a7075a02ac3c0802d001200ec03d801f011a00dc00d803e801300bc01840038022022c004800d01561e0403d802b00063ee4046865b029e009a00fc03506ca02a400f814f011900be03a806501461524017402ba0e600fc0358549006d006e22b814f0bda0a8a004c011011602b4055809b001a1e040088009012e01e40158041007e01ac01b84570086006a015c0ab042a028403d865b004f3c0402484e3008d00261fa839304f60024040802b095a129401340ad8072133c0558215018a023c01a804b0f4601ec32a835f0091002610e8a49051a12b4004833c806719ac036402d814e0fb401640138066004a036c36311590036008806d011602ac006804c8157013406180188153115c02440a5842a00fa051c2150089008603181c4800f00fc096802880030fcc11e8a1b042a001c0008020807b0dd401c83f30079009e6248026813f04b40204003800605ca04cc0031d6d025e0018e5a812b000c582409180062c1a046c0031a7d022e0018eb48113000c5df408780063a42042c0031c0d020e0018eb080ff000c6a0407d80063aa203dc0031d4d01de0018ea480eb000c5dd407380062eb2038c0031ce501be0018e7880db000c73a406b8006344a034c0031a79019e0018d3a80cb000c5ad40618006351202fc0031b1901760018d7e80b7000c67840598006359202bc0031ab101560018d8a80a7000c6c4405180062dc2026c0031c71012e0018bbc8093000c757404780063ae2022c003171901060018e00807f000c70140398006381201bc0031c1100d60018e8e8063000c5dc402f80062f02014c0031ba500960018b7e8047000c6e8401d8006340a00cc00318bd005e66a80038006003e062800a8007005c0618019002e003c001847f005e00c40118b39017a0dbc023802517a62f14196806b003900961b780bd1696009401f8f91006a00a42a38053172500be00b800f000600bc018cb390022042a017c017001e000c01b802f017a00940188039165a2ca459e8b3b165e08f42a58a40807300345bb8b9503c6))) (q (q (ReplayFast.packedGroup 3 0x34001800100ce1e04038800b012e41e4020400b8006019c7c8800a8003000404b80030012054c01d809d0cb63c041398061012a02443c0806f01b6377a000c00900c6003400180a708fe004c305801b00d608f426a812d000219a400e807f0a8e005200dc00d1f2200f2009c00300c21e040378011006d0026022800300ca01d4006801302ba01443c0807307d641e400480248027000404484d5047a000c03283f3011e02c43a9866b004a3f64039806d006100461f9808f09aa00cc4a340099f22025a002c6551de2251c01f400380060264002823d007100160028009001b000c04c400987e61db433186570011) (ReplayFast.packedGroup 2 0x91a005c03b07e6023c005901908be273c335804100e21354361400b80a60164008805c800f00ec1f9809d09d619540ae8ef1128e0162002c07700020154004803b001a0014380400180120034000800b02ea001a005c003000201a400580971f2200a2005c00100ee002401d800d02a6001404e40018012)) (q (ReplayFast.packedGroup 1 0x24006800500ae04b402c4005800a002401d89cf00f5000e0028001001200ec001800700b6273c0334007800a0004004800d0136002c215800709a6) (ReplayFast.packedGroup 0 0x202f40264001802e0004061804c8003006400780030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25069 : (runProg 6 (evenMask 217) (s25069,get4 s25069 0) p25069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h72 h80 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u72 Z812 72) 80) 112)
  have u78 := (R u112 (R u80 (R u72 Z818 72) 80) 112)
  have u76 := (R u112 (R u80 (R u72 Z821 72) 80) 112)
  have u96 := (R u112 (R u80 (R u72 Z823 72) 80) 112)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4238 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,Z5596,Z1063,Z1063⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6916 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R Z3206 u128 128),(R (R (R Z7606 u85 85) u104 104) u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z163 u8 8),Z4416,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1324,Z6134,Z1324,Z1324⟩,⟨(R u57 Z2499 57),(R Z7040 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3441,(R (R (R Z7759 u52 52) u111 111) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z509 u76 76),Z4586,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1502,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1502,Z1502⟩,⟨Z2790,Z7205,Z2790,Z2790⟩,Z3670⟩,⟨⟨Z898,(R Z5085 u78 78),Z898,Z898⟩,⟨Z1761,(R Z6801 u111 111),Z1761,Z1761⟩,⟨(R u121 Z2945 121),(R Z7356 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4054 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4278,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R Z5748 u96 96),Z1134,Z1134⟩,⟨(R Z2140 u44 44),(R Z6958 u128 128),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3269,(R (R Z7646 u24 24) u110 110),Z3269,Z3269⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4460,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1358,(R (R Z6219 u52 52) u116 116),Z1358,Z1358⟩,⟨Z2573,(R (R Z7091 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3509,(R (R Z7792 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4636,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1518,(R (R (R Z6697 u52 52) u116 116) u128 128),Z1518,Z1518⟩,⟨Z2806,(R (R (R Z7234 u24 24) u52 52) u116 116),Z2806,Z2806⟩,Z3746⟩,⟨⟨Z926,(R Z5136 u78 78),Z926,Z926⟩,⟨Z1822,(R (R Z6824 u24 24) u111 111),Z1822,Z1822⟩,⟨(R u121 Z2977 121),(R (R Z7489 u24 24) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,Z5879,Z1168,Z1168⟩,⟨(R u112 (R u108 Z2250 108) 112),(R Z6980 u24 24),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨Z3331,(R (R (R (R Z7674 u24 24) u52 52) u110 110) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u72 Z391 72),Z4512,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1393 91),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2644 u116 116),(R Z7127 u128 128),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3569,(R (R (R Z7837 u52 52) u110 110) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z676,Z4700,Z676,Z676⟩,⟨(R u27 Z1554 27),Z6734,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2856,(R Z7269 u104 104),Z2856,Z2856⟩,Z3810⟩,⟨⟨(R u91 Z964 91),(R Z5192 u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R (R Z6862 u104 104) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z3074 u52 52),Z7520,(R Z3074 u52 52),(R Z3074 u52 52)⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨Z88,Z4368,Z88,Z88⟩,⟨(R u72 Z1237 72),Z6036,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u101 Z2320 101),(R (R Z7015 u104 104) u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3382,(R (R Z7722 u110 110) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z460,(R Z4548 u96 96),Z460,Z460⟩,⟨Z1455,Z6493,Z1455,Z1455⟩,⟨(R u101 Z2738 101),(R (R Z7167 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3617⟩,⟨⟨Z744,(R (R Z4908 u76 76) u78 78),Z744,Z744⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6760 u52 52) u116 116),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u57 Z2916 57),(R Z7321 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3861⟩,⟨⟨Z1026,(R Z5462 u96 96),Z1026,Z1026⟩,⟨(R u37 Z1959 37),(R Z6889 u24 24),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z3143 121),(R (R (R Z7563 u52 52) u116 116) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4246 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z5649,Z1095,Z1095⟩,⟨(R u57 Z2074 57),(R Z6924 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3211,(R (R (R Z7611 u85 85) u104 104) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z191 u76 76),(R Z4428 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1330,(R (R Z6156 u52 52) u116 116),Z1330,Z1330⟩,⟨(R u121 Z2532 121),(R Z7045 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3447,(R (R Z7764 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u27 Z518 27),Z4600,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1506,(R (R (R Z6657 u52 52) u110 110) u116 116),Z1506,Z1506⟩,⟨Z2794,Z7213,Z2794,Z2794⟩,Z3692⟩,⟨⟨Z908,(R Z5098 u78 78),Z908,Z908⟩,⟨Z1773,(R (R Z6806 u24 24) u85 85),Z1773,Z1773⟩,⟨(R u57 Z2949 57),(R (R Z7371 u104 104) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1138,(R Z5752 u96 96),Z1138,Z1138⟩,⟨(R u108 Z2157 108),(R (R Z6965 u85 85) u110 110),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3277,(R Z7650 u24 24),Z3277,Z3277⟩⟩,⟨⟨Z317,(R Z4470 u96 96),Z317,Z317⟩,⟨(R u91 Z1379 91),Z6254,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2585,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2585,Z2585⟩,⟨Z3515,(R (R Z7805 u104 104) u110 110),Z3515,Z3515⟩⟩,⟨⟨Z621,Z4674,Z621,Z621⟩,⟨Z1525,Z6713,Z1525,Z1525⟩,⟨Z2819,(R Z7242 u110 110),Z2819,Z2819⟩,Z3756⟩,⟨⟨Z930,(R (R Z5145 u78 78) u96 96),Z930,Z930⟩,⟨Z1848,(R Z6833 u110 110),Z1848,Z1848⟩,⟨(R u121 Z2981 121),(R Z7499 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1183,Z5965,Z1183,Z1183⟩,⟨(R u112 (R u108 Z2255 108) 112),(R Z6991 u128 128),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨Z3339,(R (R Z7679 u24 24) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z406,(R Z4520 u96 96),Z406,Z406⟩,⟨(R u27 Z1398 27),(R Z6459 u24 24),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2703 37),(R (R Z7133 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3578,(R (R (R Z7844 u52 52) u111 111) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z680,Z4712,Z680,Z680⟩,⟨(R u27 Z1564 27),(R Z6743 u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2861,(R Z7281 u110 110),Z2861,Z2861⟩,Z3816⟩,⟨⟨(R u91 Z980 91),Z5412,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),(R Z6872 u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u108 Z3094 108),(R (R Z7527 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4380 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z1246 72),Z6066,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2348,(R Z7025 u110 110),Z2348,Z2348⟩,⟨Z3388,(R (R Z7728 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z466,Z4556,Z466,Z466⟩,⟨Z1470,(R (R Z6519 u52 52) u116 116),Z1470,Z1470⟩,⟨Z2755,(R Z7175 u85 85),Z2755,Z2755⟩,Z3633⟩,⟨⟨(R u1 Z836 1),(R (R Z4919 u76 76) u78 78),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6767 u24 24),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2926 57),(R Z7333 u24 24),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3866⟩,⟨⟨(R Z1038 u116 116),Z5472,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1969 37),(R Z6900 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3158,(R (R Z7569 u24 24) u85 85),Z3158,Z3158⟩,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z5704,Z1103,Z1103⟩,⟨(R u121 Z2102 121),Z6930,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3252,(R (R (R (R Z7623 u52 52) u85 85) u111 111) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4436,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1347,Z6172,Z1347,Z1347⟩,⟨Z2548,Z7054,Z2548,Z2548⟩,⟨Z3456,(R Z7773 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u91 Z554 91),Z4608,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1510,(R (R Z6672 u110 110) u128 128),Z1510,Z1510⟩,⟨Z2798,(R Z7217 u85 85),Z2798,Z2798⟩,Z3716⟩,⟨⟨Z914,(R Z5115 u78 78),Z914,Z914⟩,⟨Z1801,(R (R Z6813 u85 85) u111 111),Z1801,Z1801⟩,⟨(R u57 Z2953 57),(R (R (R Z7384 u52 52) u110 110) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4079 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u85 85),Z5813,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2168 u110 110),(R Z6969 u85 85),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R Z3288 u48 48),(R (R (R Z7656 u24 24) u52 52) u116 116),(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨(R Z324 u8 8),Z4478,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1383 91),(R Z6350 u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2589 u116 116),(R (R Z7112 u24 24) u110 110),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3524,(R (R Z7809 u104 104) u111 111),Z3524,Z3524⟩⟩,⟨⟨Z642,Z4682,Z642,Z642⟩,⟨Z1535,Z6720,Z1535,Z1535⟩,⟨Z2831,Z7254,Z2831,Z2831⟩,Z3780⟩,⟨⟨Z934,(R Z5154 u78 78),Z934,Z934⟩,⟨(R u37 Z1879 37),(R Z6843 u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7504 u24 24) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u85 85),(R Z6008 u110 110),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R Z6997 u52 52) u116 116),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z3353,(R (R (R (R Z7684 u24 24) u52 52) u116 116) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z434 65),(R Z4532 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1402 27),(R (R Z6473 u24 24) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2712 37),(R Z7140 u111 111),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3593,(R (R (R Z7851 u52 52) u116 116) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z690,Z4718,Z690,Z690⟩,⟨(R u91 Z1590 91),Z6750,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7288 u52 52) u116 116),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3829⟩,⟨⟨Z992,Z5441,Z992,Z992⟩,⟨(R u101 Z1899 101),(R (R Z6878 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z3112 57),(R (R Z7540 u104 104) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4388,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6087 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),(R Z7029 u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3415,(R Z7740 u128 128),Z3415,Z3415⟩⟩,⟨⟨Z478,Z4568,Z478,Z478⟩,⟨Z1489,(R Z6568 u128 128),Z1489,Z1489⟩,⟨Z2764,(R Z7180 u104 104),Z2764,Z2764⟩,Z3642⟩,⟨⟨(R u65 Z866 65),(R Z4988 u76 76),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z6771 u104 104),Z1726,Z1726⟩,⟨(R u121 Z2933 121),(R Z7340 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3879⟩,⟨⟨Z1043,Z5506,Z1043,Z1043⟩,⟨(R u37 Z1973 37),Z6906,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3174,(R (R (R (R Z7574 u24 24) u52 52) u85 85) u116 116),Z3174,Z3174⟩,(R (R Z4212 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4264,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5723 u96 96),Z1114,Z1114⟩,⟨Z2117,Z6949,Z2117,Z2117⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7633 u24 24),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4450,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1354,Z6196,Z1354,Z1354⟩,⟨(R Z2562 u52 52),(R Z7067 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3477,(R (R Z7786 u110 110) u128 128),Z3477,Z3477⟩⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨Z1514,(R (R Z6691 u52 52) u116 116),Z1514,Z1514⟩,⟨Z2802,(R Z7228 u24 24),Z2802,Z2802⟩,Z3724⟩,⟨⟨Z921,(R Z5123 u78 78),Z921,Z921⟩,⟨Z1815,(R Z6819 u24 24),Z1815,Z1815⟩,⟨(R u121 Z2973 121),(R (R Z7392 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨Z35,Z4312,Z35,Z35⟩,⟨Z1160,Z5869,Z1160,Z1160⟩,⟨(R u108 Z2198 108),(R (R Z6976 u24 24) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3321,(R (R (R (R Z7663 u24 24) u52 52) u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4502,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1388 91),(R (R Z6403 u24 24) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2632,(R Z7116 u24 24),Z2632,Z2632⟩,⟨Z3563,(R (R (R (R Z7814 u52 52) u104 104) u116 116) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z4690,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6727 u52 52) u116 116),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2850,(R Z7264 u128 128),Z2850,Z2850⟩,Z3787⟩,⟨⟨(R u27 Z941 27),(R Z5187 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R (R Z6857 u104 104) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7509 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4360,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1200 u85 85),(R (R Z6016 u52 52) u116 116),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2281 37),Z7007,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3375,(R (R Z7701 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z447 65),(R Z4540 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1424 91),(R (R (R Z6479 u24 24) u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2722,(R (R (R Z7159 u52 52) u110 110) u116 116),Z2722,Z2722⟩,Z3613⟩,⟨⟨Z735,Z4726,Z735,Z735⟩,⟨Z1610,Z6754,Z1610,Z1610⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7312 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z3854⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5452,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1904 101),(R Z6883 u128 128),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z3136 121),(R (R (R Z7557 u52 52) u111 111) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨Z139,Z4408,Z139,Z139⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6102,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2403 u48 48),(R (R (R Z7033 u52 52) u116 116) u128 128),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3434,(R (R Z7747 u104 104) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z485,Z4578,Z485,Z485⟩,⟨(R Z1498 u85 85),Z6596,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2776 u38 38),Z7186,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3663⟩,⟨⟨Z887,(R (R Z5069 u78 78) u79 79),Z887,Z887⟩,⟨(R Z1735 u38 38),(R Z6778 u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z7349 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3951⟩,⟨⟨Z1051,Z5582,Z1051,Z1051⟩,⟨(R u101 Z2000 101),(R Z6911 u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z3181,(R Z7586 u85 85),Z3181,Z3181⟩,(R Z4220 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4240 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1065,(R Z5599 u96 96),Z1065,Z1065⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R Z6920 u24 24),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7607 u85 85) u104 104) u111 111),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z164 u8 8),Z4422,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1327,(R Z6146 u110 110),Z1327,Z1327⟩,⟨(R u57 Z2506 57),(R Z7041 u24 24),(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3443,(R Z7761 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R Z510 u78 78),Z4588,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1503,(R Z6618 u104 104),Z1503,Z1503⟩,⟨Z2791,(R Z7207 u104 104),Z2791,Z2791⟩,Z3689⟩,⟨⟨Z901,(R Z5089 u78 78),Z901,Z901⟩,⟨Z1762,(R (R Z6802 u52 52) u116 116),Z1762,Z1762⟩,⟨Z2946,(R (R Z7358 u52 52) u116 116),Z2946,Z2946⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4282,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,(R Z5749 u96 96),Z1135,Z1135⟩,⟨(R u108 Z2145 108),(R (R Z6959 u24 24) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3271,(R (R Z7647 u24 24) u111 111),Z3271,Z3271⟩⟩,⟨⟨(R Z272 u38 38),Z4462,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1365 27),(R Z6232 u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2574,(R Z7094 u128 128),Z2574,Z2574⟩,⟨Z3510,(R (R (R Z7793 u52 52) u116 116) u128 128),Z3510,Z3510⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4638,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1519,(R (R (R Z6698 u52 52) u116 116) u128 128),Z1519,Z1519⟩,⟨Z2807,(R Z7235 u24 24),Z2807,Z2807⟩,Z3747⟩,⟨⟨Z927,(R (R Z5138 u78 78) u96 96),Z927,Z927⟩,⟨Z1825,(R (R (R Z6825 u24 24) u52 52) u116 116),Z1825,Z1825⟩,⟨(R u121 Z2978 121),(R Z7490 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),Z5954,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z2251 108),(R Z6986 u110 110),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3333,(R (R Z7675 u24 24) u110 110),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4514 u96 96),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u27 Z1395 27),(R (R (R Z6435 u52 52) u85 85) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2645 u116 116),(R Z7129 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R (R (R Z7838 u52 52) u110 110) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z677,Z4702,Z677,Z677⟩,⟨(R u27 Z1558 27),(R Z6735 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2857,(R Z7270 u104 104),Z2857,Z2857⟩,Z3811⟩,⟨⟨(R u91 Z967 91),(R Z5309 u79 79),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R (R Z6869 u110 110) u111 111),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z3075 u44 44),(R Z7523 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4370,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1239 72),Z6046,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z2322 101),(R (R Z7022 u110 110) u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3384,(R (R (R Z7723 u52 52) u111 111) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z462,(R Z4550 u96 96),Z462,Z462⟩,⟨Z1467,Z6495,Z1467,Z1467⟩,⟨(R u101 Z2740 101),(R (R Z7168 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3619⟩,⟨⟨(R Z745 u16 16),(R (R Z4909 u76 76) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6761,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2917 57),(R Z7322 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3862⟩,⟨⟨Z1027,(R Z5463 u96 96),Z1027,Z1027⟩,⟨(R u37 Z1960 37),Z6890,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z3144 121),(R Z7565 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4248 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1100,(R Z5659 u96 96),Z1100,Z1100⟩,⟨(R u57 Z2083 57),(R Z6926 u110 110),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z3219,(R (R (R Z7618 u85 85) u110 110) u111 111),Z3219,Z3219⟩⟩,⟨⟨Z194,Z4430,Z194,Z194⟩,⟨Z1331,(R Z6166 u128 128),Z1331,Z1331⟩,⟨Z2537,(R Z7047 u110 110),Z2537,Z2537⟩,⟨Z3449,(R (R (R Z7765 u52 52) u116 116) u128 128),Z3449,Z3449⟩⟩,⟨⟨(R u27 Z522 27),Z4602,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1507,(R (R (R Z6658 u52 52) u110 110) u116 116),Z1507,Z1507⟩,⟨Z2795,(R Z7214 u128 128),Z2795,Z2795⟩,Z3694⟩,⟨⟨Z910,(R Z5099 u78 78),Z910,Z910⟩,⟨Z1786,(R Z6807 u85 85),Z1786,Z1786⟩,⟨(R u57 Z2950 57),(R (R Z7372 u104 104) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4298,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,Z5783,Z1139,Z1139⟩,⟨(R u108 Z2158 108),(R (R Z6966 u85 85) u111 111),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3279,(R (R Z7652 u24 24) u104 104),Z3279,Z3279⟩⟩,⟨⟨Z320,(R Z4472 u96 96),Z320,Z320⟩,⟨(R u91 Z1380 91),(R Z6270 u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2586,(R Z7108 u24 24),Z2586,Z2586⟩,⟨Z3517,(R (R Z7806 u104 104) u110 110),Z3517,Z3517⟩⟩,⟨⟨Z622,Z4676,Z622,Z622⟩,⟨Z1526,Z6714,Z1526,Z1526⟩,⟨Z2827,(R (R Z7244 u52 52) u116 116),Z2827,Z2827⟩,Z3763⟩,⟨⟨Z931,(R (R Z5146 u78 78) u96 96),Z931,Z931⟩,⟨(R u108 Z1853 108),(R (R Z6835 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2982 121),(R (R Z7500 u85 85) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4332,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,Z5974,Z1184,Z1184⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z6993 u104 104),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨Z3341,(R (R Z7680 u24 24) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z411 1),(R Z4522 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),(R (R Z6462 u24 24) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2706 37),Z7134,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3579,(R (R (R (R Z7845 u52 52) u111 111) u116 116) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z681,Z4714,Z681,Z681⟩,⟨(R u27 Z1565 27),(R (R Z6744 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2862,(R (R Z7282 u110 110) u128 128),Z2862,Z2862⟩,Z3817⟩,⟨⟨(R u91 Z982 91),Z5414,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),(R (R Z6873 u110 110) u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z3100 u116 116) u128 128),Z7529,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4382,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1249 u96 96),(R Z6083 u111 111),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7026 u110 110) u128 128),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3390,(R (R (R Z7729 u52 52) u116 116) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z471,Z4558,Z471,Z471⟩,⟨Z1476,(R Z6548 u110 110),Z1476,Z1476⟩,⟨Z2757,(R Z7176 u24 24),Z2757,Z2757⟩,Z3635⟩,⟨⟨(R u1 Z842 1),(R Z4962 u76 76),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6768,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2929 57),(R (R Z7335 u24 24) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3868⟩,⟨⟨(R Z1039 u116 116),Z5480,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1970 37),Z6901,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3160,(R (R (R Z7570 u24 24) u85 85) u104 104),Z3160,Z3160⟩,(R Z4202 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4256,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1104,(R Z5713 u96 96),Z1104,Z1104⟩,⟨(R u121 Z2106 121),(R Z6931 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7627 u52 52) u85 85) u116 116),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4438,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1350,(R Z6185 u24 24),Z1350,Z1350⟩,⟨Z2558,Z7058,Z2558,Z2558⟩,⟨Z3460,(R Z7774 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u91 Z558 91),Z4610,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1511,(R (R (R Z6674 u52 52) u111 111) u116 116),Z1511,Z1511⟩,⟨Z2799,(R (R Z7219 u85 85) u104 104),Z2799,Z2799⟩,Z3718⟩,⟨⟨Z916,(R (R Z5116 u78 78) u96 96),Z916,Z916⟩,⟨Z1812,(R (R (R Z6814 u52 52) u85 85) u116 116),Z1812,Z1812⟩,⟨(R u57 Z2954 57),(R Z7385 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u85 85),Z5816,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,(R Z6972 u24 24),Z2170,Z2170⟩,⟨Z3317,(R Z7658 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R Z352 u79 79),Z4490,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u91 Z1384 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2591 u116 116),(R (R Z7113 u24 24) u111 111),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3525,(R (R Z7810 u104 104) u111 111),Z3525,Z3525⟩⟩,⟨⟨Z643,Z4684,Z643,Z643⟩,⟨Z1544,Z6721,Z1544,Z1544⟩,⟨Z2837,(R Z7256 u128 128),Z2837,Z2837⟩,Z3783⟩,⟨⟨Z935,(R Z5161 u78 78),Z935,Z935⟩,⟨(R u37 Z1880 37),(R (R Z6844 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7506 u24 24) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4354,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u85 85),(R Z6012 u111 111),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z7000 u128 128),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨Z3359,(R Z7691 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z437 65),(R Z4534 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1403 27),(R (R Z6475 u24 24) u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2714 37),(R (R Z7141 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3595⟩,⟨⟨Z691,Z4720,Z691,Z691⟩,⟨(R u91 Z1592 91),(R Z6751 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2889,(R (R (R Z7289 u52 52) u116 116) u128 128),Z2889,Z2889⟩,Z3830⟩,⟨⟨Z1003,(R Z5443 u96 96),Z1003,Z1003⟩,⟨(R u101 Z1901 101),(R (R Z6879 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z3118 57),(R (R Z7541 u104 104) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4398,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6088 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z7030 u111 111) u128 128),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3417,(R (R Z7742 u104 104) u110 110),Z3417,Z3417⟩⟩,⟨⟨Z481,Z4570,Z481,Z481⟩,⟨(R Z1494 u85 85),(R Z6570 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2766,(R Z7182 u110 110),Z2766,Z2766⟩,Z3644⟩,⟨⟨(R Z878 u85 85),(R (R Z5003 u76 76) u96 96),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1728,(R Z6773 u110 110),Z1728,Z1728⟩,⟨(R u121 Z2934 121),(R Z7341 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3880⟩,⟨⟨Z1044,Z5507,Z1044,Z1044⟩,⟨(R u37 Z1974 37),Z6907,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3178,(R (R Z7575 u24 24) u85 85),Z3178,Z3178⟩,(R Z4214 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4270 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z5724 u96 96),Z1115,Z1115⟩,⟨Z2122,(R Z6953 u110 110),Z2122,Z2122⟩,⟨Z3265,(R (R (R Z7639 u24 24) u52 52) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z247,Z4454,Z247,Z247⟩,⟨Z1355,(R Z6210 u110 110),Z1355,Z1355⟩,⟨(R Z2563 u52 52),(R Z7082 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3491,(R (R (R Z7787 u52 52) u111 111) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4618,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1515,(R (R Z6693 u52 52) u116 116),Z1515,Z1515⟩,⟨Z2803,(R Z7229 u24 24),Z2803,Z2803⟩,Z3742⟩,⟨⟨Z922,(R Z5124 u78 78),Z922,Z922⟩,⟨Z1817,(R Z6820 u24 24),Z1817,Z1817⟩,⟨(R u121 Z2974 121),(R (R Z7393 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4316,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1162,Z5870,Z1162,Z1162⟩,⟨(R u108 Z2205 108),(R (R Z6977 u24 24) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3322,(R (R Z7664 u24 24) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u72 Z385 72),Z4504,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1389 91),(R Z6406 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2639,Z7118,Z2639,Z2639⟩,⟨Z3564,(R (R Z7817 u104 104) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R (R Z666 u78 78) u79 79),Z4692,(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6728,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2853,(R (R Z7266 u104 104) u110 110),Z2853,Z2853⟩,Z3789⟩,⟨⟨(R u27 Z945 27),(R Z5188 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6858 u104 104) u111 111),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7510 u24 24),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1230 72),Z6020,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z2284 37),(R Z7008 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3376,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z450 65),(R Z4542 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),(R Z6481 u24 24),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2729 101),(R Z7160 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩,⟨⟨Z738,Z4728,Z738,Z738⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6756 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R Z7316 u52 52) u116 116),(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩,Z3858⟩,⟨⟨(R (R Z1015 u24 24) u52 52),(R Z5454 u96 96),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u101 Z1937 101),Z6884,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z3137 121),(R (R Z7560 u111 111) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z141,Z4410,Z141,Z141⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6114,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u48 48),(R Z7035 u128 128),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3436,(R (R (R Z7755 u52 52) u110 110) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4580,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1499 u85 85),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2777 u38 38),(R Z7187 u128 128),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3665⟩,⟨⟨Z890,(R Z5076 u78 78),Z890,Z890⟩,⟨(R Z1737 u38 38),(R Z6793 u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2941 121),Z7350,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3959⟩,⟨⟨Z1055,Z5583,Z1055,Z1055⟩,⟨(R (R Z2009 u104 104) u111 111),(R (R Z6913 u52 52) u116 116),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨Z3193,(R (R Z7589 u85 85) u104 104),Z3193,Z3193⟩,(R Z4222 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4242 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1066,(R Z5606 u96 96),Z1066,Z1066⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z6922,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u72 Z173 72),Z4424,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1328,(R (R Z6153 u52 52) u116 116),Z1328,Z1328⟩,⟨(R u121 Z2516 121),Z7042,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3445,(R (R Z7762 u111 111) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4590,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1504,(R (R Z6625 u104 104) u128 128),Z1504,Z1504⟩,⟨Z2792,(R Z7209 u110 110),Z2792,Z2792⟩,Z3690⟩,⟨⟨Z904,(R Z5090 u78 78),Z904,Z904⟩,⟨Z1763,Z6803,Z1763,Z1763⟩,⟨(R u57 Z2947 57),(R Z7361 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4290,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R Z5750 u96 96),Z1136,Z1136⟩,⟨(R u108 Z2147 108),(R Z6960 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3273,(R (R (R Z7648 u24 24) u52 52) u116 116),Z3273,Z3273⟩⟩,⟨⟨(R Z298 u78 78),Z4464,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1377 27),(R Z6245 u24 24),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2577,(R (R Z7095 u24 24) u85 85),Z2577,Z2577⟩,⟨Z3512,(R (R (R Z7803 u104 104) u110 110) u111 111),Z3512,Z3512⟩⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨Z1520,(R (R (R Z6699 u52 52) u116 116) u128 128),Z1520,Z1520⟩,⟨Z2810,(R Z7236 u24 24),Z2810,Z2810⟩,Z3749⟩,⟨⟨Z928,(R (R Z5139 u78 78) u96 96),Z928,Z928⟩,⟨Z1831,(R Z6826 u24 24),Z1831,Z1831⟩,⟨(R u121 Z2979 121),(R Z7491 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4326 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1173 u24 24),Z5958,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2252 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3335,(R (R Z7676 u24 24) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4516 u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u27 Z1396 27),(R Z6453 u24 24),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2646,(R Z7131 u110 110),Z2646,Z2646⟩,⟨Z3574,(R (R (R (R Z7839 u52 52) u110 110) u116 116) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z678,Z4704,Z678,Z678⟩,⟨(R u27 Z1559 27),Z6739,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2858,(R (R Z7271 u104 104) u128 128),Z2858,Z2858⟩,Z3813⟩,⟨⟨(R u91 Z971 91),Z5323,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),(R (R (R Z6870 u52 52) u110 110) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7525 u110 110),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4374,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1240,(R Z6050 u85 85),Z1240,Z1240⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R (R Z7023 u52 52) u110 110) u116 116),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3385,(R (R Z7726 u111 111) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z463,(R Z4552 u96 96),Z463,Z463⟩,⟨Z1468,(R (R Z6517 u52 52) u116 116),Z1468,Z1468⟩,⟨Z2753,(R (R (R Z7169 u52 52) u116 116) u128 128),Z2753,Z2753⟩,Z3620⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4910 u76 76) u78 78) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6762,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2918 57),(R (R Z7324 u85 85) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3863⟩,⟨⟨Z1029,Z5469,Z1029,Z1029⟩,⟨(R u37 Z1961 37),(R Z6896 u111 111),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z3150 121),(R (R Z7567 u24 24) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4250 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1101,(R Z5661 u96 96),Z1101,Z1101⟩,⟨(R u121 Z2096 121),(R (R Z6928 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3221,(R (R (R (R Z7619 u52 52) u85 85) u110 110) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4432,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1344,(R Z6167 u128 128),Z1344,Z1344⟩,⟨Z2541,(R (R Z7049 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3451,(R (R Z7771 u104 104) u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u27 Z524 27),Z4604,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1508,(R (R (R Z6659 u52 52) u110 110) u116 116),Z1508,Z1508⟩,⟨Z2796,(R (R Z7215 u24 24) u85 85),Z2796,Z2796⟩,Z3696⟩,⟨⟨Z911,(R Z5100 u78 78),Z911,Z911⟩,⟨Z1787,(R (R Z6810 u85 85) u104 104),Z1787,Z1787⟩,⟨(R u57 Z2951 57),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4300,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5785,Z1140,Z1140⟩,⟨(R u108 Z2159 108),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3282,(R (R Z7654 u24 24) u110 110),Z3282,Z3282⟩⟩,⟨⟨(R Z322 u8 8),Z4474,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z6278 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2587,(R Z7109 u24 24),Z2587,Z2587⟩,⟨Z3519,(R (R (R Z7807 u104 104) u110 110) u128 128),Z3519,Z3519⟩⟩,⟨⟨Z628,Z4678,Z628,Z628⟩,⟨Z1531,Z6715,Z1531,Z1531⟩,⟨Z2829,(R Z7251 u110 110),Z2829,Z2829⟩,Z3775⟩,⟨⟨Z932,(R (R Z5147 u78 78) u96 96),Z932,Z932⟩,⟨(R u108 Z1859 108),(R Z6840 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2998,(R Z7502 u24 24),Z2998,Z2998⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4336,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R Z5977 u85 85),Z1193,Z1193⟩,⟨(R u112 (R u108 Z2261 108) 112),(R Z6995 u110 110),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨Z3351,(R (R (R Z7682 u24 24) u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z417 1),(R Z4524 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1400 27),(R (R Z6469 u24 24) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2708 37),(R Z7136 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3589,(R (R Z7849 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z688,Z4716,Z688,Z688⟩,⟨(R u27 Z1566 27),Z6745,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2867,(R (R (R Z7283 u52 52) u111 111) u116 116),Z2867,Z2867⟩,Z3823⟩,⟨⟨Z985,Z5431,Z985,Z985⟩,⟨(R u101 Z1897 101),(R (R (R Z6874 u52 52) u111 111) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z3105,(R (R Z7535 u52 52) u116 116),Z3105,Z3105⟩,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4384,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R Z6085 u52 52) u116 116),Z1254,Z1254⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R (R Z7027 u52 52) u111 111) u116 116),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3401,(R Z7731 u128 128),Z3401,Z3401⟩⟩,⟨⟨Z472,Z4560,Z472,Z472⟩,⟨Z1477,(R (R Z6554 u52 52) u116 116),Z1477,Z1477⟩,⟨Z2758,Z7177,Z2758,Z2758⟩,Z3637⟩,⟨⟨Z852,(R Z4965 u76 76),Z852,Z852⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6769,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2931 121),(R (R Z7338 u24 24) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩,⟨⟨(R Z1040 u116 116),Z5504,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1971 37),Z6903,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3172,(R (R (R Z7572 u24 24) u85 85) u110 110),Z3172,Z3172⟩,(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4258,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z5715 u96 96),Z1105,Z1105⟩,⟨(R u121 Z2109 121),(R Z6946 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z3259 u128 128),(R (R (R Z7628 u52 52) u85 85) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4446,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1351,(R Z6187 u24 24),Z1351,Z1351⟩,⟨Z2559,(R Z7060 u104 104),Z2559,Z2559⟩,⟨Z3463,(R (R Z7775 u104 104) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4612,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1512,(R (R Z6689 u52 52) u116 116),Z1512,Z1512⟩,⟨Z2800,(R (R Z7222 u85 85) u111 111),Z2800,Z2800⟩,Z3719⟩,⟨⟨Z918,(R Z5118 u78 78),Z918,Z918⟩,⟨Z1813,(R Z6815 u85 85),Z1813,Z1813⟩,⟨(R u57 Z2955 57),(R (R Z7387 u110 110) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1146 u85 85),Z5829,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2193 u44 44),(R Z6973 u24 24),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3318,(R (R (R Z7661 u24 24) u104 104) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4498,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1385 91),(R (R Z6387 u52 52) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2594,(R (R (R Z7114 u24 24) u52 52) u116 116),Z2594,Z2594⟩,⟨Z3539,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3539,Z3539⟩⟩,⟨⟨Z644,Z4686,Z644,Z644⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6725 u110 110),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2839,(R Z7259 u110 110),Z2839,Z2839⟩,Z3784⟩,⟨⟨Z936,(R Z5163 u78 78),Z936,Z936⟩,⟨(R u37 Z1882 37),(R (R Z6852 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7507 u24 24) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4122 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u85 85),(R (R Z6013 u52 52) u116 116),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2276,(R Z7003 u110 110),Z2276,Z2276⟩,⟨Z3372,(R (R Z7693 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z441 65),(R Z4536 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1404 27),(R (R (R Z6477 u24 24) u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2716 37),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3602⟩,⟨⟨(R Z694 u16 16),Z4722,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1597 91),(R Z6752 u24 24),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7291 u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3835⟩,⟨⟨(R Z1010 u24 24),Z5444,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1902 101),(R (R (R Z6880 u52 52) u116 116) u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3123 57),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4400,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6089,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2395,(R (R Z7031 u52 52) u116 116),Z2395,Z2395⟩,⟨Z3432,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z482,Z4572,Z482,Z482⟩,⟨(R Z1495 u85 85),(R (R Z6586 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2768,(R Z7183 u111 111),Z2768,Z2768⟩,Z3645⟩,⟨⟨Z883,(R Z5053 u76 76),Z883,Z883⟩,⟨(R Z1733 u38 38),(R (R Z6775 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2935 121),Z7343,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3881⟩,⟨⟨Z1046,Z5508,Z1046,Z1046⟩,⟨(R u101 Z1996 101),Z6908,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3179,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3179,Z3179⟩,(R Z4216 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4272 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R Z5741 u96 96),Z1132,Z1132⟩,⟨Z2134,(R (R Z6955 u52 52) u116 116),Z2134,Z2134⟩,⟨Z3266,(R Z7643 u24 24),Z3266,Z3266⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4456,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1356,(R Z6212 u110 110),Z1356,Z1356⟩,⟨(R Z2565 u52 52),(R Z7083 u24 24),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3495,(R Z7789 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4620,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1516,(R (R Z6694 u52 52) u116 116),Z1516,Z1516⟩,⟨Z2804,(R (R Z7232 u24 24) u110 110),Z2804,Z2804⟩,Z3743⟩,⟨⟨Z924,(R Z5125 u78 78),Z924,Z924⟩,⟨Z1818,(R (R Z6821 u24 24) u104 104),Z1818,Z1818⟩,⟨(R u121 Z2975 121),(R (R (R Z7394 u52 52) u116 116) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1164,Z5871,Z1164,Z1164⟩,⟨Z2211,(R (R (R Z6978 u24 24) u52 52) u116 116),Z2211,Z2211⟩,⟨Z3326,(R (R Z7665 u24 24) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4506,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u91 Z1390 91),(R Z6408 u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2641 u116 116),(R Z7122 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3566,(R (R (R (R Z7833 u52 52) u110 110) u111 111) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z668 u78 78) u79 79),Z4696,(R (R Z668 u78 78) u79 79),(R (R Z668 u78 78) u79 79)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6729,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2854,(R (R Z7267 u104 104) u111 111),Z2854,Z2854⟩,Z3792⟩,⟨⟨(R u27 Z951 27),(R Z5189 u78 78),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1889 101),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7512,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4131 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u72 Z1233 72),Z6024,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u37 Z2285 37),(R (R Z7010 u104 104) u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3378,(R (R (R Z7719 u52 52) u110 110) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z455,(R Z4544 u96 96),Z455,Z455⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z6483 u24 24),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u101 Z2732 101),(R (R (R Z7163 u52 52) u111 111) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3615⟩,⟨⟨Z739,Z4730,Z739,Z739⟩,⟨(R Z1628 u24 24),(R Z6758 u110 110),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2911 u104 104) u116 116) u128 128),(R Z7319 u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128)⟩,Z3859⟩,⟨⟨Z1016,(R Z5460 u96 96),Z1016,Z1016⟩,⟨(R u101 Z1938 101),Z6885,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z3138 121),(R (R Z7561 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z161,Z4412,Z161,Z161⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6118 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2490 57),Z7037,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3437,(R Z7756 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4582,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1500,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1500,Z1500⟩,⟨(R Z2778 u38 38),(R Z7203 u24 24),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3666⟩,⟨⟨Z894,(R (R Z5077 u78 78) u96 96),Z894,Z894⟩,⟨Z1759,Z6796,Z1759,Z1759⟩,⟨(R u121 Z2942 121),(R Z7352 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨Z1057,(R Z5587 u96 96),Z1057,Z1057⟩,⟨(R (R Z2032 u38 38) u48 48),Z6914,(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨Z3202,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3202,Z3202⟩,(R Z4230 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4244 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z5648,Z1067,Z1067⟩,⟨(R u57 Z2067 57),Z6923,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7609 u85 85) u104 104),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4426 u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1329,(R (R Z6154 u52 52) u116 116),Z1329,Z1329⟩,⟨(R u121 Z2529 121),Z7043,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3446,(R (R Z7763 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u27 Z515 27),Z4598,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1505,(R (R Z6627 u104 104) u128 128),Z1505,Z1505⟩,⟨Z2793,(R (R Z7211 u52 52) u116 116),Z2793,Z2793⟩,Z3691⟩,⟨⟨Z906,(R (R Z5091 u78 78) u96 96),Z906,Z906⟩,⟨Z1765,(R Z6805 u128 128),Z1765,Z1765⟩,⟨(R u57 Z2948 57),(R (R Z7366 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R Z5751 u96 96),Z1137,Z1137⟩,⟨Z2152,(R Z6961 u85 85),Z2152,Z2152⟩,⟨Z3275,(R Z7649 u24 24),Z3275,Z3275⟩⟩,⟨⟨Z300,Z4468,Z300,Z300⟩,⟨(R u91 Z1378 91),(R Z6247 u24 24),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2584,(R Z7096 u85 85),Z2584,Z2584⟩,⟨Z3514,(R (R (R (R Z7804 u52 52) u104 104) u110 110) u116 116),Z3514,Z3514⟩⟩,⟨⟨Z619,Z4644,Z619,Z619⟩,⟨Z1521,(R (R (R Z6700 u52 52) u116 116) u128 128),Z1521,Z1521⟩,⟨Z2813,Z7238,Z2813,Z2813⟩,Z3750⟩,⟨⟨Z929,(R (R Z5144 u78 78) u96 96),Z929,Z929⟩,⟨(R u108 Z1846 108),(R Z6827 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z7497 u52 52) u85 85) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4328 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,Z5961,Z1181,Z1181⟩,⟨(R u112 (R u108 Z2254 108) 112),Z6990,(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨Z3337,(R (R (R (R Z7678 u24 24) u52 52) u111 111) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4518 u96 96),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u27 Z1397 27),(R Z6455 u24 24),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2700,(R Z7132 u111 111),Z2700,Z2700⟩,⟨Z3575,(R (R (R Z7843 u52 52) u111 111) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z679,Z4710,Z679,Z679⟩,⟨(R u27 Z1560 27),(R Z6740 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2859,(R (R (R Z7279 u52 52) u110 110) u116 116),Z2859,Z2859⟩,Z3814⟩,⟨⟨(R u91 Z977 91),(R Z5369 u96 96),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z6871 u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7526 u111 111),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4378 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1243 72),Z6064,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2336,(R Z7024 u110 110),Z2336,Z2336⟩,⟨Z3386,(R (R Z7727 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z465,Z4554,Z465,Z465⟩,⟨Z1469,(R (R Z6518 u52 52) u116 116),Z1469,Z1469⟩,⟨Z2754,Z7174,Z2754,Z2754⟩,Z3632⟩,⟨⟨Z830,(R (R Z4917 u76 76) u78 78),Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6766 u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2923 57),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3864⟩,⟨⟨(R Z1037 u116 116),Z5470,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1962 37),(R (R Z6897 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3155,(R (R Z7568 u24 24) u85 85),Z3155,Z3155⟩,(R Z4190 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4252 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1102,Z5703,Z1102,Z1102⟩,⟨(R u121 Z2100 121),Z6929,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3236,(R (R Z7620 u85 85) u110 110),Z3236,Z3236⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4434,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1345,Z6170,Z1345,Z1345⟩,⟨Z2547,Z7050,Z2547,Z2547⟩,⟨Z3452,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u27 Z531 27),Z4606,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1509,(R (R (R Z6660 u52 52) u110 110) u116 116),Z1509,Z1509⟩,⟨Z2797,(R Z7216 u85 85),Z2797,Z2797⟩,Z3715⟩,⟨⟨Z913,(R Z5101 u78 78),Z913,Z913⟩,⟨Z1788,(R (R Z6812 u85 85) u110 110),Z1788,Z1788⟩,⟨(R u57 Z2952 57),(R (R Z7376 u104 104) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,Z5812,Z1141,Z1141⟩,⟨Z2163,(R Z6968 u85 85),Z2163,Z2163⟩,⟨(R Z3285 u48 48),(R (R Z7655 u24 24) u111 111),(R Z3285 u48 48),(R Z3285 u48 48)⟩⟩,⟨⟨(R Z323 u8 8),Z4476,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1382 91),(R Z6291 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2588 u116 116),(R (R Z7110 u24 24) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3521,(R (R (R (R Z7808 u52 52) u104 104) u111 111) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z640,Z4680,Z640,Z640⟩,⟨Z1533,(R Z6718 u85 85),Z1533,Z1533⟩,⟨Z2830,(R (R Z7253 u52 52) u116 116),Z2830,Z2830⟩,Z3776⟩,⟨⟨Z933,(R Z5153 u78 78),Z933,Z933⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6842 u110 110),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7503 u24 24),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4346,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1194,(R Z5980 u85 85),Z1194,Z1194⟩,⟨(R u108 Z2263 108),(R Z6996 u111 111),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3352,(R (R (R Z7683 u24 24) u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z429,(R Z4530 u96 96),Z429,Z429⟩,⟨(R u27 Z1401 27),(R (R Z6471 u24 24) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2710 37),(R Z7137 u104 104),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3591,(R (R (R Z7850 u52 52) u116 116) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z689,Z4717,Z689,Z689⟩,⟨(R u27 Z1570 27),Z6748,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2873,(R (R Z7287 u52 52) u116 116),Z2873,Z2873⟩,Z3824⟩,⟨⟨Z989,(R Z5432 u96 96),Z989,Z989⟩,⟨(R u101 Z1898 101),(R Z6875 u111 111),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z3111 57),Z7537,(R u57 Z3111 57),(R u57 Z3111 57)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6086 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z7028 u111 111),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3403,(R (R Z7737 u52 52) u116 116),Z3403,Z3403⟩⟩,⟨⟨Z475,Z4566,Z475,Z475⟩,⟨Z1483,(R (R Z6556 u52 52) u116 116),Z1483,Z1483⟩,⟨Z2760,Z7178,Z2760,Z2760⟩,Z3641⟩,⟨⟨(R u65 Z859 65),(R (R Z4980 u76 76) u96 96),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z6770,Z1712,Z1712⟩,⟨(R u121 Z2932 121),(R (R (R Z7339 u24 24) u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩,⟨⟨(R Z1041 u116 116),Z5505,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1972 37),(R Z6905 u24 24),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3173,(R (R (R Z7573 u24 24) u85 85) u111 111),Z3173,Z3173⟩,(R (R Z4210 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4262,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1112,(R Z5721 u96 96),Z1112,Z1112⟩,⟨Z2112,(R Z6947 u24 24),Z2112,Z2112⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R (R (R Z7629 u52 52) u85 85) u116 116) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4448,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1353,(R Z6188 u24 24),Z1353,Z1353⟩,⟨Z2560,(R (R Z7064 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3465,(R (R (R Z7783 u52 52) u110 110) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z567,Z4614,Z567,Z567⟩,⟨Z1513,(R (R Z6690 u52 52) u116 116),Z1513,Z1513⟩,⟨Z2801,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2801,Z2801⟩,Z3722⟩,⟨⟨Z920,(R Z5121 u78 78),Z920,Z920⟩,⟨Z1814,(R (R Z6817 u85 85) u128 128),Z1814,Z1814⟩,⟨(R u57 Z2956 57),(R (R Z7391 u111 111) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4310,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5834,Z1148,Z1148⟩,⟨(R Z2194 u44 44),(R (R Z6974 u24 24) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3319,(R (R (R Z7662 u24 24) u104 104) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u72 Z382 72),Z4500,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1387 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2616 u52 52),(R Z7115 u24 24),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3542,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3542,Z3542⟩⟩,⟨⟨Z663,Z4688,Z663,Z663⟩,⟨(R Z1548 u96 96),(R Z6726 u111 111),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2841,(R (R Z7261 u52 52) u116 116),Z2841,Z2841⟩,Z3786⟩,⟨⟨(R u27 Z938 27),(R Z5179 u78 78),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1883 37),(R Z6855 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7508 u24 24) u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4124 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4358,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u85 85),(R (R Z6014 u52 52) u116 116),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7005 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3373,(R Z7696 u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z443 65),(R Z4538 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),(R (R (R Z6478 u24 24) u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2720 37),(R (R Z7151 u104 104) u128 128),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3603⟩,⟨⟨(R Z695 u16 16),Z4724,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6753,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7308 u24 24),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3839⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z5445,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1903 101),Z6881,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z3132 121),(R (R (R Z7553 u52 52) u110 110) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4406,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6100 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2401,(R (R Z7032 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3433,(R Z7746 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z484,Z4576,Z484,Z484⟩,⟨Z1496,(R (R Z6588 u52 52) u116 116),Z1496,Z1496⟩,⟨Z2771,(R (R Z7184 u52 52) u116 116),Z2771,Z2771⟩,Z3661⟩,⟨⟨Z884,(R (R Z5060 u78 78) u79 79),Z884,Z884⟩,⟨(R Z1734 u38 38),Z6776,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2939 121),(R Z7347 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3891⟩,⟨⟨Z1049,(R Z5538 u96 96),Z1049,Z1049⟩,⟨(R u101 Z1997 101),(R Z6909 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z3180,(R Z7585 u85 85),Z3180,Z3180⟩,(R Z4218 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4276,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,(R Z5747 u96 96),Z1133,Z1133⟩,⟨Z2135,Z6957,Z2135,Z2135⟩,⟨Z3268,(R (R Z7644 u24 24) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4458,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1357,(R (R Z6218 u52 52) u116 116),Z1357,Z1357⟩,⟨(R Z2567 u52 52),Z7085,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3508,(R (R Z7791 u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R Z589 u44 44),Z4626,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1517,(R (R Z6696 u52 52) u116 116),Z1517,Z1517⟩,⟨Z2805,(R (R Z7233 u24 24) u111 111),Z2805,Z2805⟩,Z3745⟩,⟨⟨Z925,(R (R Z5127 u78 78) u96 96),Z925,Z925⟩,⟨Z1819,(R (R Z6823 u24 24) u110 110),Z1819,Z1819⟩,⟨(R u121 Z2976 121),(R Z7396 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z5872,Z1167,Z1167⟩,⟨(R Z2222 u111 111),(R Z6979 u24 24),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3327,(R (R (R Z7673 u24 24) u110 110) u111 111),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4508,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1391 91),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2642 u116 116),(R (R Z7124 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3568,(R (R Z7835 u110 110) u111 111),Z3568,Z3568⟩⟩,⟨⟨(R Z670 u79 79),Z4698,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1553,(R Z6730 u128 128),Z1553,Z1553⟩,⟨Z2855,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2855,Z2855⟩,Z3809⟩,⟨⟨(R u27 Z954 27),(R Z5190 u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),(R Z6860 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z3052,(R (R Z7518 u52 52) u116 116),Z3052,Z3052⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4366,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1234,Z6030,Z1234,Z1234⟩,⟨(R u37 Z2291 37),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3380,(R Z7720 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z459,(R Z4546 u96 96),Z459,Z459⟩,⟨Z1447,(R Z6487 u24 24),Z1447,Z1447⟩,⟨(R u101 Z2734 101),(R Z7165 u111 111),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩,⟨⟨Z742,Z4732,Z742,Z742⟩,⟨(R Z1629 u16 16),(R Z6759 u111 111),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u57 Z2915 57),(R (R Z7320 u24 24) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3860⟩,⟨⟨Z1018,(R Z5461 u96 96),Z1018,Z1018⟩,⟨(R u101 Z1941 101),(R Z6888 u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z3142 121),(R (R Z7562 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4414,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1307,Z6126,Z1307,Z1307⟩,⟨(R u57 Z2497 57),Z7039,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3439,(R (R Z7758 u110 110) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4584,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1501,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1501,Z1501⟩,⟨Z2784,Z7204,Z2784,Z2784⟩,Z3668⟩,⟨⟨Z896,(R Z5084 u78 78),Z896,Z896⟩,⟨Z1760,(R Z6798 u104 104),Z1760,Z1760⟩,⟨(R u121 Z2943 121),(R Z7354 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z1060,Z5594,Z1060,Z1060⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z6915,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R (R Z7601 u52 52) u85 85) u116 116),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,(R Z4232 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25069 ok25069)
