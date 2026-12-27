import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 6493947549655459119124) (lf 57349)) (node (lf 55528894308389) (lf 1008901983371526190) (lf 891809489148756016) (lf 55528894308389)) (node (lf 138001528627387) (lf 9371810775139363586092) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010313305) (lf 846751500762988552) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 6198790635083801870468) (lf 3375385) (lf 6936696432321592819738) (lf 6198790635083801870468)) (node (lf 1342104577880981547) (lf 783713206245113886) (lf 14764703832) (lf 1342104577880981547)) (node (lf 17114325167) (lf 9150548940839411433544) (lf 17114325167) (lf 17114325167)) (node (lf 139104127639781) (lf 9127526408) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838675991) (lf 3359063) (lf 6494019613846566944800) (lf 5838675991)) (node (lf 34637770743823) (lf 1080969473349779520) (lf 34637770743823) (lf 34637770743823)) (node (lf 1925259) (lf 98417296834574) (lf 1925259) (lf 1925259)) (node (lf 2007267) (lf 9445498654650347634700) (lf 2007267) (lf 2007267))) (node (node (lf 14832607381) (lf 117657408987222) (lf 990882084149723172) (lf 14832607381)) (node (lf 93089501971846011145191444) (lf 9371846792941266337816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526426882073) (lf 1153019922307088426) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114816699) (lf 891800691847462926) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 141304358904001) (lf 8117306064141126238228) (lf 1335443)) (node (lf 125906229502117) (lf 1035933476740448320) (lf 8781641067768174051376) (lf 125906229502117)) (node (lf 68723570860077) (lf 9372062976718496792620) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821409) (lf 8707529810309797806088) (lf 17248821409) (lf 17248821409))) (node (node (lf 148437157003279) (lf 3326241) (lf 93468823470106) (lf 148437157003279)) (node (lf 59926672416811) (lf 954855489643642920) (lf 129757136912476) (lf 59926672416811)) (node (lf 106115691421873) (lf 9372026971011221946454) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438291503) (lf 9445795890026731372552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84628054144109948558278664) (lf 3318163) (lf 8117414157129253093408) (lf 84628054144109948558278664)) (node (lf 62125695688749) (lf 1135024763506229334) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079625) (lf 140754065293326) (lf 16175079625) (lf 16175079625)) (node (lf 8121131109) (lf 8191246158425383026700) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326807) (lf 1008889888743620632) (lf 140748495257636) (lf 122606352326807)) (node (lf 516119) (lf 7895981169550786134046) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 999907980940656710) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 1071946878649925646) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 9482761497348356702400) (lf 9445525680646158417940) (lf 11074183301)) (node (lf 11745435815) (lf 1117010364661170262) (lf 999902477678215228) (lf 11745435815)) (node (lf 139100906021037) (lf 8264979113515059462196) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676901) (lf 8117306057544056471560) (lf 15906676901) (lf 15906676901))) (node (node (lf 1812127763) (lf 3178801) (lf 8191246166121964421146) (lf 1812127763)) (node (lf 59927477723149) (lf 1144008873016803372) (lf 59927477723149) (lf 59927477723149)) (node (lf 15369674953) (lf 806237800914829320) (lf 15369674953) (lf 15369674953)) (node (lf 9372026984762365821102) (lf 6493947545257412608012) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 828750302635262088) (lf 3457393) (lf 122056528871456) (lf 828750302635262088)) (node (lf 132503030849709) (lf 1144050654458658936) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380739747986) (lf 1112482577186635808) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443547829) (lf 8707863078881247084556) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225560) (lf 1026907585788018718) (lf 8781496949281563050026) (lf 10625756967207516225560)) (node (lf 2023575) (lf 9297969753449839362088) (lf 2023575) (lf 2023575)) (node (lf 15101305045) (lf 140754065293400) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186634747966) (lf 1062946276330831886) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 891803995751907463) (lf 3195149) (lf 8191345242015231868948) (lf 891803995751907463)) (node (lf 97318121824393) (lf 774702708455473176) (lf 1153030364848652358) (lf 97318121824393)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 15906726059) (lf 8707655911099364409352) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876947) (lf 3522875) (lf 8707863086577828479002) (lf 10268876947)) (node (lf 130304007577741) (lf 1080962876280012852) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575865450695) (lf 1112479277309526028) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 141303419347121) (lf 7305649320498383061004) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684894363) (lf 3383707) (lf 7305703376888051138596) (lf 12684894363)) (node (lf 7084346957107568115856) (lf 6862963498122637312024) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 118211661586583) (lf 12013830180) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259286072) (lf 9932275726) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 106113677861009) (lf 864785695783780396) (lf 8781641064469639168042) (lf 106113677861009)) (node (lf 16711622837) (lf 9297942734051098345516) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 5460866824533992112136) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881518900173848766) (lf 130849266401294) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 286727) (lf 70926621089857) (lf 8707556838504631844884) (lf 286727)) (node (lf 88255274414894044227608580) (lf 1144009972192886830) (lf 8707755012281399296048) (lf 88255274414894044227608580)) (node (lf 138001528610971) (lf 9150485875051465343020) (lf 138001528610971) (lf 138001528610971)) (node (lf 106390194929471084095537184) (lf 1071931485486956552) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 7379454317793767399558) (lf 3490073) (lf 8707583863400931000346) (lf 7379454317793767399558)) (node (lf 102816082665643) (lf 900806796556959774) (lf 14898937944) (lf 102816082665643)) (node (lf 35738356162593) (lf 9298167929425630068808) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507057823917) (lf 8191345235418162102280) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429659287) (lf 3178841) (lf 93469226123296) (lf 14429659287)) (node (lf 105015240155307) (lf 963880281084444744) (lf 105015240155307) (lf 105015240155307)) (node (lf 892941) (lf 5905997838) (lf 892941) (lf 892941)) (node (lf 2023651) (lf 8191147079233580695564) (lf 2023651) (lf 2023651))) (node (node (lf 990895282853200020) (lf 136349106659448) (lf 1071946878650351652) (lf 990895282853200020)) (node (lf 103916265447589) (lf 8265105198911463276568) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865737) (lf 1153018270220443696) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 10737680398) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 141304224686305) (lf 765693306419363860) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1144019867797536832) (lf 8781650074967428808752) (lf 8412526040113757855906)) (node (lf 68723570810925) (lf 8265006131814288850990) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 693629115311538184) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3309861) (lf 792718202718519322) (lf 9731940489)) (node (lf 33538124898317) (lf 1116985076229275688) (lf 9445795936206219739228) (lf 33538124898317)) (node (lf 106115557105825) (lf 9298240000213807661152) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192090799) (lf 1152998479010840588) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84628054252200188107194376) (lf 3490145) (lf 108862389141536) (lf 84628054252200188107194376)) (node (lf 35737416605737) (lf 1080987065535823968) (lf 35737416605737) (lf 35737416605737)) (node (lf 131956429406408) (lf 990890334245060628) (lf 131956429406408) (lf 131956429406408)) (node (lf 8389566549) (lf 9445624755439914237964) (lf 8389566549) (lf 8389566549))) (node (node (lf 855771900802187414) (lf 1134990678310223896) (lf 7305703380186586021930) (lf 855771900802187414)) (node (lf 1564857) (lf 8855220868584682405918) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 1112519963132674118) (lf 16846119067) (lf 16846119067)) (node (lf 139104664527069) (lf 93464394285070) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 8781496937186935144468) (lf 1006706695)) (node (lf 15503515811) (lf 1117015862219309152) (lf 1153024867290513468) (lf 15503515811)) (node (lf 139101174472885) (lf 9371846808334429126708) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400242012121219110) (lf 6936741458422261956616) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14161191059) (lf 3309873) (lf 990876586591584282) (lf 14161191059)) (node (lf 130304007577771) (lf 900815592649981998) (lf 130304007577771) (lf 130304007577771)) (node (lf 14228717700) (lf 1112510063367127048) (lf 14228717700) (lf 14228717700)) (node (lf 70926084202605) (lf 8191048000041778364428) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 155033153003538) (lf 3375481) (lf 130852622024736) (lf 155033153003538)) (node (lf 106114751783057) (lf 6641539518842936737816) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 135800424169504) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 130851279847436) (lf 974951) (lf 974951))) (node (node (lf 10805829785) (lf 1144001176099864606) (lf 8707755008982864412714) (lf 10805829785)) (node (lf 3825639465) (lf 9371846801737359360040) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1071977669606621276) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 103359999082510) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9740061028098481635332) (lf 3162383) (lf 9445723839029763080212) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 864774701003046936) (lf 8781641079862801956934) (lf 101716705222793)) (node (lf 8523341883) (lf 8855446067257749012544) (lf 8523341883) (lf 8523341883)) (node (lf 15772442795) (lf 846751502642413576) (lf 15772442795) (lf 15772442795))) (node (node (lf 14295408787) (lf 3350935) (lf 130852219371546) (lf 14295408787)) (node (lf 130304812884109) (lf 864793392700719162) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575865442438) (lf 1112497969007476748) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 974965) (lf 90169349013516) (lf 974965) (lf 974965))) (node (node (lf 14832328853) (lf 3539327) (lf 96768029491236) (lf 14832328853)) (node (lf 8855301943827497287824) (lf 8264916047727113371672) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108003719927611542) (lf 1153019921904435236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708437688) (lf 792718200033984526) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1335331) (lf 1008900883859898412) (lf 8781650071668893925418) (lf 1335331)) (node (lf 12416524441) (lf 9297969755648862617644) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 6272523563778688778248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841393) (lf 1062970465587003406) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1138821) (lf 141304359002361) (lf 7305631310497920057364) (lf 1138821)) (node (lf 125905692565667) (lf 1080966174479351866) (lf 999895880608448560) (lf 125905692565667)) (node (lf 9224218816401005428890) (lf 8265105209906579554348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490653) (lf 6272559592575707807752) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1400971) (lf 3244315) (lf 90170288537626) (lf 1400971)) (node (lf 8633859947400709554314) (lf 1080950781652107294) (lf 15972810840) (lf 8633859947400709554314)) (node (lf 70922862534689) (lf 9372062992111659581512) (lf 70922862534689) (lf 70922862534689)) (node (lf 1080994218402152620) (lf 9445723832432693313544) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14429708439) (lf 3195229) (lf 792721501253402656) (lf 14429708439)) (node (lf 855780697969082534) (lf 1117002668415320136) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14966972615) (lf 120958292295694) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 7305757406889440149516) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 756688309610414104) (lf 8707854084876131860516) (lf 1302559)) (node (lf 134702859460757) (lf 8855446045267516456984) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287234073) (lf 103359999082547) (lf 53332287234073) (lf 53332287234073)) (node (lf 68726792364093) (lf 765702099425329166) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483200005) (lf 141303956250817) (lf 9445498659048394145812) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 1117002668079775816) (lf 140749300564016) (lf 8412526040113757855876)) (node (lf 11658900736126696718380) (lf 7896107279136445759534) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1053968771944571042) (lf 8707556831907562078216) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 97317584773257) (lf 3457321) (lf 8707655920994969059354) (lf 97317584773257)) (node (lf 26941055082509) (lf 810742500590780460) (lf 140752387571806) (lf 26941055082509)) (node (lf 141300197695649) (lf 9372081019704308629600) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203907735727) (lf 7305577262904345001996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954912905) (lf 3424615) (lf 10738139168) (lf 88520954912905)) (node (lf 11215908654132681343016) (lf 1117018061578109028) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131956429357200) (lf 1153019920830693396) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980582645) (lf 1062926485121859596) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552459926) (lf 783713205909569566) (lf 96768432144426) (lf 999903581552459926)) (node (lf 1564851) (lf 7896107270340352737310) (lf 1564851) (lf 1564851)) (node (lf 1567320846489067604) (lf 1466456) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 9445872513900345131196) (lf 1071950177184858126) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 8707754996888236507156) (lf 1543626759)) (node (lf 1384489) (lf 1117024658312331376) (lf 129754989428796) (lf 1384489)) (node (lf 12685058221) (lf 8265006138411358617658) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365720846534) (lf 8191120055436793167880) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 1071941381092212762) (lf 7748434236364146507923)) (node (lf 103915460059277) (lf 1080959577745129518) (lf 103915460059277) (lf 103915460059277)) (node (lf 1630279) (lf 1071955126732570632) (lf 1630279) (lf 1630279)) (node (lf 1657395039200722992) (lf 9445426597056309575692) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10671579283) (lf 3473785) (lf 6936741473815424745508) (lf 10671579283)) (node (lf 132503030833321) (lf 7895918115857467949080) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 1112518861070893088) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 9445804899425009385484) (lf 2023655) (lf 2023655))) (node (node (lf 88521357598865) (lf 864783496760524840) (lf 999892582073565226) (lf 88521357598865)) (node (lf 4362543129) (lf 8265105207707556298792) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 1112518865231642718) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 999907975236206606) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92918464454791) (lf 3293455) (lf 9445732846229017837588) (lf 92918464454791)) (node (lf 828755251310133384) (lf 1008889889079164952) (lf 8781650087062056714310) (lf 828755251310133384)) (node (lf 12953575611) (lf 9150666030031676768320) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 891787498916200456) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14295441557) (lf 3506497) (lf 9445804907121590779930) (lf 14295441557)) (node (lf 8707709976289488486540) (lf 1116994971833925690) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512009) (lf 1112511163147206668) (lf 13490512009) (lf 13490512009)) (node (lf 974931) (lf 6936741460621285212172) (lf 974931) (lf 974931))) (node (node (lf 10805747853) (lf 92368641548328) (lf 846766895805202468) (lf 10805747853)) (node (lf 417827) (lf 8264925054926368129048) (lf 417827) (lf 417827)) (node (lf 48934106603593) (lf 98417699913770) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615675) (lf 10334978062) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476967587) (lf 1135001673426501676) (lf 140748897910826) (lf 11476967587)) (node (lf 1531963) (lf 9297996777246626889772) (lf 1531963) (lf 1531963)) (node (lf 9371950412022486253726) (lf 630578720528236552) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808609) (lf 1062971565098647566) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1204359) (lf 141304358969585) (lf 8707583860102396117012) (lf 1204359)) (node (lf 125905692598437) (lf 954868683447631936) (lf 1153018270220746800) (lf 125905692598437)) (node (lf 35738222026797) (lf 9371954890327439704108) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 666607517547266056) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 774698310208405636) (lf 3178785) (lf 7305676349792728727578) (lf 774698310208405636)) (node (lf 1417261) (lf 783718703803252776) (lf 122060555403356) (lf 1417261)) (node (lf 96718788228421268288241696) (lf 9150593983432754987092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 3162463) (lf 8707655924293503942688) (lf 18143619751945)) (node (lf 1071961176664260774) (lf 1135023663994601556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174932169) (lf 2023438) (lf 16174932169) (lf 16174932169)) (node (lf 1728691) (lf 8707709956493916209164) (lf 1728691) (lf 1728691))) (node (node (lf 17044242358287) (lf 864774700667502616) (lf 8707863092075386617892) (lf 17044242358287)) (node (lf 9002839869819446395028) (lf 7084306415907579953182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 990895284127760444) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 990882084149297166) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1122437) (lf 9482770506747171700928) (lf 8191147083631627206676) (lf 1122437)) (node (lf 6912548903) (lf 1117009265149542484) (lf 8117459208518689669180) (lf 6912548903)) (node (lf 103916399665325) (lf 8265105211006091182126) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681061) (lf 8707583853505326350344) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 792721505079361672) (lf 3244331) (lf 103364428267546) (lf 792721505079361672)) (node (lf 59926672416781) (lf 963864887921655852) (lf 130857722298476) (lf 59926672416781)) (node (lf 9445602264933595545760) (lf 9372081032898448162936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203773452463) (lf 8707529812508821061644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 720660063086346376) (lf 3285391) (lf 8191345248612301635616) (lf 720660063086346376)) (node (lf 11216124835161333661736) (lf 1117024658647875696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295916691) (lf 135800021516314) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 8707854071681992327180) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293663) (lf 900806796221415454) (lf 846770194340085802) (lf 53330676293663)) (node (lf 1564823) (lf 9150548917749667250206) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 130849266401331) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872510601273245884) (lf 96762929217550) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 9932832788) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 1144050654123114616) (lf 999907975236354118) (lf 10920724715757726105608)) (node (lf 9298023808194401697964) (lf 9298167921729048674362) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182981044251920580612) (lf 3522871) (lf 8707854079378573721626) (lf 10182981044251920580612)) (node (lf 97318390243469) (lf 837768496401563700) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 1112470481216372748) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248952559) (lf 8707583855704349605900) (lf 17248952559) (lf 17248952559))) (node (node (lf 14698373275) (lf 3219847) (lf 93469494558756) (lf 14698373275)) (node (lf 106114751733905) (lf 6346436649659320827928) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038939215151126) (lf 98417297260580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515480) (lf 891794094777597966) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 15100813465) (lf 1116985075893731368) (lf 1153014971685863466) (lf 15100813465)) (node (lf 8120639513) (lf 7084333445201925619756) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 15973376110) (lf 123710025195735) (lf 123710025195735)) (node (lf 140203773386943) (lf 120952453791758) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92919001391241) (lf 3227925) (lf 8781713109969049321492) (lf 92919001391241)) (node (lf 32438747504683) (lf 1134990678645768216) (lf 8781713137456840015942) (lf 32438747504683)) (node (lf 12819325103) (lf 9372062987713613070400) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314358828) (lf 8781541966586139164680) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14295670933) (lf 3227975) (lf 738678305724858400) (lf 14295670933)) (node (lf 26941189349391) (lf 954868683783176256) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925327) (lf 1071955127001006092) (lf 1925327) (lf 1925327)) (node (lf 679987) (lf 8191120057635816423436) (lf 679987) (lf 679987))) (node (node (lf 14832377997) (lf 102264246198330) (lf 8117459195324550135844) (lf 14832377997)) (node (lf 1466531) (lf 8265042148516679974936) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 1062947929759514666) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 738678302235164686) (lf 16980599003) (lf 16980599003))) (node (node (lf 8338730055520019054755) (lf 864786795295408174) (lf 8191201142220318539824) (lf 8338730055520019054755)) (node (lf 67623924883483) (lf 8265006130714777223212) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332690051105) (lf 8781280757807751200776) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 15972810766) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 693635712381304852) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1080959577409585198) (lf 8117459201921619902512) (lf 88253503491431971867082756)) (node (lf 103916399583387) (lf 7896107278036934131756) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800609) (lf 74772696383496) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7379382255801213173892) (lf 3408153) (lf 720660608680460314) (lf 7379382255801213173892)) (node (lf 1342104577746755618) (lf 810734804009386014) (lf 1062970465587003480) (lf 1342104577746755618)) (node (lf 17114325151) (lf 9371909869724328706120) (lf 17114325151) (lf 17114325151)) (node (lf 130307900350637) (lf 1062924286098604040) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268893331) (lf 3408215) (lf 6936741471616401489952) (lf 10268893331)) (node (lf 61026049810447) (lf 1116998270368809024) (lf 61026049810447) (lf 61026049810447)) (node (lf 128657491869834) (lf 98417699536910) (lf 128657491869834) (lf 128657491869834)) (node (lf 2007251) (lf 7305703363693911605260) (lf 2007251) (lf 2007251))) (node (node (lf 14832607373) (lf 123154967126112) (lf 999889283538681892) (lf 14832607373)) (node (lf 93091568025198314593337380) (lf 7896161310237346398232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 135801497911344) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250171) (lf 87966836064270) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 729663413244969092) (lf 141304358772929) (lf 90169885884436) (lf 729663413244969092)) (node (lf 125905692565637) (lf 1080969473014235200) (lf 9445723854422925869104) (lf 125905692565637)) (node (lf 35738221977645) (lf 9372080991117006307372) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564941984) (lf 8781316786604770230280) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1215997190170861574) (lf 3195173) (lf 8707628899397204787226) (lf 1215997190170861574)) (node (lf 33538124898341) (lf 963862688898400296) (lf 130856648556636) (lf 33538124898341)) (node (lf 106115691323553) (lf 9372062999808240975958) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648386740367253550) (lf 76971719639052) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84628054252200188107210772) (lf 3342687) (lf 8191201133424225517600) (lf 84628054252200188107210772)) (node (lf 35737416622121) (lf 1144031962760986710) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101141137) (lf 806237801720135700) (lf 15101141137) (lf 15101141137)) (node (lf 8121131093) (lf 108861046964236) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365609119) (lf 1026904287253135384) (lf 8781713118765142343716) (lf 122608365609119)) (node (lf 319511) (lf 8264916051025648255006) (lf 319511) (lf 319511)) (node (lf 16846151899) (lf 1112511167039520838) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 792726996127137806) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1220741) (lf 3162371) (lf 7305757411287486660628) (lf 1220741)) (node (lf 11342766215) (lf 1135024763170685014) (lf 12617187388) (lf 11342766215)) (node (lf 16980091067) (lf 9297996781644673400884) (lf 16980091067) (lf 16980091067)) (node (lf 16443547813) (lf 8191093033839028895752) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570256915) (lf 3211569) (lf 108861986488346) (lf 5570256915)) (node (lf 97318390292645) (lf 810743600102408238) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295834757) (lf 98415418212360) (lf 14295834757) (lf 14295834757)) (node (lf 9372026984762097385646) (lf 7305604284502109274124) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 3482023) (lf 8707863089876363362336) (lf 1269787)) (node (lf 106114751783081) (lf 1144052853481914492) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 1112485875721568288) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 8781650055176219508748) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089473536073758) (lf 1080950781316562974) (lf 891806190613872682) (lf 1297089473536073758)) (node (lf 9076653869361316282518) (lf 7084387486198430908456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980386013) (lf 14765416540) (lf 16980386013) (lf 16980386013)) (node (lf 115457138711704186634616894) (lf 1071953475719790606) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3244301) (lf 120956211920916) (lf 1122313)) (node (lf 101716705222821) (lf 783709907710230552) (lf 8191345269503022563398) (lf 101716705222821)) (node (lf 8523358271) (lf 8265105220901695832128) (lf 8523358271) (lf 8523358271)) (node (lf 16040943843) (lf 8781442887394336833544) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190675) (lf 3178813) (lf 8781650062872800903194) (lf 99516071190675)) (node (lf 103915460010125) (lf 1116991673299042356) (lf 103915460010125) (lf 103915460010125)) (node (lf 963883583378350214) (lf 806237801183264780) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175177905) (lf 738667310608580620) (lf 16175177905) (lf 16175177905))) (node (node (lf 14832378011) (lf 3408255) (lf 792723700276658212) (lf 14832378011)) (node (lf 8855301943827497320616) (lf 7084324427007554584600) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 11006828580) (lf 122609976533143) (lf 122609976533143)) (node (lf 140754200477940) (lf 1062930883167813646) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 123708011454617) (lf 900814492802809900) (lf 9445723851124390985770) (lf 123708011454617)) (node (lf 12953526441) (lf 6862999537914772619308) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 5682227753418909384712) (lf 140202833862815) (lf 140202833862815)) (node (lf 9408965512754617893054) (lf 140746079010830) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286739) (lf 70926620958785) (lf 8781343814799604269076) (lf 286739)) (node (lf 95119098552483) (lf 1008905281906409524) (lf 8781541988576371720240) (lf 95119098552483)) (node (lf 7010609527555859234970) (lf 9371846803936382615596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450662432) (lf 1152996279987585032) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 7379454317793767399556) (lf 3522841) (lf 9445453626350655242266) (lf 7379454317793767399556)) (node (lf 129204361732267) (lf 954849992085504030) (lf 1062971565098647640) (lf 129204361732267)) (node (lf 35738221944865) (lf 9371954905720602493000) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091565) (lf 120955406614536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 3227993) (lf 8707628902695739670560) (lf 10671546515)) (node (lf 131403519221931) (lf 1008916277358231624) (lf 131403519221931) (lf 131403519221931)) (node (lf 1695943) (lf 12013207566) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 96766418878476) (lf 2023635) (lf 2023635))) (node (node (lf 990895282853200012) (lf 138548129915004) (lf 1153011673150980132) (lf 990895282853200012)) (node (lf 101716973625493) (lf 8855401009271242670104) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972287513) (lf 1153019922709741616) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889492573) (lf 1062937480237678606) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483101701) (lf 141304224686273) (lf 93468420816916) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 954873081494143048) (lf 9445732861622180626480) (lf 8412490009117514285188)) (node (lf 11658630518499585720364) (lf 8855301942174068244526) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15369789603) (lf 8117261021547782684680) (lf 15369789603) (lf 15369789603))) (node (node (lf 97317584773261) (lf 3375401) (lf 8117360110635189665818) (lf 97317584773261)) (node (lf 59927477723179) (lf 1134999474738790440) (lf 9445804943405474496604) (lf 59927477723179)) (node (lf 141300197728417) (lf 9372026976508780085344) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203907735783) (lf 5682263784414951669772) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929301) (lf 3514795) (lf 8707755003485306273824) (lf 88520954929301)) (node (lf 62125695672361) (lf 1117015862554853472) (lf 62125695672361) (lf 62125695672361)) (node (lf 123159128375440) (lf 12013699092) (lf 123159128375440) (lf 123159128375440)) (node (lf 8389566517) (lf 990868890010189836) (lf 8389566517) (lf 8389566517))) (node (node (lf 999887088878043286) (lf 1143997877564981272) (lf 792726998811541546) (lf 999887088878043286)) (node (lf 1515687) (lf 9371729702649489375262) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 122052099637299) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 990885382684229646) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 8117459186528457113620) (lf 1543577607)) (node (lf 11745419399) (lf 1135030260728823904) (lf 120958896275516) (lf 11745419399)) (node (lf 12953559213) (lf 8265105214304626065460) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012120989734) (lf 7305676339897124077576) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 10403111059) (lf 3391797) (lf 999883785980543002) (lf 10403111059)) (node (lf 103915460059301) (lf 963865987433283630) (lf 103915460059301) (lf 103915460059301)) (node (lf 15302459524) (lf 12013600776) (lf 15302459524) (lf 15302459524)) (node (lf 62129856946225) (lf 84671790792716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 155035032076315) (lf 3408249) (lf 140748226822176) (lf 155035032076315)) (node (lf 132504104607919) (lf 7084261376612771282968) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916693) (lf 12013797408) (lf 14295916693) (lf 14295916693)) (node (lf 974935) (lf 140746884644876) (lf 974935) (lf 974935))) (node (node (lf 10805829777) (lf 774711504212951080) (lf 8781541985277836836906) (lf 10805829777)) (node (lf 3825639449) (lf 7896161319033439420456) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 1112519964609069148) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 990895278289027086) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740205143286557491204) (lf 3211535) (lf 122055723565076) (lf 9740205143286557491204)) (node (lf 6789194545579406164104) (lf 900803498022076440) (lf 9445723866517553774662) (lf 6789194545579406164104)) (node (lf 4228243487) (lf 9150593972437638709312) (lf 4228243487) (lf 4228243487)) (node (lf 16846250155) (lf 8117414143935113560072) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136283283) (lf 3375425) (lf 140747824168986) (lf 117110136283283)) (node (lf 6936768500368374268044) (lf 1026922979286351930) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 98415686647820) (lf 1646665) (lf 1646665)) (node (lf 1007733) (lf 8707601870102859120652) (lf 1007733) (lf 1007733))) (node (node (lf 12684845197) (lf 3178881) (lf 8707655926492527198244) (lf 12684845197)) (node (lf 8855301943827363070096) (lf 8855211858086892765208) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1108007568553853078) (lf 806241101731463210) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477880) (lf 891797393312530446) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2885984291) (lf 1035922481624170540) (lf 9445732858323645743146) (lf 2885984291)) (node (lf 16711622825) (lf 7084387488397454164012) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 6493884492663606050824) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 1071977664975962126) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 720657310145576980) (lf 1204357)) (node (lf 125906229436579) (lf 1116994971498381370) (lf 11811881008) (lf 125906229436579)) (node (lf 9224227823600260169882) (lf 8855446056262632734764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212065) (lf 6493920521460625080328) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1155085) (lf 3277083) (lf 8707601877799440515098) (lf 1155085)) (node (lf 8633913991695816810634) (lf 1116979578671136798) (lf 17180917848) (lf 8633913991695816810634)) (node (lf 70922862469153) (lf 9372081006510169096264) (lf 70922862469153) (lf 70922862469153)) (node (lf 1135039063399415980) (lf 122054918258696) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14429642887) (lf 3244381) (lf 8117360113933724549152) (lf 14429642887)) (node (lf 1071953480082866342) (lf 1135017066924834888) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16040714439) (lf 122057803939854) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 846753701665669132) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 774702708119928856) (lf 8781641061171104284708) (lf 18144022454287)) (node (lf 6936804533563976614036) (lf 9150593950447406153752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769369) (lf 103366106218556) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672658419772) (lf 792723697592205326) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 141303956119745) (lf 7305703368091958116372) (lf 9463472261)) (node (lf 1368103) (lf 1135017066589290568) (lf 9445795912016963928112) (lf 1368103)) (node (lf 106115557187765) (lf 8265042160611307880494) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8781343808202534502408) (lf 1876069) (lf 1876069))) (node (node (lf 10805715081) (lf 3522857) (lf 9445525683944693301274) (lf 10805715081)) (node (lf 59926672416805) (lf 837764098355052588) (lf 8781713150650979549278) (lf 59926672416805)) (node (lf 141300197630113) (lf 9298276037806919712880) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203773485287) (lf 666609716570521612) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 101715094446217) (lf 3195245) (lf 1062937480238137376) (lf 101715094446217)) (node (lf 91882494649641645491191848) (lf 1135032460087623780) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839167571) (lf 806234503587856410) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 1152998479011446796) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 810734803673841694) (lf 8707655929791062081578) (lf 1318945)) (node (lf 1466535) (lf 9371846796239801221150) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 2023512) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345000124) (lf 1153014971685486606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 8781541973183208931348) (lf 2617368583)) (node (lf 26940786663433) (lf 1135039056821846128) (lf 130854501072956) (lf 26940786663433)) (node (lf 139100905971885) (lf 9298023806540972556346) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846502) (lf 93467615510536) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1220629) (lf 3408183) (lf 1153006175592841242) (lf 1220629)) (node (lf 130304812884139) (lf 1116988374764159022) (lf 130304812884139) (lf 130304812884139)) (node (lf 56630687899719) (lf 1112519958971924488) (lf 56630687899719) (lf 56630687899719)) (node (lf 141303419363565) (lf 6493974566855176880140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550660251) (lf 3506553) (lf 765702102512386084) (lf 12550660251)) (node (lf 106114751766673) (lf 8264852997332330070040) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364884) (lf 1153057305031344160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023639) (lf 720657306387382286) (lf 2023639) (lf 2023639))) (node (node (lf 106113677910161) (lf 900812293779554344) (lf 11409227818) (lf 106113677910161)) (node (lf 8120705081) (lf 9150548923247225389096) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255452758) (lf 1112519964743286878) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304358756543) (lf 13288128526) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110512261111943) (lf 3326223) (lf 129752305074196) (lf 110512261111943)) (node (lf 828759099802173576) (lf 1026904287588679704) (lf 129755660517446) (lf 828759099802173576)) (node (lf 12953575599) (lf 9298239982621621616704) (lf 12953575599) (lf 12953575599)) (node (lf 62129722662957) (lf 8117459179931387346952) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190661) (lf 3522881) (lf 6272631663363885400096) (lf 99516071190661)) (node (lf 8707709974640019669132) (lf 1135009370343440442) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 12013633548) (lf 13490512009) (lf 13490512009)) (node (lf 1007699) (lf 7305676342096147333132) (lf 1007699) (lf 1007699))) (node (node (lf 12684894357) (lf 94567664803884) (lf 103365099356196) (lf 12684894357)) (node (lf 417811) (lf 8264952076524132401176) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 93466475036714) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523833403) (lf 1062934181702746126) (lf 8523833403) (lf 8523833403))) (node (node (lf 15235063971) (lf 1144008872681259052) (lf 8781713122063677227050) (lf 15235063971)) (node (lf 34638710399003) (lf 7379562415175108132908) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843297) (lf 8190984947447971807240) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 1071978764487606286) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 8781370836397368541204) (lf 1335431)) (node (lf 125906229469349) (lf 963875882702389312) (lf 8191345257408394657840) (lf 125906229469349)) (node (lf 68723839311931) (lf 9150666019036560490540) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 8117233999950018412552) (lf 17248821469) (lf 17248821469))) (node (node (lf 1215997190170861574) (lf 3211553) (lf 765696604954247194) (lf 1215997190170861574)) (node (lf 26941055131685) (lf 837761899331797032) (lf 8707863122861712195676) (lf 26941055131685)) (node (lf 96718788228421268288176160) (lf 8855446079352376918102) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 69826572574823) (lf 130851011411976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48930482233365) (lf 3211615) (lf 8781442900588476366880) (lf 48930482233365)) (node (lf 1450033) (lf 1008923973939626070) (lf 1450033) (lf 1450033)) (node (lf 13893181585) (lf 129754385448974) (lf 13893181585) (lf 13893181585)) (node (lf 9224480056518695862450) (lf 8781496932788888633356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636696870927) (lf 900803497686532120) (lf 8781650068370359042084) (lf 34636696870927)) (node (lf 9002857884217955877012) (lf 8855193846986918133790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 1112510066856788028) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 999889283538255886) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000375941) (lf 9482770506747171569856) (lf 96766955749396) (lf 10000375941)) (node (lf 3154436131) (lf 1135023663659057236) (lf 108864268189756) (lf 3154436131)) (node (lf 12685107381) (lf 8855401021365870575662) (lf 12685107381) (lf 12685107381)) (node (lf 15369789605) (lf 6272631650169745866760) (lf 15369789605) (lf 15369789605))) (node (node (lf 1204243) (lf 3260715) (lf 8781496940485470027802) (lf 1204243)) (node (lf 33538124849165) (lf 1008900884195442732) (lf 140753327095916) (lf 33538124849165)) (node (lf 9445602264933595480224) (lf 806221308240166920) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9372026984762366017742) (lf 8781316788803793485836) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 828750302635278484) (lf 3309935) (lf 120957017227296) (lf 828750302635278484)) (node (lf 97318524526761) (lf 1135039057157390448) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 1112510064575086618) (lf 14698602707) (lf 14698602707)) (node (lf 16980549845) (lf 8781641047976964751372) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293657) (lf 954849991749959710) (lf 8117414162626811232298) (lf 53330676293657)) (node (lf 2023615) (lf 6420241649148895789096) (lf 2023615) (lf 2023615)) (node (lf 14832853205) (lf 130849870561368) (lf 14832853205) (lf 14832853205)) (node (lf 2089087) (lf 990888681219162126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 1062930883168370708) (lf 13355786375)) (node (lf 10920724719606218145800) (lf 1144052853146370172) (lf 13288276038) (lf 10920724719606218145800)) (node (lf 1564735) (lf 7896107289032050409536) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 792708307113869320) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645284720658) (lf 3359035) (lf 8781641055673546145818) (lf 10182981059645284720658)) (node (lf 130304007577765) (lf 864790094165835828) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 806229005090111500) (lf 118210990497927) (lf 118210990497927)) (node (lf 141303419363505) (lf 6272631652368769122316) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043618172539877081226) (lf 3391869) (lf 8707628904894762926116) (lf 8043618172539877081226)) (node (lf 132504104607913) (lf 8264898033328603856920) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215052822) (lf 90167940153380) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515448) (lf 81369766199310) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12953329809) (lf 1134999474403246120) (lf 8191345254109859774506) (lf 12953329809)) (node (lf 12953526453) (lf 7379481350381815316524) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 17181335680) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 122052099637262) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187435657) (lf 3277077) (lf 9445795896623801139220) (lf 110511187435657)) (node (lf 32438747488291) (lf 1143997877900525592) (lf 9445795924111591833670) (lf 32438747488291)) (node (lf 12819325087) (lf 9372081002112122585152) (lf 12819325087) (lf 12819325087)) (node (lf 132507057873125) (lf 9445624753240890982408) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 7822230218758660702340) (lf 3260743) (lf 8117306070738196004896) (lf 7822230218758660702340)) (node (lf 61026184060971) (lf 963875883037933632) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695883) (lf 98416625664014) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 93467883945996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607393) (lf 105562781081664) (lf 108862657576996) (lf 14832607393)) (node (lf 1466515) (lf 8855337958876459368472) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 1112518861741981738) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 765699900402040846) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 900815592314437678) (lf 103365904662576) (lf 1351717)) (node (lf 94905178124558541550665770) (lf 8855301941074556616748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329689) (lf 9445363544462503018504) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889590897) (lf 17180917774) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 286725) (lf 70926889394241) (lf 8191048004439824875540) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1116988374428614702) (lf 8191246178216592326704) (lf 88255274378863047984037892)) (node (lf 138001394393259) (lf 8265042159511796252716) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010313249) (lf 999873890375286792) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7379454313395251101828) (lf 3424537) (lf 8117288053041151606810) (lf 7379454313395251101828)) (node (lf 1342104577880973346) (lf 837756401773658142) (lf 1071977664975962200) (lf 1342104577880973346)) (node (lf 1581121) (lf 8855446071655795523656) (lf 1581121) (lf 1581121)) (node (lf 139104127639725) (lf 1071931485487562760) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671562903) (lf 3424599) (lf 765699903489130528) (lf 10671562903)) (node (lf 61026049777679) (lf 1135012668878323776) (lf 61026049777679) (lf 61026049777679)) (node (lf 893021) (lf 98418102239246) (lf 893021) (lf 893021)) (node (lf 2007219) (lf 792710506137124876) (lf 2007219) (lf 2007219))) (node (node (lf 846764701211852940) (lf 125353990381668) (lf 11006574628) (lf 846764701211852940)) (node (lf 93091568025198314593337364) (lf 8265096191712208519192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 12013928496) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 990879885126008846) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 141304224751841) (lf 8707601874500905631764) (lf 1089541)) (node (lf 125906229436549) (lf 1116998270033264704) (lf 122057602613296) (lf 125906229436549)) (node (lf 68723839311925) (lf 7084360467899201519662) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 9445399573259522048008) (lf 6913040483) (lf 6913040483))) (node (node (lf 88520417976457) (lf 3227941) (lf 9445498662346929029146) (lf 88520417976457)) (node (lf 24741897609229) (lf 1008898685172187176) (lf 140752253354076) (lf 24741897609229)) (node (lf 141300197744817) (lf 9372081014206750490710) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192090855) (lf 9395355660) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84628054252196339615170568) (lf 3375457) (lf 103364830920736) (lf 84628054252196339615170568)) (node (lf 62125695688745) (lf 1026943870007279712) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174882961) (lf 1112497969544347668) (lf 16174882961) (lf 16174882961)) (node (lf 8121131061) (lf 8707754992490189996044) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076311) (lf 1080947482781679640) (lf 9445795905419894161444) (lf 122606218076311)) (node (lf 93696104730989123072213014) (lf 7895990176750040891422) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 13289021510) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653501) (lf 846770192460890126) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1351813) (lf 3227907) (lf 846758099712180244) (lf 1351813)) (node (lf 15503532199) (lf 1035951068926492768) (lf 1062952873400926268) (lf 15503532199)) (node (lf 106115557138605) (lf 8265006135112823734324) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260004) (lf 90169080578056) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 3244337) (lf 8707755000186771390490) (lf 10134659219)) (node (lf 103915728511147) (lf 837765197866680366) (lf 103915728511147) (lf 103915728511147)) (node (lf 15369576581) (lf 135798813556744) (lf 15369576581) (lf 15369576581)) (node (lf 9372022478413690945710) (lf 693631314334793740) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 32437673615379) (lf 3391859) (lf 8781650066171335786528) (lf 32437673615379)) (node (lf 97318524493969) (lf 6346391613663047041048) (lf 97318524493969) (lf 97318524493969)) (node (lf 51133264076821) (lf 87966836219936) (lf 51133264076821) (lf 51133264076821)) (node (lf 991351) (lf 9445732841830971326476) (lf 991351) (lf 991351))) (node (node (lf 10625756967207516225560) (lf 1116979578335592478) (lf 8117459198623085019178) (lf 10625756967207516225560)) (node (lf 1515577) (lf 8265006128515753967656) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 16577691740) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 1153018270220419086) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 22541666164743) (lf 3260685) (lf 8707854076080038838292) (lf 22541666164743)) (node (lf 97318121808009) (lf 810731505474502680) (lf 120959567364166) (lf 97318121808009)) (node (lf 4228341807) (lf 9150548936441364922432) (lf 4228341807) (lf 4228341807)) (node (lf 16846282987) (lf 9445525674049088651272) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 3277117) (lf 9445732849527552720922) (lf 117108257235091)) (node (lf 130304812884133) (lf 1135006071808557108) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035941177416278150) (lf 846775145632071692) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17248952497) (lf 8117306059743079727116) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403094669) (lf 3441023) (lf 8117360116132747804708) (lf 10403094669)) (node (lf 8855234388183685070992) (lf 7379472332187444281368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108007568553951430) (lf 16577232932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 1071938082556772366) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454609) (lf 954857688331354156) (lf 122057199960106) (lf 123708011454609)) (node (lf 12953526425) (lf 7084360466799689891884) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 5903588682303826657288) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 999920069864292366) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1161947396767268868) (lf 70926084087873) (lf 9445426601454356086804) (lf 1161947396767268868)) (node (lf 125905424130211) (lf 864793392365174842) (lf 9445624775231123537968) (lf 125905424130211)) (node (lf 9224227824150620029098) (lf 8265096202707324796972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976316444704) (lf 5682263782215928414216) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 1155211) (lf 3162395) (lf 738675007189975066) (lf 1155211)) (node (lf 129204227498147) (lf 963857191340261406) (lf 1071978764487606360) (lf 129204227498147)) (node (lf 70922862567473) (lf 9371972920119112007752) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127590573) (lf 8707854069482969071624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3277145) (lf 9445498665645463912480) (lf 14429642899)) (node (lf 131404458762415) (lf 1035937875122503752) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827023) (lf 7986675726) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8707655913298387664908) (lf 2023603) (lf 2023603))) (node (node (lf 990895282450497676) (lf 139647641542782) (lf 8191345250811324891172) (lf 990895282450497676)) (node (lf 103915996881045) (lf 9150548914451132366872) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865689) (lf 1153018270221000752) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889492541) (lf 1071944679626637326) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1409392645) (lf 141304224555201) (lf 8707628896098669903892) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1008916277022687304) (lf 129754184122416) (lf 8412526037914533249156)) (node (lf 11658900736126696767532) (lf 9150449847353957941294) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15772475619) (lf 8191047997842755108872) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715085) (lf 3408169) (lf 8191147086930162090010) (lf 10805715085)) (node (lf 59926403964941) (lf 1144006673993547816) (lf 129757271130206) (lf 59926403964941)) (node (lf 106115288670369) (lf 9298276029010826690656) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192058031) (lf 6051198665889813790732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 3539297) (lf 990879885126467616) (lf 84122774184073)) (node (lf 62126769446957) (lf 1135030261064368224) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955221397648) (lf 16577101844) (lf 131955221397648) (lf 131955221397648)) (node (lf 7852564533) (lf 999876089399148556) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581619609754) (lf 756691608145297438) (lf 8117360119431282688042) (lf 999903581619609754)) (node (lf 1515671) (lf 8265006123018195828766) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 122053777408088) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 11408850958) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 8191246162823429537812) (lf 2617319431)) (node (lf 15503581351) (lf 1144037459983581280) (lf 8781641074365243818044) (lf 15503581351)) (node (lf 139101174472877) (lf 8855446060660679245876) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 765686709349597192) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3424565) (lf 10335485978) (lf 14161207443)) (node (lf 95119232770189) (lf 1008901983707070510) (lf 95119232770189) (lf 95119232770189)) (node (lf 125358554284164) (lf 16577003528) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926084202545) (lf 8707556834106585333772) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 155035032051730) (lf 3424633) (lf 9445795903220870905888) (lf 155035032051730)) (node (lf 132503030849681) (lf 7379409281792660979736) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443482325) (lf 16577200160) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 8781713105571002810380) (lf 2040055) (lf 2040055))) (node (node (lf 12953329823) (lf 783718703467708456) (lf 9445624771932588654634) (lf 12953329823)) (node (lf 8120639541) (lf 8265096200508301541416) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 14899634270) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985919) (lf 12616957966) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205152082650513412) (lf 3244303) (lf 8707863083279293595668) (lf 9740205152082650513412)) (node (lf 828759099802173604) (lf 954846693550620696) (lf 122059079008326) (lf 828759099802173604)) (node (lf 8523341871) (lf 9298167925027583557696) (lf 8523341871) (lf 8523341871)) (node (lf 9224444023324234498218) (lf 103363220307976) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10268876933) (lf 3408193) (lf 8781713113267584204826) (lf 10268876933)) (node (lf 8707709976289488486564) (lf 1035930178541109306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 135799081992204) (lf 48933166964745) (lf 48933166964745)) (node (lf 958563) (lf 8781388846397831544844) (lf 958563) (lf 958563))) (node (node (lf 14832328845) (lf 83572548526104) (lf 9445525689442251440164) (lf 14832328845)) (node (lf 434227) (lf 9150359763266782461976) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 846775147645337642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 84668301131790) (lf 2056315) (lf 2056315))) (node (node (lf 2886000675) (lf 1080958477897957420) (lf 129753781469226) (lf 2886000675)) (node (lf 16711622809) (lf 8264979109117012951084) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161129118) (lf 6936606350433440595976) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 1153042459476590606) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 8191075026037589147668) (lf 1335429)) (node (lf 99517413531813) (lf 1135009370007896122) (lf 1062946276331159600) (lf 99517413531813)) (node (lf 1548349) (lf 9150593961442522431532) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 6936642379230459625480) (lf 17248821471) (lf 17248821471))) (node (node (lf 147337511018500) (lf 3293467) (lf 8781388854094412939290) (lf 147337511018500)) (node (lf 8633913990596238000266) (lf 1134993977180651550) (lf 1071986461069115480) (lf 8633913990596238000266)) (node (lf 96716463925156082222497824) (lf 8265105231896812109908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135037413930598572) (lf 8707863076682223829000) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7895918115861830975622) (lf 3293533) (lf 8191147090228696973344) (lf 7895918115861830975622)) (node (lf 1071961176731410602) (lf 1144024266179592264) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 16040845519) (lf 135804584968206) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 8117414146134136815628) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 783709907374686232) (lf 9445723847825856102436) (lf 52229017165851)) (node (lf 9002857885867424759972) (lf 9372026936926361485336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426767385) (lf 103362079686716) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672658288700) (lf 846766893925957646) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 141303419248833) (lf 792714904183635988) (lf 10000343173)) (node (lf 2751782947) (lf 1144024265844047944) (lf 9445804919216218685488) (lf 2751782947)) (node (lf 12953559227) (lf 9150485876150976970798) (lf 12953559227) (lf 12953559227)) (node (lf 1603345245797105700) (lf 720650713075810312) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 11879456905) (lf 3162411) (lf 846761398247063578) (lf 11879456905)) (node (lf 33538393350157) (lf 864785696119324716) (lf 9445795937305731367006) (lf 33538393350157)) (node (lf 7121298999747529801888) (lf 9372063014101892137072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407411994799) (lf 8191020978444014092300) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349897) (lf 3309933) (lf 1071944679627096096) (lf 101715631349897)) (node (lf 11216124826914795126824) (lf 1135033559599251558) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150867) (lf 84668301336602) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 8191345237617185357836) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342749209) (lf 837756401438113822) (lf 8781442906086034505770) (lf 35736342749209)) (node (lf 1466519) (lf 8265105202209998159902) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 129754385449048) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 846773490995822606) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 9445624759837960749076) (lf 4764852231)) (node (lf 26940786647049) (lf 1144046256076603504) (lf 140750105870396) (lf 26940786647049)) (node (lf 16980091061) (lf 9371846811632964010042) (lf 16980091061) (lf 16980091061)) (node (lf 1108012517094375590) (lf 8707628889501600137224) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46732801155093) (lf 3424567) (lf 8191345245313766752282) (lf 46732801155093)) (node (lf 130303739125901) (lf 1135002773273673774) (lf 130303739125901) (lf 130303739125901)) (node (lf 1468220762355195910) (lf 98415686041612) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16175194349) (lf 720652912099065868) (lf 16175194349) (lf 16175194349))) (node (node (lf 14698143899) (lf 3539321) (lf 8117333094534983532580) (lf 14698143899)) (node (lf 132504104607917) (lf 8855148807692109463576) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 806237802793877540) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 738671705165299726) (lf 2039929) (lf 2039929))) (node (node (lf 10805780625) (lf 954855489308098600) (lf 1062942977796276266) (lf 10805780625)) (node (lf 3825541145) (lf 8855446054063609479208) (lf 3825541145) (lf 3825541145)) (node (lf 1576312652513853470) (lf 15839158380) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 140204578824415) (lf 1071965570347876366) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 84122371432581) (lf 3178773) (lf 130851816718356) (lf 84122371432581)) (node (lf 828759099802157192) (lf 1080947483117223960) (lf 130855172161606) (lf 828759099802157192)) (node (lf 12953575583) (lf 9372026958916594040896) (lf 12953575583) (lf 12953575583)) (node (lf 8389533805) (lf 108860778528776) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108257235077) (lf 3547567) (lf 6493992592248802672672) (lf 117108257235077)) (node (lf 8707709976289488437388) (lf 1144016569598197818) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646729) (lf 16577036300) (lf 1646729) (lf 1646729)) (node (lf 811091) (lf 765688908372852748) (lf 811091) (lf 811091))) (node (node (lf 14832378005) (lf 95667176431662) (lf 8707709969688055742500) (lf 14832378005)) (node (lf 1482931) (lf 8265006119719660945432) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 12013879338) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114833147) (lf 1071941381091704846) (lf 17114833147) (lf 17114833147))) (node (node (lf 11476983971) (lf 810743599766863918) (lf 9445795908718429044778) (lf 11476983971)) (node (lf 33539064422427) (lf 7822284272944942678060) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051161) (lf 76974940848136) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023743073) (lf 1153043558988234766) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204363) (lf 141304358969537) (lf 7305649324896429572116) (lf 1204363)) (node (lf 125905424130181) (lf 1008911878976176192) (lf 120958090969136) (lf 125905424130181)) (node (lf 33539064504365) (lf 9372026947921477763116) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101304993) (lf 8191020976244990836744) (lf 15101304993) (lf 15101304993))) (node (node (lf 148436083138566) (lf 3244321) (lf 8117333089037425393690) (lf 148436083138566)) (node (lf 33538393350187) (lf 864783497096069160) (lf 8781650099156684619868) (lf 33538393350187)) (node (lf 96718788228421268019740704) (lf 9150593984532266614870) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856897071) (lf 140746616209416) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945329673) (lf 3244383) (lf 9445525687243228184608) (lf 48929945329673)) (node (lf 26941189365801) (lf 1080981567977685078) (lf 26941189365801) (lf 26941189365801)) (node (lf 16175079631) (lf 130853897093134) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 891789697939456012) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 954846693215076376) (lf 129753378816036) (lf 52228882915343)) (node (lf 516153) (lf 6420241643651337650206) (lf 516153) (lf 516153)) (node (lf 16846135515) (lf 12617932860) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180221) (lf 11006148622) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074117765) (lf 9482770506746634698944) (lf 8707655917696434176020) (lf 11074117765)) (node (lf 6912598055) (lf 1008923973604081750) (lf 8781541995173441486908) (lf 6912598055)) (node (lf 139100906021045) (lf 9298167915131978907694) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 6936714436824497684488) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3309867) (lf 891797394520850458) (lf 1543675923)) (node (lf 59927477723173) (lf 1116987275252531244) (lf 140753461313646) (lf 59927477723173)) (node (lf 9445602264933327044768) (lf 1112466082901360648) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372026984762366017710) (lf 6051225687487578062860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 828746454143238280) (lf 3342703) (lf 8707854082677108604960) (lf 828746454143238280)) (node (lf 106114751783085) (lf 1144046256412147824) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 806234503990509600) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 9445723834631716569100) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297071879269629976) (lf 963857191004717086) (lf 103365502009386) (lf 1297071879269629976)) (node (lf 1368215) (lf 8264916056523206393896) (lf 1368215) (lf 1368215)) (node (lf 16980353243) (lf 140746079010867) (lf 16980353243) (lf 16980353243)) (node (lf 70927023726687) (lf 999895880608120846) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 1071938082557329428) (lf 13355901063)) (node (lf 10920724719606218129416) (lf 711652313672171544) (lf 1062958370959065158) (lf 10920724719606218129416)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 15906726115) (lf 8191147077034557440008) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981059645083369476) (lf 3391803) (lf 9445723842328297963546) (lf 10182981059645083369476)) (node (lf 103915728511117) (lf 1026919680751468596) (lf 103915728511117) (lf 103915728511117)) (node (lf 127007083520135) (lf 806232303625043980) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175194289) (lf 6493992581253686394892) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805797013) (lf 3416479) (lf 8781415881189735350308) (lf 10805797013)) (node (lf 132503030800529) (lf 6420241640352802766872) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 135800692604964) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 990873288056143886) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15100813457) (lf 783720902490964012) (lf 120957688315946) (lf 15100813457)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862871) (lf 1071986465699643500) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 720910) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261177481) (lf 3293461) (lf 9445804903823055896596) (lf 110512261177481)) (node (lf 10994520702001000833058) (lf 756691608480841758) (lf 9445804931310846591046) (lf 10994520702001000833058)) (node (lf 17114325179) (lf 9371900862525073948744) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091627) (lf 990866690986934280) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3342663) (lf 90170691190816) (lf 1237015)) (node (lf 61026184060943) (lf 1008911879311720512) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 98417028366350) (lf 1925339) (lf 1925339)) (node (lf 2023669) (lf 8707628891700623392780) (lf 2023669) (lf 2023669))) (node (node (lf 12684796045) (lf 109960827592776) (lf 8707755005684329529380) (lf 12684796045)) (node (lf 1482805) (lf 9150485864056349065240) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1071955129014272042) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114816747) (lf 792721498568917006) (lf 17114816747) (lf 17114816747))) (node (node (lf 29140078370853) (lf 954858787842981934) (lf 8707709976285125509168) (lf 29140078370853)) (node (lf 94905178124558541550665754) (lf 9150449846254446313516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018337) (lf 666607512983814152) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889590881) (lf 1153051255569743886) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 155655) (lf 70926621089889) (lf 84672327663636) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1135002772938129454) (lf 108863462883376) (lf 88255274414894044026257412)) (node (lf 105015911211163) (lf 8486403088396713525292) (lf 105015911211163) (lf 105015911211163)) (node (lf 70925010280481) (lf 9126920200) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 7379454317793297612932) (lf 3473689) (lf 87971265249306) (lf 7379454317793297612932)) (node (lf 96218878664867) (lf 864777999537930270) (lf 1153042459476590680) (lf 96218878664867)) (node (lf 35738356260913) (lf 9150593976835685220424) (lf 35738356260913) (lf 35738356260913)) (node (lf 139104396091621) (lf 1152996279988191240) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893319) (lf 3490135) (lf 8117333092335960277024) (lf 10268893319)) (node (lf 97318524510375) (lf 1144019868133081152) (lf 97318524510375) (lf 97318524510375)) (node (lf 761869) (lf 103366105989134) (lf 761869) (lf 761869)) (node (lf 2056439) (lf 8117360102938608271372) (lf 2056439) (lf 2056439))) (node (node (lf 990879889287708812) (lf 131951060148336) (lf 1062939679261392932) (lf 990879889287708812)) (node (lf 93091568007182266614972436) (lf 9150539907251877609496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287332377) (lf 1071955129416925232) (lf 53332287332377) (lf 53332287332377)) (node (lf 9372081034554964132026) (lf 999887084514967566) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 872488965) (lf 141304224751809) (lf 8781388850795878055956) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1135012668542779456) (lf 8707863098672456384560) (lf 6641602578041397330052)) (node (lf 68723839311917) (lf 7084387489496965791790) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779))) (node (node (lf 97316510998665) (lf 3260709) (lf 6936768489915630878746) (lf 97316510998665)) (node (lf 59926403964965) (lf 1080956279210246184) (lf 8781713149551467921500) (lf 59926403964965)) (node (lf 106115557171377) (lf 9150666047623862812768) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203907735787) (lf 1062926485121253388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84628054252200188107210760) (lf 3440993) (lf 8707709967489032486944) (lf 84628054252200188107210760)) (node (lf 62126769446959) (lf 1035951069262037088) (lf 62126769446959) (lf 62126769446959)) (node (lf 16175079569) (lf 135799618863124) (lf 16175079569) (lf 16175079569)) (node (lf 8389566565) (lf 8781541968785162420236) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 1116976279800709144) (lf 6936768498711723900970) (lf 122608365592731)) (node (lf 1515699) (lf 8486285987109820284958) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 16577511494) (lf 14698569883) (lf 14698569883)) (node (lf 141304224522429) (lf 891806189405683726) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3260675) (lf 103364025614356) (lf 1105927)) (node (lf 11745419427) (lf 1080987065200279648) (lf 1071960072789884988) (lf 11745419427)) (node (lf 12953559221) (lf 9298023803242437673012) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 8781388844198808289288) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 3260721) (lf 8781541976481743814682) (lf 10403094675)) (node (lf 97318390292621) (lf 864786795630952494) (lf 97318390292621) (lf 97318390292621)) (node (lf 15302557896) (lf 990890333439754248) (lf 15302557896) (lf 15302557896)) (node (lf 1974385) (lf 8117261023746805940236) (lf 1974385) (lf 1974385))) (node (node (lf 1270046982769172498) (lf 3252619) (lf 129753110380576) (lf 1270046982769172498)) (node (lf 132503030849705) (lf 6420178589958019465240) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726248130400632852) (lf 87968916897824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040503) (lf 129751768203276) (lf 1040503) (lf 1040503))) (node (node (lf 1297089473536073752) (lf 1134993976845107230) (lf 108863060230186) (lf 1297089473536073752)) (node (lf 4362543157) (lf 8265042157312772997160) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 1062970470351863900) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 115457101795695841518534718) (lf 891816085010481166) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 8781641052375011262484) (lf 40134926082057)) (node (lf 101716168319113) (lf 837753103238774808) (lf 8707854103567829532742) (lf 101716168319113)) (node (lf 4228341791) (lf 9371909865326282195008) (lf 4228341791) (lf 4228341791)) (node (lf 16040943787) (lf 7305757404690416893960) (lf 16040943787) (lf 16040943787))) (node (node (lf 12147925139) (lf 3309885) (lf 129752707727386) (lf 12147925139)) (node (lf 130303739076749) (lf 1144013271063314484) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575462789254) (lf 891811141905858572) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1153054011731837104) (lf 8191093036038052151308) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12684845205) (lf 3473791) (lf 8191147092427720228900) (lf 12684845205)) (node (lf 8855301943827497320592) (lf 7822194189957278826520) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 1062947929356861476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 1153002877057400846) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8265006124671624741008) (lf 963864887586111532) (lf 8707863095373921501226) (lf 8265006124671624741008)) (node (lf 16711688377) (lf 8264952087519248678956) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 6051162634893771505672) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 14764703758) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1106053) (lf 116061638510497148122693696) (lf 6493974571253223391252) (lf 1106053)) (node (lf 99517413499043) (lf 1008908580441292858) (lf 990888681219489840) (lf 99517413499043)) (node (lf 9224227824150620029082) (lf 9150539918246993887276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321437) (lf 6051198663690790535176) (lf 15101321437) (lf 15101321437))) (node (node (lf 1269899) (lf 3195163) (lf 8117306067439661121562) (lf 1269899)) (node (lf 6862972516324592599178) (lf 1008893187614048286) (lf 15838576728) (lf 6862972516324592599178)) (node (lf 70922862567457) (lf 9372026963314640552008) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135039063399416036) (lf 8781641045777941495816) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671546503) (lf 3178845) (lf 6936768493214165762080) (lf 10671546503)) (node (lf 131403384971431) (lf 1080973871396290632) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958095) (lf 16576610318) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 9445525676248111906828) (lf 2056419) (lf 2056419))) (node (node (lf 990895282853150860) (lf 711652313336627224) (lf 120957285662756) (lf 990895282853150860)) (node (lf 134702859460773) (lf 8412724187497681911832) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769417) (lf 1153057306105086000) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889361469) (lf 1153009474127265806) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 2483134469) (lf 141303956250849) (lf 8781415872393642328084) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1080973871060746312) (lf 130853695766576) (lf 8412526040113556504708)) (node (lf 11658900734477227950124) (lf 9298023799943902789678) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15504007331) (lf 84671522357256) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 3424553) (lf 96767358402586) (lf 11879456909)) (node (lf 33538393350181) (lf 783720902826508332) (lf 130856782774366) (lf 33538393350181)) (node (lf 141300197695665) (lf 9372063005305799114848) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735759) (lf 6493920523659648335884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929289) (lf 3457381) (lf 999887084515426336) (lf 88520954929289)) (node (lf 62126769446953) (lf 1144037460319125600) (lf 62126769446953) (lf 62126769446953)) (node (lf 131956429406352) (lf 1062947928283119636) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852433461) (lf 9395961868) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581619609750) (lf 774706006654812190) (lf 8191147095726255112234) (lf 999903581619609750)) (node (lf 2023609) (lf 8855301933377975222302) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 135804584968280) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 1062942977795899406) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 108861583835156) (lf 4764803079)) (node (lf 15503515783) (lf 1080990363735162982) (lf 122058407919676) (lf 15503515783)) (node (lf 16980123837) (lf 9298167918430513791028) (lf 16980123837) (lf 16980123837)) (node (lf 131407143297191) (lf 8117333079141820743688) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3473717) (lf 1062934181703254042) (lf 14161240211)) (node (lf 130303739125925) (lf 1035923581471342638) (lf 130303739125925) (lf 130303739125925)) (node (lf 15302557828) (lf 1062947927477813256) (lf 15302557828) (lf 15302557828)) (node (lf 70926084186161) (lf 8781343810401557757964) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1270046982769172498) (lf 3449251) (lf 6494019616045590200356) (lf 1270046982769172498)) (node (lf 106114751766697) (lf 7822131139562495524888) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832803989) (lf 1062947929088426016) (lf 14832803989) (lf 14832803989)) (node (lf 2089207) (lf 9445795892225754628108) (lf 2089207) (lf 2089207))) (node (node (lf 15100813471) (lf 837761898996252712) (lf 990885382684606506) (lf 15100813471)) (node (lf 4362543145) (lf 9150539916047970631720) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 16577708126) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 1071960072789655566) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 84122371432583) (lf 3260687) (lf 8781650059574266019860) (lf 84122371432583)) (node (lf 792726454291169416) (lf 963853892805378072) (lf 8707863110767084290118) (lf 792726454291169416)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 8781496930589865377800) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3440961) (lf 9445795899922336022554) (lf 12147957909)) (node (lf 8707655931444491223180) (lf 1080966174814896186) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646791) (lf 999897532962947084) (lf 1646791) (lf 1646791)) (node (lf 958515) (lf 6494019602851450667020) (lf 958515) (lf 958515))) (node (node (lf 14832607387) (lf 86871083409438) (lf 7305757420083579682852) (lf 14832607387)) (node (lf 483379) (lf 7379481339386699038744) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 93464394358826) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523849851) (lf 990876586591076366) (lf 8523849851) (lf 8523849851))) (node (node (lf 11208532131) (lf 1116987274916986924) (lf 130853293113386) (lf 11208532131)) (node (lf 9150449853405299277976) (lf 8855274919476792344620) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918370892693662) (lf 7305541231908302716936) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808625) (lf 14898937870) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1138823) (lf 141304359002305) (lf 87970862596116) (lf 1138823)) (node (lf 95119098552453) (lf 900825487919087680) (lf 1071953475720118320) (lf 95119098552453)) (node (lf 35738222026805) (lf 9298167914032467279916) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321377) (lf 7305577260705321746440) (lf 15101321377) (lf 15101321377))) (node (node (lf 11611021453) (lf 3326235) (lf 9445471640749164757018) (lf 11611021453)) (node (lf 8633913991695749628042) (lf 1144001176435408926) (lf 1153051255569743960) (lf 8633913991695749628042)) (node (lf 96718788228421268288241712) (lf 9150548947436481200212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399366828) (lf 8781650052977196253192) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1253401) (lf 3342685) (lf 96767761055776) (lf 1253401)) (node (lf 1071961176731410598) (lf 1080980468466057300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101190345) (lf 1466382) (lf 15101190345) (lf 15101190345)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 837753102903230488) (lf 122056797306916) (lf 52229017165839)) (node (lf 9002857885867424759956) (lf 6346436652957855711262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 135802303217724) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224768237) (lf 90165859352590) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 11074084997) (lf 9482770506747171700960) (lf 8117360107336654782484) (lf 11074084997)) (node (lf 3154452519) (lf 1008922874092453972) (lf 891816086218522684) (lf 3154452519)) (node (lf 139101174472891) (lf 9371846805035894243374) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676963) (lf 87970057289736) (lf 15906676963) (lf 15906676963))) (node (node (lf 11879587985) (lf 3195179) (lf 8117414153830718210074) (lf 11879587985)) (node (lf 59927477755949) (lf 900814493138354220) (lf 9445804944504986124382) (lf 59927477755949)) (node (lf 9445602264933595545776) (lf 9372081028500401651824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203773485231) (lf 81373255860236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6789122479188201341064) (lf 3211631) (lf 1153009474127724576) (lf 6789122479188201341064)) (node (lf 11216124835161333678124) (lf 1144040758854008934) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698586323) (lf 84670382014490) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 120955675049996) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793625) (lf 864777999202385950) (lf 9445525692740786323498) (lf 53328528793625)) (node (lf 1564839) (lf 8855401012569777553438) (lf 1564839) (lf 1564839)) (node (lf 15101305051) (lf 135805524607064) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 891809487940616206) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 990873288056700948) (lf 10134560903)) (node (lf 10920724719606218145828) (lf 1135043454868357240) (lf 990900775847395398) (lf 10920724719606218145828)) (node (lf 16980091053) (lf 8855446063959214129210) (lf 16980091053) (lf 16980091053)) (node (lf 1108016365720617126) (lf 8781415865796572561416) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10182836929063844724740) (lf 3506487) (lf 120956614574106) (lf 10182836929063844724740)) (node (lf 103915728511141) (lf 1144009972528431150) (lf 103915728511141) (lf 103915728511141)) (node (lf 1468229558448218118) (lf 806225706555179020) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 132507192107185) (lf 87970325725196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14698111123) (lf 3187075) (lf 8191120070829955956772) (lf 14698111123)) (node (lf 132503030833297) (lf 9150296712871999160344) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 846775147242684452) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926621122649) (lf 765693303332175886) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12953329817) (lf 1008898684836642856) (lf 1071950177185234986) (lf 12953329817)) (node (lf 8120639529) (lf 9150593959243499175976) (lf 8120639529) (lf 8120639529)) (node (lf 1576329145255452702) (lf 15972810803) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 140204578693311) (lf 1153030364848504846) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 110511187370117) (lf 3195157) (lf 140747421515796) (lf 110511187370117)) (node (lf 1400875) (lf 1116976280136253464) (lf 140750776959046) (lf 1400875)) (node (lf 17114341567) (lf 9298276011418640646208) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930605) (lf 8707754990291166740488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136316053) (lf 3162439) (lf 6936714450018637217824) (lf 117110136316053)) (node (lf 1433647) (lf 900825488254632000) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 1062947927746248716) (lf 1794255) (lf 1794255)) (node (lf 811059) (lf 8117333081340843999244) (lf 811059) (lf 811059))) (node (node (lf 12684894349) (lf 98965711314996) (lf 8781496945983028166692) (lf 12684894349)) (node (lf 1532083) (lf 7896107267041817853976) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 16577282090) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 1153006175592333326) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235113123) (lf 837765197531136046) (lf 846773492874969136) (lf 15235113123)) (node (lf 34638576050203) (lf 7896071249239915102252) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329693) (lf 8707493781512778776584) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023743041) (lf 15838576654) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335435) (lf 141304358904033) (lf 738671708655091732) (lf 1335435)) (node (lf 99517413499013) (lf 1026926277485690944) (lf 8707854091473201627184) (lf 99517413499013)) (node (lf 68723570860085) (lf 9298276000423524368428) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 81372987424776) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 148437156880390) (lf 3277089) (lf 8191120065332397817882) (lf 148437156880390)) (node (lf 26941055131661) (lf 900812294115098664) (lf 9445732885811436437596) (lf 26941055131661)) (node (lf 96718788228420168508112928) (lf 9371954913417183887446) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 69826572574767) (lf 8781713103371979554824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48930482233353) (lf 3277151) (lf 846764696781946912) (lf 48930482233353)) (node (lf 35737416622125) (lf 1117010364996714582) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101190289) (lf 135805658841102) (lf 15101190289) (lf 15101190289)) (node (lf 8389599349) (lf 8117459182130410602508) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326811) (lf 963853892469833752) (lf 130852890460196) (lf 122606352326811)) (node (lf 466967) (lf 7084324430306089467934) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 1112510067527876678) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 1062939679260966926) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1155205) (lf 9482770504547611443392) (lf 8781442893991406600212) (lf 1155205)) (node (lf 11342766243) (lf 1080981567642140758) (lf 990895278289256508) (lf 11342766243)) (node (lf 12685107373) (lf 7084387492795500675124) (lf 12685107373) (lf 12685107373)) (node (lf 134706081079461) (lf 738665111585325064) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1812111379) (lf 3326251) (lf 8117459189826991996954) (lf 1812111379)) (node (lf 59926403915789) (lf 1135001673762045996) (lf 59926403915789) (lf 59926403915789)) (node (lf 9445602263833815416992) (lf 1112470480947937288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8855513644349823500462) (lf 6272586616372495335436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 828750302635278472) (lf 3441009) (lf 9445723845626832846880) (lf 828750302635278472)) (node (lf 97318524526737) (lf 1135043455203901560) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569875) (lf 806237802525442080) (lf 14698569875) (lf 14698569875)) (node (lf 16443547861) (lf 122055186694156) (lf 16443547861) (lf 16443547861))) (node (node (lf 1297089471455674392) (lf 1008893187278503966) (lf 8707709972986590625834) (lf 1297089471455674392)) (node (lf 2023591) (lf 8264925063722461151272) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 140746079264856) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634747998) (lf 11811553294) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 1153002877057957908) (lf 13356032135)) (node (lf 97318121824421) (lf 756688309945958424) (lf 1071965570348023878) (lf 97318121824421)) (node (lf 4362592303) (lf 9150485886046581620800) (lf 4362592303) (lf 4362592303)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645284720644) (lf 3440955) (lf 122056126218266) (lf 10182981059645284720644)) (node (lf 130304812916909) (lf 1035926880006225972) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023044231) (lf 806234502648332300) (lf 127008023044231) (lf 127008023044231)) (node (lf 17248952557) (lf 6936714439023520940044) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805797005) (lf 3359103) (lf 6936768495413189017636) (lf 10805797005)) (node (lf 132504104607889) (lf 6641602569237720039448) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631447) (lf 11006271524) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543863466033208) (lf 999880487445102606) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15101075617) (lf 837764098019508268) (lf 8707854088174666743850) (lf 15101075617)) (node (lf 12416622745) (lf 8855220876281263800364) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162911) (lf 1153051258992459884) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099733975230) (lf 129749620555790) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261243017) (lf 3326229) (lf 6493974574551758274586) (lf 110512261243017)) (node (lf 1342097980676988962) (lf 774706006990356510) (lf 999920069864292440) (lf 1342097980676988962)) (node (lf 12819226783) (lf 8265105225299742343240) (lf 12819226783) (lf 12819226783)) (node (lf 132507057873069) (lf 999873890375893000) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 3391829) (lf 8707601881097975398432) (lf 2080579607)) (node (lf 25841409253391) (lf 1035933477075992640) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794187) (lf 135800423710734) (lf 1794187) (lf 1794187)) (node (lf 2056437) (lf 8781415867995595816972) (lf 2056437) (lf 2056437))) (node (node (lf 14832279693) (lf 116557897359444) (lf 8781541981979301953572) (lf 14832279693)) (node (lf 33538661720085) (lf 9298059816646293913624) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106505241) (lf 1153014971685560362) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114816731) (lf 846764694902669326) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528357437477) (lf 963865987097739310) (lf 9445579739234849751088) (lf 55528357437477)) (node (lf 105016045559979) (lf 9298023798844391161900) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010329633) (lf 720650709317566472) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 1153052355081388046) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p39401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b48ff86950d261164292821b010d4ffe0468f0f00220254284802f246645b427a864109954ff62839222a7f7023478793f98daa142491953a181224e829fbc1b3011e007c008801709f64fdc0d585e5090606a49948983037625b29fbc96f0372260a9fac96f036a25b2466c94f11994fce4b088daa7e302340d980b90a4e01e452481bb134d4fbe0dc898ea7db06d40dd89bea7d7292c0dd89a8a7d3117422f89f6a7cf0244047843d26ad4f9618f8974a7c71d3c3558274a7c325ec4c487f313194f7e1228654a7bb086c348434384820d0c18853db8e9a1d929ecc74d25e94f5e5288a590fea29229dfc74d25ed4ea638887b2a747120435f536da6da291c528880b14454db69b693a3100e28729d1c8091016291a9cdc091011a4e6a997d3a3265d4dee9d488070fe229529add37b26b629529d8c25725db0e9497688aa948b02441198239046e29149df8a00a7474e8c9d853b988fa4ee29eac36d07094f4e4bd8809130d4f463a787750fb523fe4ae88fea79f023c04681df088e06129e6c5c303be4de6047808d26f14f2e047808d003a004407d845503154f264db880913854f1e1d2875f11a24f164b08948a7874f0c3ff87fb14454f0e5298809144d4df69be8122a78306cc0da85e3138d4efe355848106314e761eb874527394ef64c587ff12f522c64a188b0869302441a493bb897a0eac18845e3811e178c0d553b98122023c9dbc3770f02104a9dac091011a0d541788091011a007c00883550d1208b417553b38d161ed29d8ca29101629329d7c8ef275b253c4a653ab8e721eca9d4ca470fde29329d3c1b7136d4e96093884f12a50e6e1ba839aa7471fc43f98a1ca7431ac418948538122023c1bb8852a73f1dd43d8539d84b61d7c458894312a14e661ba83db072d4e469cc9390a7371a2c1785399900e1fc44058a2913c2288c3ba868b0f614e5e224845313c2202c4f45395a70e252a9c9d39114961ffc50e53918ffa202c513538f93d21ff44f8538d820a120c0d448f3820a11d40d441ab83560ee40d6484d89062132428c85111e54da627584c8920311dc25e4885929e2212429c47108152136047811126d117de3a6873707c21d92076c10106da1d2c048808f0a661cbc06a81251102220c429884d1202232c47f80ed070a151c20a84170bee4d34507538b8c4e19529c4c8ed270f257446553858f021f7a9c1c85311a20e929c0c8ef115f253c457537f874a4bb4440537d910a253c4774941928625029bdc80d0fea28a29bcc44f03154dde51e8a4509a628b29bac74107314dce047808d003a0044223937181f6061a9b7c7750f5e0b7c3d9536d944a2034524536ba6d6200c3f48a28a6d7289c3fb8a5a909f213c44453698bca06c21cac37507290e661ba839893b7276c4e8880513ad4d86048808d26c23bbe9b391b3057e3bba9b3c2a5054e3c329b2ca5714b21fb451251a78582469a9b1c77107f70dbc1fd53618122023476ed16b1dba4d7e156914ea6bb201452b535b8ff2288a18ac7750fb90c4e18983b706294d663308b6d812207c4148487b87d221ea5b3cb6d0b0a2d9a43dc109027919ce5b48b910ce62e3a3dcc93910f50e4e1ba83928f6b1ee437f87b4a6af0ddc3bd8410a6ab1d4c08485350acd4d4e3a6873326554d4639c87b7269f1c3c322534d86ee102a9a3c74d268d276639d87b693ab275c4ec858513a94d2e22f849d074a4bb44754bcf8e9a2f3a25fc751049218bc32941418dfe1c442a9413982820eb409c44bb897e0ea425d53498f4621042e3934787d64d1639a8768a68731bc6558809195d4d061f4813f077a09c299fc3a9076e09c2659cc7119661fb465a533d87d209ca99dc03d263d4ce609f81a30785129625784a50785026604682e7007a02622adc74b0ab54cde1f3876aa66b00fc26553318e9a4cc2999c08d007e0262998c3eb0ed54cbe52c8a490ff22892996c7cf0c2a1b0427e85e684eb091432b426f84de0eac13a532b87d61da2994c105020617a4992c4ff00452e1e9928b87171a15bc5c953278e6a1d8a5e9c3ed0ed52f3e1f6876897972f2c5e98bd70ade2f3a5e5cbcb17a215cc5e64bcb8af216145e5532597062e242b98b84970715e42c28b82a64709343138652a6431ccc3b1531f811a026245ac95711694c7618586bea6370f6c25c531985b2026298bc193262b015404e53138a6e1c6a425c84b11794c4600f850f0cb6140a987c6e30a5d22a649088a8a61b168438d530b8a1e0c62984c6d50cb61a42983d2d504fd22de4ac88b6a60b012404f530380aa4c0617e809ea5ff027c96ad2d5116d4bf62d28502a5f7007c00a80af058e026297cc2fb04fd4bde1f592f58e621d9a979c01f002a0b5404c52f187d209b2977c3e5097925164ae894491ef255c47b52ed92c22342975c26501094ba608c81bea5cf22d44ab885ea5cb015404f52e38daa4b86287852ca5bf217c96ec95710d14b6e09783c2a5b3255c44652d7911e4b564ac886a914b251c45252d389f214aa1d0c39f07421262494c92b12514b4622e836f04f210641fd40ed8a661562070c0e101da008a967c47d0f02103a10ec20d043a008a966c3e52597075c09d52c988c206e424e52c787ca078409f4659849a1962962c2450ca54b0e0848566a583017427452bf878e105c24b46258c4a19223acc7450eb1) (ReplayFast.packedGroup 6 0x66441787890366023c046860f030e4dcc4bd85230a4e285c511936b0bba286c2bf8571133203c450c5373811e3ee40c990a89d83483482093fb033206cc25d940d097a0eec23b8ec10c1e4dcc2939417266e5052a0bc7e70ff62952a0aca590fd229429b9c98d0fce4dcc4c487350ecd50464c487e713193b06a06920d20824fec0d984bd077204ec25d808f0c1e50440c990ab011a023c2838ec0a827190434a541183321e247dd878b1f821404008844b01e21a4c29084c8a81b4fec0d993bb0976501e1f183db07ca06cc00f80110122500c4b8897512ee112c21a8973044e25e40fe8279229d500e0468011002e02e42918086a41b4fec0cc920d105e06cc4db896f0a4e270c3f487fb1392271423b83e709794eee048847327754fee906882f27f650064db93fd8c2a41029fdd20d0366023c04688350c2a186c820818b246b270c3c48501089626bc3498677245948ae225897287fb0dbc1fe520d8366023c0d5861503663f142f1882f03321efc51487e7144a44763a6876a9f8b023c787c3ad075206a23dfc08f0f7d20be0d9882f0332200c3f68f0f0bc629540d985e30a4e2632787c82f0332200c7e289c30a4e25ba417cfc51e1e06cc047808d0fca18540d591b7241a2724417911d2447023c30a81ab078e0f4c1e889b3138a263c39b8bce905f1dbc3a3808f036618540d591b70fca023404888ef11d6253c4b0894d12be1f0434c831313621a7c4e1882f0a4e14844e293f513720f4c38f875d030e162407889baa41b46dc3f293b9103626d44e2841b0e8a0f4c38f849711de47fe4a7894d0eb546de22e8463136a4ee44e4511d8316105424b50b392c2257a7e2d0410c2a06d478784850f1206cc280808f011a007c00880910332200c3f687ff1f8a02e429389a514a229540c5818700f21d341f693b901de1d9c22c87330d1e08b41774fc583223f149fa4f0f8c1e3c3a7e2c98d13121d3c5e94f0f9e1e410430d8fc4a083023c82090ad03263ef2820c08f032a065c7b44fc58332200c3f687ff138627244e2874f0a4e2f4c9fa4f0f8366023c30781aa9ccb12149c98a491b1f1d349934765a72628921f5c74d07d61d926c6c19d0291362e1f292cd1b130ee425e48bd940209e44f447c583be12ea1fcc1db097506b6406880514221a2c50a419989fe023c04684fb01223c3c85991b71f8a06643e281ad07f236240ce922b0bda4ee4a01904103aa076c0bd920d23fe0aa41fa809510ce248445e82809b13023478793fd1b121f140bd83f89b131f140cc8e65035a02448db808f2166362c8ff83f5136a11e420547c5811e42cc7e2940124461f140cc8d8f03ba183c29181ab243226e42e089bb0b1615c42c4898f137a271496183ed0e061d9a3e2c193033a4474309922a83333f146c68091236e3624047808d033225bc0d6923512ea0c0417f8303039e178c0d5898d0b92177c3e2898112be25944b0894f11d623549fd818727fe25b408083a507b20f2c4c485f712ed4ffe047810501de06a44bb847b08ea25e495f897aa7f706644b781ad011e073c0d585df1302363c2e0897f243215cc2ba898917a625b291ac19912de06b4047809108fe0c441de81cf0351066604790b31f8a06740c9911d0332066c6c68091236e362491a81d903be25b44bd83d1093a23bc475894f12c223544af83a504660bfc4ba831306221a6424087c5131948d604790b31f8a06749158193223a064404891b7011a3c3c27f84fb0bda4ee491a8978a41b3f1404790b3033206cc6c68091236e02347878d8905fe483491ac3f523fe05ec9fe520d932e28341e8934a9ccb06b44df93fb012246dc7e289b1060648d46c78e65280e4862732c4eb1f8a140427d8e650a4a13bc02486bf241a191c9ff540780f6263c2c98587138a4c9c4dd53fb835a26fc00889b90992132c39f8d8f2432163c2c889c5131e0fb43b343f9835a3f1404891b7011e42cc04684fb223a064c4b789bf01720d244db81bb131e01ec29483f9280e26c4181923487f302449fd8312869312ec2258435135e26d413c89b108e60d220d6c08f035a50341fc897b0f7f11d425e83ad03510fe60d68fc5281a447404781ab0b92363404891b7216613fc27d93f7131a179c2318111035211ec23f897912ea0fe41fa830304f21efc8ff897312be11444b08977281f23ac95f540d839248640d68d8f130625b42c9858713124c9c4bf516d8a6a15a20d6c1cb035941060468f0f005a05d482041ad835a0644047808d012202e48b69235280e502e23f831128130ef40d45407a7f63f1428084fb0d7e14a432384eb09e64834a02c05527ff135c04e93f991f2251c436516d811a02e488e8fc5012246dc787801f00221a64181831301422804435895910c24ffc14c82a5055245b48ff844f08aa27e411381bb00f226520d6cfc51b1a02448db808f216613fc04684fb035a072c88e81ab017217242f381110352116c23d847508fe4fe491a8303141227dc5038a0113f21dbc3e183f50376257c4ca896100f223ac4e683cf092d4fe60468f0f0a0213ec9fc86c0a807488ca00c08d0a0e3c3a0d6c1912802255c42f81aca8033f1404790b310d22234919c09d000e05220d6c08d1e1e023c04891b7090621349dc8501003e004400b84fb039606b40d480b9075a4ca425e93ff05320ab415282a92466)) (q (ReplayFast.packedGroup 6 0x1d3c0d981990922178c7e2876b26d912462b884910ae24e9c07685230dd620bc456d3c1135120be2b893a70a461bac0d9940303320e143a7882f27924bdc4e2482f833206cc047808d036a41044d2860f1012061c4d38767a64e4f2a375c571274e26644db8a1720824dcc2ee857f143515c60d986eb0bc603b42b888150c2a1d5e82089c68ae306cc37585e3070a1d3c07681990eae271c9e1904114ae262c2ee83ed0ece453c9b98a430e6a28cc2b88a3a8eaf06640d986eb0bc60e143a788190eae4f244e247578eae1bac1c2904126e61774307882f1482202451f482f8366023c046882f1312453c0c38a3101e215c451c482f90124f4c2be914f145d1d5e0d986eb0bc61d3c076808f011a289c4db88152082177440c93731436183c5128573143203c40c346eb870a06cca11438581da06cc04783851026207c5138a4b03724fac9c689c6870b1d3c07681b3011a004400b84fb03320e1437593a7281a3f1442680b90a4a138c04393e30eae4fac9df93f11016268451e9377268a48023abc4fb002e138c50e8a1b142e288430384d324011bae0d985e30a4e12469fa897a870b06cc1c285270bc61d3c076896f131641049b985dd1032149c4c485270a4226042be897c870b06643dd81b3070a181c248941f284112460cc86070c0a17fc0d981b9091e202c908920f23ee3b042488181027512461f68fc513890e160cc93a127721d3c07681b3011a005c27d8a4b143a283c500877527ee4fa4248848f06de02e403c914f00c6275c5168a45103229243a2825b1156258446888db074a03f4375939d070a15f42c4813b147a28dc1d383a90e7614d438d83150ad2193427246eb8dd61c943ab92d114164e5c8fb438581a6096c456895d11964e741c28589141603dc51b481987da4bd2076c1b3011a00443c4882f01da22f4a1188f3143a4ca49dc93f7274202e403c914f27d2275c40c81991cca132240cc3cf2772283c20d87e51032125c52488ef0e8a1c7c8ff5329917a20bc4798a1d036603b4a11878909fe023c00b84fb149a50943f681ab1f8a04140d481990bce0eec1db86d9283a20ea479c1b3105e03b4a11808f265220844799425917a20bc27f84fb137e17b4820542389f614a48a7852ea65303b41f281b3265122f607681b3117a508c1f29329897a11dc9945423836603b445e8199100a1faca0f860728434dcc4db541f811e04143df81a9090628a245ec0ed105e1e240d984ff011e005c27d88bd03563f1408281a907760edc3e984750bce20ec41e86d9283b04fc3b487030e0215a4329937189e6139245ec8bd01da20bc0d984ff09f602449b885ed283e453c29486d9062626c49f785fd245250748d7541f917a25baa0ec3031f794dc645e80ed105e06cc27d9371229e14bc9fb8821136d453e046914ea6e313ec29489b90db24e8440c89b1138a48d62c793ee917b03b441781b309fe023427d81b9208217b476088bd246a25ec51280b900f620642945235905e03b48208ec1037206cc04693730b1e22f44bd8a17229f01ec05c48bd89f60f94410813f0a5201ec29740ed905e02449b880ed109a4e9c45e914f103a48d4189941d036e15bc4ca541d81220c4c4c789c513624d862c993eea46b4dc441780ed109a4e9c8a7881d117a1f3c820898f138a164c909514f917a4dc441780ed109a4e9c23b81b3033212f43fe860707ce4dcc4e248bda6e220bc076884d274e11dc9dc81b3003e00440488a0f137e410491a87cf09764eec25e844b088e0f8c11389e9117a282c4eb81fd229d48d60488313140215be8d88fbf060648ba076d371105e1e240d9808f012248d424181a9077a0c442b789a1147a28040768a1d27f61efc40e93ef0b022922076c82f01224dc491a84830366023c0d483bd062215bc50093b9141e28f44d08fc503561d3c3c4808d27ee106c1e880b900c64d148d593ef23ee22f43e784510332282c73280ed146d4d162c0857514924d1451b456f81224dc491a84830366023c0d483bd06223f140d5874f105e1e249b08995133e507440281990f9e4fbc2bc856f134e4d144ce541d8122120c04781a9077a0c444ca899927f61efc40e9419a7de15e44d35361a46a4dc44178789036606ec9b093fb27de181c2c9857b0332290440e8a1aa7df02449f753fb9f8a023c0d5874f0f9e06643df876b0ec94d860488483011e06a41de83111f8a1404046801f002213ec4ba89f90172483425a85290896111c03e8693044e4d844ee5235a6e24ee441781b309fe023c27d80910bd24e9c82093fb137e263c4de89b50af646ac854834907ea208491a91f6a6e320bc0d984ff011e13ec9b885e7035641044de89bf131e27242bd85cb24214dc69b89329105e1e240d984ff011a13ec3a993ed0bda41049fd89bf131e02e4a0c941b8a5220dc27983e70ed21c0c2b2541981221b644188313138a26c42c993efa3563ee41819216a7db023c23a811103514dc64178789036613fc047808d002213ec00e93a703563f142f3875327da20ec3b487350e6e171c9b853ed8ea606643b5932ea74f4e9c50e93ed13414e9e9d393ef13314e9e0dd93a6a81b4fdc4bd53fb8366023c0d5904112dd4ca641781b309fe13ec0cc87bf0bda41044df87eb1391483623b882109793b0600f8011002e13ec0849328905f3b04906904127f6) (q (ReplayFast.packedGroup 6 0x1dae23b84b68adf1dac4d84349928e21620ccc56f13160d240cc85cb0f7f26243fe89828b971d3499b456f83be0d0a1c2c6d506250d261a184ab10a614040468091131625e40e6896f0ade107c210897712e60bac17882210d1e20c44c48385069115be4b784ab03be13fc04784fb214e3ed41c2819d131247e440e85ec870b1c7c3a284ab03be260c42989790ee21f94076808f011a02440eb896d01fe164c1ec875d129625344a9895d129e24ac4ad89271112048c069818d0b5a1e5430483f5033a3e8a1a4c08f215d0d0e28084fb012215bc1a483430b9620d41c2831308e61d5e188824d0d750e160768f7d0122440428084fb0d820e122e5c34901da0244880819909764eec2e584bd08e225d44bc82792455172e1a4834307ce50444c543498ade0d2423b8823097a0f941f19402869315bc29380ed1efa0244880808f20fe140427d8349033a445430a819927761b0488d83031412281c3f48a02869315bc07680912202172c30a87bf0691172e2b785230a4e03b404781ab1386271c4e489b90fd2066441989c5222216542c4857d131e26ec9aa89bc8adf03b46a18f7d01224404047907f0ade1d5c45681ab222a06744e389bf13921fac2e58199137a22f436c831322360c0c4d848bd915a023405c84fb28351d5e046856f017213ec3ab84f50a511d9e2a185c68eaf023405c8011002e14943b3456f81da3df4047907f0ade067488a88ad06874ee423b80ed01224404047907f011a3b4c00f801112f20fd4887844b088e25cc13c82a512ea43d41a182268adf03b47be80912202023c4b781ab0f7e15c445687cf070b25d4181911a81db03b42b7898b070a06cc22784bb0eae15bc1c284fb105614ba3b5c9af04f226d23abc56f070a03b49e6898a8adf0e142b793cd0ade0e140d9808f0eae06ac82089bf0ed620ac0cc85ff0c0e48423b5c08f03660e142b78757035641044df9423131e4de42e289bb0b0e484a3abc08d017213ec3ab852909e622b43a78477102e1dac18a48ad89fe13ec2f693ed0bcd1dae28084ff09f61d3c23b87cf097a1efc9dd83ad075617a435f85690e2a19523abc08d017213fc008801709f620ac29287bf0ece17b22b7c76b115a15bc3ab8385090a03b40d984ff09f64dcc4e393ed27f6179a456c76b0eae06cc1c2850109f6149c30a84bb2776501c48086c08ed71d5c0d9838501da02441898a070ed6149c30a8a530976501c25e844b086a11dc4f88a1514b609e434f91b48ed703b40488313140e15bc9f74767a41a0f941f180868eaf03b40d9808f03561d5a2b7c0ed149606cc1c28607033215bca1189a9036e15ec4e393ed148515be418852514ae163c519438581da06cc27f808f09f60e142b781ab1f8a15c43b385e70ea61dac5138a4b140e124452d87f9131606648a7883d10761b64519876927de1cd42c18a3a909b4f144af48298a1248b240cc95912651dae1c281b30ade3f143b3876b0332023c27f81ab09f6179c08881a908f6116c2b885c9105220fc40c85250db2213445689f9144a48d450b48ad8ade13fc04781b303560e1427d87670bce04442b88fc5037622b44cd8995246a269a456c13b242622b451880f10b0628e2456c58f0b0a03c4515484d943a283c5008a49149a28b43b993ef0e8a16542c487c3134228dc4af813b01ee2584a078a0a903306cc04784ff035613ec2f38111035211ec22d85c91f8a260c4bd898d12f206ec3a3877312da1f0c40c813a90530e140d9856f1f8a1d9c27f808f035613ec2f387530e621da23b5c7e527b24cba3b3c1b30ade3f1404781ab070a03b43b3876b0a4e18540cc882927b2213452a87f314a121363fb88ac90534dac529476b81da262c3b5856f011e06cc0d585df0ae23f141c2850109f621340cc8829104a1b044c4896d130225d42c093ee909b1f949ec93e08ed70e144c6856f0366023c08281a908f625e43b9874701da262c22d83bb035617247e2813b0ed61f0c40cc95f12c223ac9ff476b8fca20649f04767836615bc7e2808f03560e140768a2714521dac4cc810503520eec4bd86150c1e06643b3813a8ed706cc2b7857113f2023c0d585df14360e1428084fb12f6149c29186c1142e15fc9f74571811e0244a05456f870a03b40d984ff011e023427d856f033215c43b58a27136e28a482085f10c1e1d4c0c3897b0ecf149c51187ef144a20643b3476b833203b427f84fb0ed606d482085f10ea6213452d89ab131a149c40c8a55115b202452c484d8ea61fcc3fb884d0a4e2694529881914a121363a993f5131220644c5476b9392271c3f987f7138a270c3a688190a4e4fd22b8c56f03320e1427f84fb0bda41044df89b70ff227222b7c385036613fc27d80910ae24e9c2f6904128461b64189856f136115c6a0080ed0366023c04680910ed64fd42b88523036a186c4dc89c7104a062c4e284570f4a16544d78f05105f46ac15692148ed71f9407681b3011e023430a861b2082488c4e391b7104a061c0c589c501a603c40778415137626cc24b87230dd74e249ea4571a7fa263a1c2c0ed0ae20e1437593a7102a22b451346eb870a15c43a780ed0366023c04885e303563f1442687cf06261244408876b0dd628744fc936114491dae04883131342267ca0c89948dd7024418981bb140228f49a293ee89234fac5134385870a) (ReplayFast.packedGroup 6 0x515631e86950e76133aa29c0f9072d514639d87b2a89f23dc42a544d8a720342a25c4f100b6020aa24c00504fd511e3e785e6a88b042c0878022a8874b7404e5441912621bc04e543f817e0522a1ed3070145006600c8082a87707ac13f53f1858e4fc213dc27b013d50e628a92fca86f1324a1ac73f0c890826018820901ba50ce31994318a86133aa17c05b004550b642a88f709a950ae17c92ff263150a62a184c8a84f0124980542589fa1aeaa10c7e310715066181827e91c323844b454178086133aa0ac63b0c861c6a097c12f04c14f2601c93b180b613c40425391817e05329b3c0430a9e133a9a2c04901394ce628984e2a65b000404f4a1b8cce28ec50d8292a6330be414052bf833a3634003809ca4470bf4351426184c209a41e151b58092217c96e809ea203024402d9418a083009c9d84b838a2a488a51fc105267128663f2939092bb1f949ed495b8a2a4cb24acc50f2081255e28a93c8929f02444cc49478a2a28624a1c515236924e6a0b9414925f0a6c9b347c7811a4c623a5c593170518963a486248c971d2432546498e9219222acc74b0ab11d763a2875c8ec31d143b0475b8e8a1d6a3afc7450ebd1f0e3a387c28f831d1c3e343818e8e1f021b6c36d07010e0e1b68382870f0db41c3492b88ba4afa490c377220123d6048934491d3145451f48e191ea2382459c8f51165222e47a888a908f253c42348bf91d222fa44bc8e9112d21fe474887e90e723a443948a392b2228a483c92b120d24664a1892e921b25744ad48dd92ba2372473c92111cd242e49c890c908b251c42248f9928e242a46bc94711f1210e4ab884291ab255c48c43a591ae0e92423c8d507490036423800c909321240064845908a0032421c84300194f7e04781aaa7171d449ef49778a7a25da18ac74f06294cae3a8938a97a71d345e953218e9a4c82991c74d26554b163a8932284eb1d4413a415b811e056a14ac09105290a3e048828e8fb71d3c3ed441386ee104a208c37708211f8e3a787e28fbb1d3c3ee440d86ee1032149c09105250a5e04882968523024414847638e9a1d8a3f0c74f0fc103461bd80d0872f0dd41cb46558ea2195232cc7510cb119463a88650a5871d4496246538ea2194a32bc7510cad07e61bc81f8a3f31d4c96145658ea615922b6c7530ad9159e3a985668ad71d4c2b54a25812247e2386c70d144946de23091b6a6b30b3c9ac491f9272247a5b6c2c316d9507e022854d283b190c267541b8a26140aa00c59d2801506601b81f1004524ee490893aa8231ef4351540d80ae5032a07c4a3061a0da2a06c059078528ee0488a3aa763287403583d52761022e014811d00d50226044800f0115502e39c87b0a7e30244333830b0521251630d852e91a7047c30181c68df7013c9f84231874a1bec4a288d2845308c400a8228a80f14dc2d554018b361c6a9bbc84b112923661d288f511b1443e41e910f107d223e4ac888e913f4ddc44f53ff87c612d28fcc66923f14ff642b886192b221829fdcd991b360f0a9fbc21904dd4fc608f84ed00d54fb602284caa59f0ddc96753eb80c2008a526c09114994f8e3bf87dea7c30f949b8813ea77711d49dd81ae881f0ddc23d840ea7a7047c03553c98c2a23ca9e2cb0715fa1fc4581516d8ea645b29e1c377081d4efe1fa910aa7770eb425a45698ea615a289fc78d0f2244fa9cfca590379223644680d912ae21d29cbc48b066d4e36046938ca7271234216538d859a07c414a4931929e24c29c2c5350e354de633386c08673095419c4a518be6070a499c93312b229429bbc93910b521de4ac8876a6e74b1c1f29371877212d29b2d3650b8d4dae2a6854925e94d962a693618a924bda9aec5e70ea604442b44879928e21e2493d3ad124d24164a78904a68b19a428153378cd619a438d5329837a4c9e44689571131228647488a0a5ef140c97ac6650cc61c6a968c09717d548d624581c2a45702fc06b52238b3228fc9cf85eca41b023c28151ff8c3a14aa8fcc1f7052d286630c8a18a36b1f642f6514f806e04d4133808aa2371f3c360510f8e621eda880c77b081943d633382cd16d9429e0f88226a0ff0f9425a50418c4223ca7dac13101053b4e27a899e9ccb0b3499d4d43807a07c4166822691cb24e44724a599272227a528c8c3066d24464ac8910949b199c2814a4b87ea2bca522d399044d290e2cc85ec947f16643e78a3e9483166451fc6110bd928f639d87b09477199c14b4a3397fe025c5824a2b8ea61d3c2f84a298ea61d3c2f34a2587661c5c3294a2184ce021a50ec02700d9224e49c8892943707c417a4a198f9e17b2505c039010d282602d937093930b5c1b049b386f60de401149ab90821ac441d48c9924223224cfc0430a9e13224ccc6610a0525f6042808307d204ea49ac039099517be49089348bd717bc27b85ea8d5f13e427e85e88d4f1abc353850292ef04342b349618e9e11f49c247df8e9e1f7a4afc0c7004525361ba80ef07be0e5a480c08f01220d0e1bb834291e71b6429748db82f605cc2a948d1a6ca234451387e7145123463f987ff14b5232e9e18a2514ae200c52848bd8a961c6a444c2ff26951da63a6876890d3027442cc06b106721a44ab88548ecb1d949c9935d149120c604787eb875a0ea40d8440ba77a26221a1c47b081506661a181db0331)))) (q (q (ReplayFast.packedGroup 6 0x85c26755dd86f207dca0052c1a7320e5c1f089aaa20300dc2cd859f09fe13dc02d91011366034408692c12801325eaee8c96abd7167c2ce817b0b7a4b3c9e19591107657a61d48768abcf50fc44988650129577627e84f722d71d443a786c4a2bf1d0c1cc4f1985820afc8af4c9d993a47f415d916a993b0ad415891749903577478c82af1dd52aee55d8ab90af22af20d8d445036131fe08580229727167c2cc84ff2bce06c41e0810f0216325c143802296fb012404d4b77971a2ddc5c98b790af22df25c9c5810af6321a5bbcb8d18fe2ddc2c98c80971b2e4c64e8b890b1e2e3264ec5950b2232725c9c5770afa15fc5c955e7877611fc64b55e5864608dc9a555e389fa1b4c34795d710825454af0c3a70ed1577e02a80a2a583193496055dd85720acc15b8edeabb713f4369868eaa5b1c94a9655d9a75a24faaebc4fd09ee57563a8874f0d75574e02a80491cb15746024806cab9f017427255cd89fe0ed4ae5c0611365572605f95c4ab8f0cdcaac92e4ab8b52d464cd2d71b19325e51d8a2506f250025c3cb870e96325664a857b0aea326264acc970b0e32723a5c58d0e96160464a55c38a1236d2ae0d40d010d56fe28786d90a5156f60c885e8ab77015426b55b9821e041404155818ef65602a90c0332a4156de3de85d6ab6b12a41b355b38aae56c602a84d4ab5f16940cf85e8ab5b00fc26455ab8cc20a52ad4c04f09a9569e08c80bf01b221d496e9510ab4b08e412c55a38fc21f6c1d486ff27b51d663908758ab430934329539d80ce16549ce559f824e182c445892cab3b008c4d9824707854e069c0849c8ef303fc0db81268eef1ddc3bc850283a307440d7446d88da0e02acdc2fb050113369a993470999566641f883d0e624c8aacbc66716d9565630e852eab271dcc1fe559188e24f0aac7c1df088e12e23b7c76f0701563640984810d620c52ac5c73d0ef64f0c9ab83a908f24d641ca446188c21262ac4c6a70fb9561e22a894cab0b16143ae55838e7a2532ac0c153081d55fe3ff83d30eba4ebc24c557d8cb61a4aabdc7750fbd55e600784e4aaef1664abac5150a0555ce1639332aae31dec14a556f89061f8a3e3c03d0f8d55b627c86af0bce120c3ee556b8f9e20faab4c4fd0d21559e3089446a98f00a4a6355658aa222f2a23c515288d558ea218854a9631a5c34887772961558632f865d0a9a557e2a4871aaabb1e8c2e3555b83d60812aacd2dd1181288631586270046139c272851112ed04ce0998a20aaaf14449aa55558a221392aa9c84b10e2026aa15c2a12855554632d86c0aa771d04a9d554f8ef64f0aa16c4ed285955363199334aa97098c1135549800e01a2aa3c6270e3555162d1866b0a05550e2d185a12a29550646c8954aa7f168c281553d90e6536aa9dc2210729543608f950caa73144c97b553785fa0282a9ac2f904f954ce3339438aa630be413f552f87e20a0aa96c3cd0eb554ae18192e4aa53064ca78c055017e53c2a93c0d9000e01aa3c0c0bf0ab111f63c0847d0fb954960c88148a5ff0c0c97f9418964f2c2c58d84d3164d548e4868792aa43029c170c2e1263d547e181943caa3b065c2fc94e4aa37140ca8cc5a90b4e5452a8bc2c7263d545631b863d0e354c1e18181eb054e4c1c972551380520124a63885525ba537aa46c88f291954460c99344aa1f5384050550d8092539aa85c8d711210036449800caa1313c44cf55078e721912a82c3df072d21fe43f8916aa0707c4167822aaa0314f42b454ff86462ef2a16c6fb009e155ca1654fd8b32171a2afc55f0a8153ee064855d0a8153e62cc85029207084c0114559832a0522299c5330ab2151c47f8902a9ef52cc28154f588fa1e0420653278326052499381bea9e7064ca78d441029153be099940ca9db4bd4a1c54d98a8a5362a75c303294a53a696a80a0a9cf065c2fe94e5a9b6538e0df94e194b221baa6fc1930139537605f80d8a9b7065c04e54d982360362a6bc1f1058608aaa6ac65b2873023ca1c54d38326026aa68c08f0a22140aa67c1f70c61517e320945ea99b19049b354cb823e5326024806aa98f046403554c585220a541208479062d530e17c809ea983212c42454bf8cb6506aa5ec879112152ee1f093daa9730f8c13654b7860e0a42a5ac19d014152ce32f94b18cba1c6aa57c741073552b605f8d8ca957089c115863f072d52a637087a30d25529e26b82f70c8e1afaa52c2a52831528e047859f0a0552862ab84d4a83307aca0c549fa84e52764198068a93719049f6549989ae4fe497254978b3a167c9e154958cc20b2414854938d02140aa48c5a70e35517e32d82db28bd523e0ce809c90fb212c43e548d92361752a45c5571611514e1679452a5bf025496f92e4a91300e4a2554878f461a3a973c02f03d6025497392f8a8930be4a35886b10c222dca248094a90b217c04a548385aa4ccaa40c3dd072d51fe1ee8743072d02ae055947d85c24ccaa3dc6c70f121a3aa3cc04528ef19042675475a5be0252a39c841107e51c63ba87e2a8df11f43c087e2a8db189c329546b85f24b92a34c8110f65519e1819304a8cb13e434854638a6a159aa30c65b28bf1b5c348545581564ccaa29c0450c82133c33081f128aa08bc11583dd28a54b6e09a92daa8bb0c241e1545b83e20a52a2cc4792785515e2ea891f11f5) (q (ReplayFast.packedGroup 6 0x4f94233813b07720ef418886dd0631119e228843b088e115420a8ea3003e004400b801d036607640ea81c912f225bc233898b12f65a1440e8771100a2494306860b0b5e17242e6897f26aa2602492c925125a4fcc42883fb053e126ab46c7110fb9508e0488fa91f720ab43718fdea7cb4e84228843b088e115475183df06fa508c0ec81d512f2007c0088017012200744c5897b2d0a25d440e93e504f220148d586e523b1508e08b808f011a024409d8187020a3b04897856f205247447d4802d017e4afc43a80d69d83183c76053a188a210ec22384551d460f7c280808f011a1a4cb45813b0272061c9d081052d1a02d4a11860f2d2244be8978f83032a3f6a897c19d032644bab48c0910ade26bc8d5968f85724752b46c4fb012225142fb88cb226e3f8c8ec81930add5a2e27d81d903aa14ba9d0c091027604e41dc83bd06220c6405a968a9d470f7c047808d01223bd47518ec513064e8409d81391daa0ee41de81050326111c21d84510ade0c4418c80b50dba5a2e970807f06d54e864c1808d011e3b1475180911dea007c008801709f600740ec8455088e10ec22881d5039214bc4bc881d2d0a262c4bd896f100a09e40ce8f331e5a1b949d08f0493070234047818503b2260c0c653a189fe13ec0ea81d703920764228897b12e625d42f6832d27425a2aac3c73d2b0d5a2e0ea8986ad13072c4a356878f5a1a4a205d3db08155a160ea8972ab070a7ca24498381de13fc1ef817b072e560c3a185c6903b260c011476b87ce20743b5532da65a0252b21c0a92c855a0e3e981a30bd92f4e5e993310111591eb2385d4ad0321cc491567f833a363496b95deacfb0fd4b1c93772b3559ee22584baacf30284aac8336acef00dc1c48267044d59d619a83cf066d59ce1579396ace307ac97c566f8b321434b36404d818203fc0a4404b80960132b36c60f0bd959ae0f58282acd3509c17e9666acc7064c24581192cc5599eaac8334accb4bd4abb5663837a5986a709344acbf00f4171931eac7b1234b1e565d848209cab2dc5550ba959661de826aacaf185c295565587be0e4a099c037026524ee49d809e880f101c147565387ea0a0ab28c7f918bd24ee438893b0d45593e00d84bf09c9593601b94d6ac97194432b870f144a23d41db85a5278524f645f893c9413142c50456498c4e1942b23c92310e60272b22c1930295590e019931eac83536c2ff87bd032e58fe437891f0bad58f63c7842cac7722544258282ac730fd40a6550f8326543c0e1563787ba0e4ab1ac38d044d587617286612c3958ce31f86390e3558c61e6838691b30dbc23388d8ac5f0f7c07b813cac5b065c8d9562b8066545ab14c4030525589e167945aac4b196cabb93e30a05529e02a92dd11ee529c04f553dab660154a9e88fc89ab13b426a5623815e1f1a26ac04f0aae515c26a562180660b4498f561f89de131aadec8f725ba0154ad8809d0aaa56f2b0ec1f108060a5226bc04f09ad586e307852aac33124c30381c6ac2f07c4147561589de1322b09c4f32c2302a4295560f8106138c084897cac1b02dc298560b819e1502b04c6150dbe14a2aaec73b0aa50e7e2cc86112ab904a62cc894e824304a41cf8120a24f0f343ae5119a232449ab03c07907d204dab02c07b03aa04e2b01c03f099d01360269382a233123c88c560188ee57f288cc48d2231449e893849323f957fe024808aa78f094c9e355fd87ca12e2afdc3b9075204faafcc04f294157de1458502abeb0d4c25d55f3804208b2af8c039099d57be2aa95b0abd706749a255e78576025258dc57d1635578e2c687230eb957862df873b0f5d576e24187e0aaab15a4aaa856681eb1d141ec80ff108d039607a80e50045570e2b38b86aac75054960c045099d2f961608be4a3670124ab1806ca34f469c8f682c12379469e15682a924a1457e15482c12145454605b8958a2030aa415a8c97236532069608c8097d30afc156915097cb0aa415d915a97c72f8c5ff8be9082e2fc25f1cbe317d6107c5f24be3883610945f14c97855a469a50dd2cf0d8126ae07b915e80ef16f40bc8076844713fc081c1070206008a03bc17b00ee088c2ce859f192e44040eb884113561b4c50d48598092216404f407780ee2f3c111407784460fb43d087350e66576c0bd817502f201da960c2b9193901de2ce859f09fa507c26384cf002a01dc09e83b9278628ec14a830b05e9088e2cf84fd0b7605ec2de817904461b644ac80b703b6210441e8733259e576ca0f82f5052a005426752bfa5b24b7495f5101a59e564441d4c9789661b6c4204b938da655f2111c59f02f605d40bc85bb0b3257ac64b830b1726088c2de859b0b3a25640ed95e29b2f095470f4d39a96a571443580031a4f218404a4b938ea61d345c38d391a1e365c6c18ced1a4e36bc0ce82b509b700b4af344b1809201546f74223abd6325c185817902f613f4aee829505ea4b042ce85bd0b36088c0ed89ab2bc25052111c4fd0b3a05ec0ba81792bd6577414a8c9706160bd496082231726079c258830f05ee16ec2cd8599282a0ed426d91010ada1da45c38db50a1233aa26dc4ff136613242cf85992b9a57bc26d8769170e570aaf6c10d00454b06af58c97061605e40bd84fd2bba0a5417a85bd02ea4b042dd95ed008a08b2af7ccdb19ae33bcae48cd4abdb) (ReplayFast.packedGroup 6 0x4f9c4218091132e270484d908d05b642a417c89cd065e280a4e0d2bf07ea47424d4d0b5257e49024cbc46706fa28344cb89f7139e26d421793e907a20c8c11b825701fe36446ca92ec879f102c04680110122114417982f1108608841a9833f06ae0f3c3e084ce93474afc1fa9240931b023c0e581aa911306cc9ef93a6879f13ec2808609012a219c425831b1062287c360952f08ce13fc047808d131a0f3c0d9818501f2171c2f183e10e4e268c4e08889144d268e4d189a50ce226a24e0c1b30bc64f040da89c30ce227021f0ca0d132e06d44da43cf8722102c04a886310f2219c425860906fa0f846868a1504fa283450889cf05fe0c0440183ce87c313fc047908303ba05d42e38743072e0f84465884121a5343627f83f5223e07740ba85c7208a150c684c0bf01b9287e047828304fe0c0c92383f521a12636047808d002226340c64889943e28344448a22879f0f3c9c08256911319c43934831812222223e0c0f90b8a05044ec479587c21da2393c08f012249148ea83f5219d0e4668484511a12115404a886711520df410386331096182428080910d2a0e44a52888887230df404a88671152080c1038d0908aa27c42338993088e2784493845d0ee21054304872713de0df404a88671152080c1038d0908aa27c4233899307aa0e4431981fb00220f844c683988e4f1c9c1ea885f0ebe55fc41889490366064c0dd92bf216626bc4f487c10bc627ca1c8c44713c2249c22e87710e4e1054047808d0e6e0e444f7875f2afe1ffc4a581b3121a061c2d687949a1302541be88671152081c0fd8633002234244c6839a9a1318cc0088743099d28661f08737072920c604790cc846308c4024805126fe0492118c845009a030c118460990623e5c01780911f5207ac304837d012a219c43188a9040e18cc50c8f5b26ce141c7ec4a198c6621e40478f6d06fa004405f943101b920c628088311f9211542848fdf0c820b9434a492788a210ec4ef4831924e023c7b680911f5218241be80110c8220c43c488e5005a3d6c4c6c0f9099d20c632085010d2a20c42338011002e085427a8086906318240488fa9011e3db420585011c06009c4188fb9124e26343c48a191f920fd404a88671096566c7f086d50d2608843474a198a020e241c782e5130a1a4c7f193db0a4e4e3c4f7498d924e380c013860901223ea40478f6d06fa23947e482e508aa27c24c2c5010dbe3a8a472c3f5012a10bc47288649063380c013860901223ea40478f6d0816119c1be88311eb60e347e483f5012a219c42f884b11ce4b64215842f0f1202dc7c1848f1fc61b944c28fdf05061e440058fd9028e186c0da81b91341261628082db0d2520c67018027011e3db405f809510c621e406e85431062249e2848fde90630044a3b460981223ea4280829905520a7c1568fc91fbe508c22a86928a671b74aca440b8a66119c04886091a123ea4686840b1f920aa41fa897312f2210c4188970881702443048fa908ce25b420a845112e60ab414f82a508163e5a304c60911db02448e948898a124752421c501011a02441ee821505d60bcc1ca83510e821cf43474759804e46d404a4747828a0272304c4670c1225cc2288759042a14cc3a38011002e02047348027012a217c96e930505f247dc16d8509248920c64b683d5011e02449dc885327ce24049a68479131a25ec4c593f512de25d43f680ff2bc91d1e23384ff011e02441fa89792772214c9f38901269a11e44c6897b13164fd44b789750e8e22243f6819d060636e46a28dbd128e36aa3acc60912e61144299808f01221d641fa8979269a10441d486ff07291d66048808d0c1225cc22882f305d614cc233837d0a02004400b917103d600bc04a886710be22a442592dd0406081ca5282510c66491c04086d71cd21a3c024873d27ce210c1ca8979028a0f6c5be82f706d1182614c82ad053e0a94154860922e2461c8b18455088e4e844c5897b23161ffc2fb89888c130aa4156846712da0a7c921840b87121154223843b071e262c4bd89790ee20f4422e840b092e23b448687930e3e1da44c4440b8fca102a299c08f0122426c2998299055a0a7c15282a9219e42a484690b527420e3c1c490d327b6262422a8447277914ce0478d371a6a024484d8f6d08ce007c0088017003a25b44b98451216a4f942d6853312f622244c5873d0b8620740dd908302ea079c1cb839b10620f8411085c91312261450c8609124e1d62444c96d07a2023c048841b12f24ee4480934d08f226349fa896f12ea1fb407f82f9111114ce9f2808f12e6114485a837d090a1f144bf93cf10ce21944738a590a6610c29e7c08f002202540178509211a51dc86747c58e8603e49cc45338f120f6c24285ad08a2119c4b6808f1eda13fc2a187290b8e17cc9e781df01a6420c0e180ff032e432c299861113021f1486985dd06aa24e439b93daa7cb023c2b744338866214a9d0c5011d831b84751c7a50d25119e0778466930702447d4819d23a124b628391ce924b11e49a6460b8f6a1d922b7c5072191119e1ef808f011a02444c1843b08a2119c7b6909b0c1604ec09c9083030e0ee41de81051d82432c0cb856f12de02d4188460b8122023c4c184672136114422384551d460764b45860b21520a7cb42460b811e1b9486985f70ec9119e1ef80912742))) (q (ReplayFast.packedGroup 6 0x8c60ed81cb236e27820cdc6410d21030e20580b724261824205809106360e441ec823101860a7c19482b903360e148ea423185f2474a061c40b01860e441ec83a501660c6c3048467011e023427d8091046a08c41e7831313ba26540cd845100ce0bc473f8e692c12123474343cf83b60f3a1ecc4fb03ba14a21e7c08d0122149c36a86d90bee0f3c4ee845105e10f3e00b84fb0d621ab499784e524c10e9618d808d012228bc0ed8a1706460ca44fd89e30626114436a82f08723102c061831b08ce023c0488525134a076c51183230652280c1898391004e0134866439186361404046809113da269422881dd03b6072c1ea82eb05e2291c51189c303f608843bc8323236e1a3c440888714064f9c85988b11422569452786b914aa4d6c17fc77304f7173c3e1423b8012000405e40c38816072c0614231a8924b94726886b004e349a061c08f081618241958325016608d418d8091065e066c18986990462030a11acd390eb238a2118c40b0c120c6c1be808d012210540ed89e105d60bc41108a2710ce21c4996419b83b627e2061d28909fe024430b80c3128e0c4c92384ab13f1030e36385f724864a4c223936c809b182404a885f25ba02f4004804d0476027a026c609017a025442f92dd25b20024005814907a201340c98191257e0dc411a8609017a025442f92d9001605240cd823104f602440618d7307ea11446ca40c3881602f41b88609012a217c96e92d9001605240c9804d033608c413d80c307a21214423938311de220409382ff07ea519c24a831b08a20fd4304808d0122268c92382f10c2e1b541a2d36d06031cdc3ca42ff85fe024422891b885ff102c048848d016e46aa13dc09510be4b64005814c846b027c27f8091046a4d2c6b98dad1a8e36fc18189471b7508d627f80912602530c8eb91d1220a251c8ec4231881602f404a885f0c124afc96c800b029206440c982350462053211ac4ff012208cc11a823b03da272c4ee91d1220a0d14188831303ba250a118c3d10816182404a885f009a4b7496c80bd0012002c0a4819306e2024406181dd13d206b41188499093a0fd44e093010856475a118c371001223bc423827b1ae506b63f28805101627c44f7873d2975030e1e8808d012244146a38847270623bc440812700c602e41fa831b092902f604a886310be4b6496e860908ce0e440d689930186105422a8447124e27c44f0836f08ba1dc41e880bd009a08c4003804900aa014c17f8389071e0c040c99525135d0c064f083d1024e2204427938311e21d1424c895d13dd0bfe02692bf07a2023c6ad899727060e944408907024e156c0c981bb13ce26bc2ef89e88463249c3048747108905168a9838d205102f61b784150c12023c048909b1a6e0ff484688df071a400c0a28845017a211c17f809e828b01440298846818706b42338993012a18241be808f011a0f3c0a28185031603e44f28231018642d48418301091e06d40dd90d3135e27a430881aa8603023c841886514b2219c473860906fa13fc21887890b8e17cc0e181970c1e432a061c09510be0134061423187aa0f644e589ef0e6e4c8a026d2d90099030e04a8867109608c4047808d031616b40c280d310be4b7406181232a220492118c30107ee09f2061c88311fe220404a885f25b24b7443180c30dd21bbc394938311ca0bfc02994d3223d030e2a386f50de21bcc37c80c30462014c4224145879e06b423389930816025442f92d925ba18240d981db03ba072c4f089e9135e46dc1e880ff028a20141f9842f024e213c4788499093a58e400394c2885f0f444318049236a211417c80bf26fa12721f9c8671096023c85a841b05050516233899301fe0f440d9885f25ba218c304840b06fa023c4f893e713be0dbc0a283f3236a0be405b90a887e734dc0d98e29024e02c444090a92706014ca61414586de03fc47281451b2a26a21e7c1ad08ce264c205809510c6217c304808f012235cc6b7909b23724afc8e883cf13c20f4421789df07e6106c4f888ed0366072c4d780ff028a26a642280491a1923b6047808d012244140c581bb0b8627a2217c091011e426c27f84fb277224042f689af03ba064c88243cf812246e4047909b10ca296443388e70c12102c1be84ff011a12140ed87c5086244140c58789032629442e341ad8816025443388e70c120df4280808d01220f3c0d6848506a611141758221085e46e48d58431144e1e2417e868f23ae1b4c1fc442f8816182404a8391079e06b422289a906a60df450f819923ee1e2447241ad879e0e4404a8867109618240488451085e26a40d691532ca645c20d6c2db035a23b2686c12700a64dfa513c8e71192140419b947b086110ae27f809109161234882968923b106b6228886711ce212c304840b06fa13fc27d8a1f01da44448fb81cb03ba0fd42f6842b04fa4ee49f78a0f128e06b490c4a1f90ce212ca9849a990ce212c04780912136423416d9531215110be22888671096232442f8609011e02444d4899704420b6c21786c7143e426c85492f905f2434419b86d3091a434a50fc8671096217c95f89c123a254d49084997a11a4afc8c1442f811e102c304885f08a226a44c6886711ce212c1be850101221a3c3c48997085e0bdc4e0827f2135265e43388e70a021a3c3c4837d011e182442f89a90862) (q (ReplayFast.packedGroup 6 0x11440c580bd0c12102c233837d0122025442f92dd013a06440a2812106a606dc3088279274e1e24841910511ca447a0dbc08f225e420ca6d90ca828b44dc0c990d28243023c04684510316210c048940305e21e8c13c4101811a004400b83570172149404340c3817a01342808091028a030c08081212492476422a82a5055a462ca09929682430244090898501220f3c11886e501d904868dc8391055a1b849224101882a0aa4160839123b21b848ea40c3828a02f40268609011e023406184150316040409089df036e278420d83d913e106de415883504f1048623384fb277210cc4808a410469040620a808f226e434c1e8819313be24044d740c3817a013430480c306be06dc9248447020204821afc08f0876447c85a8901032626ba0dbc0c3028a01340db8121088e09e20dbc8350201030e0a280bd009a4f9c22a80c3249220ac0904145817a0134233808f011a02440a2835f27ce11540c5838f132627a44ef83d92492447c09081b7102e26bc45681aa87b3023c046818b07a21e8c284872687a3023c04891d907ea434a1c7c38f05520b048ec87a323a90e3e92491b90f460ab4922435f828a0134233850101221a4c13c8415088e10ec090823109220d7c8ea8677144626940dd8a4686bf013423380910a021a4c11893a71f8a02f415282ad230e4a5c1c78769108109ee1de8318846308c48824121817a0134233808f132627a44f089df07a206ec22e9083093210bc4778027005a2214090427989fe023c0468185031603e42e34231855a44ca0a2c04d0c12102c2338501011e030c3498231082a111c21d8101028a263441882a5055a461c89990cf25160e341f0905b04f257220a2c0bd009a023c046809104f60ab415f814523b2034c308818684f702f4026808f011a02448ea9297054a18448c3838d030d04963b987c2820302f4026860908ce023c4c989f113c2277c1e8845d0ee204944d781ab0bbe178c2e489e713e604043e1896312ca25a446e890510a20fec2ad9449092d04964f0846713260f4405e804d011e03fc0da9083093210bc4778027005a221409242318a0201340618693017a1824047808d031608c41ed843307b209ec4d7835f21a6420c3088345832e432a13dc27b06be0d121ecc08f035611d430884b886bf44bc0c98611226d0d164e189c7136a19dc3934231811e0134046818b0a02030c349840b08ce08c4308898d046a09ec89789b71386271c2138677248909ee047809122be42d211ac08f132626bc4f0912f036a420a118c0bd03db142494b40c3811e023406140bd809a102c047808d0fca17dc0f680bd068a232c061c455018502f6205804d08ce02f40f687e50bee02441188765265e1cf49f3958d0eea11543d8827b046a27bc5248a05134e284c0dd8279220909ee04889e10dc60e4211ac091101627a45008a0f083209e48dc42318a4e102a0f6c7e50bee0f6c22387e5097612e41af8477127206b49e68a5714a61fbc52d41ada6f64f5a05ec7e5017a1114afa40bd8fca17dc0d683570a4e02f43b28453108506b63f285f7011e02341a288cb08a6030e2e1818a817b023400880170172500c13d8086809b102c06181ad07e607740ed8451009a0d144ed8357273501360d980c3035a102c1f981dd13ae076c4e881cb08ce26441e889ad01fe182402680bd033a567a05ec08f016638a2026c40b018606b41f981cb03b627448db89ad03ba275c23389910532023c0488027017a013484d41ad83da08c40d683dd0e82086c0b9839483db07b406181b30816119c4e5899113a607740ed81cb13ae27448db83d1046a0f6447889290a0e09ec30643d98816126413dc525068908d620a82a9086108c61d281ad8a1207b420584670a0202440ee81db039609ec11a89e3132608c44d789e913c214940d686911d0602f48ea4235881602dc1ec41ed83da0fdc0bd8235070b141c73e423583da05ec20581db046a0e14275808f0ade009c21782ad054a141c941949b230108d60f6809102f624b20f6c38507ee08d4061840b0a02023c04881dd03b612540f6909b1c9a46e4013842f07220aec160835d22a64f748ea442f88ce264c02689e083db151c4f089e9135e119c4c9860909fe023c27d91b7035a10bc05e8e29033a0fd473f89df277217b205ec3d101fe182404780270092025405e804d10be0dc40f68d3725ba4e0c47594c3259110be0478e69085e42d22a3c40b0a0202441c882ad054a0aa41ae924527ba45c224ac091139602dc1c84431935a13fc04784fb0122426c8dc8983083217b49dc89ce870b0fdc061840b08ce023c048829908a2210c4c881dd03b627441c2909b1c9a10be013804c870b210c20584eb085e2734304808d01220e14218835705e21b549f7443189d613ec294442f811a13ec048833f06260bc4215c6d50a510e1604684fb01220c6c17c82f1139a0e1429443f7846a13ac2338011002e021c13d83f388a2210a13dc40b03ba0f7420580b100c606cc23381db07b2264c11889e1135e27a40d683d10ef22204445884f216625544788499082a09ec4ef841b13e21cf41cb80f913ca1e54af189ee84f7023c04893b9082227cc3b6827a87b31404048839108aa05cc1d28695105e0f3e14f968e874b0f743a0821b07310e461c8829f055247da1c8d1ab056a46e211ac1cb0815) (ReplayFast.packedGroup 6 0x55fe1858a3aaa8b047c434537986164de2aa0c3f50506002c0a355358f764f143f987f9165554be2e287b6aa4b23dcad4551786ee0de414b5505a8e6566499186ff0fc553f625986e506cd272625489c8a9d3006c00a8082a9cb1d04a8244e780b6139aa69c2652c99533e6668ccb078552ee12f830706c114ce05b8532a9232cb40ef8b0490d3012443446778e9e19da299c50f0a650f8615f83e0a8f71664ade54778c2e1ca29f3c4a927cd516626c8b86a8931d343a7883ea8474c548bd43058092217c43192dd0692027404f830500d5500e3729402a8371cd45e7541382620222a01c0b727dd3d6e7ad815aa7df188429853e990da235cad953e785ae0daa3e8c30d0fa219da820c2c306c50c1607f846b060a41029f2c61b2b7d2de65bd8a6b0a4e2de29eec60f29f94f662fe91f681870fd406153d78c26290a9e7c493038d4f362ff849303894f061ba80fa938f1b3c4e353bd849a195a9d1c59f02b54e863358290a6bf0afc9af539785620a7c8ad5395823a03629c7c6130b32250a9c0c3f52b354dfe3a9874f0bd54df640b8314a45704641bf922aa65306549948780a6f7046c0e348c794b2231a9adc4770fc14d2e3d09664a65b140c98cc783082128be517871aa5ef0fd47cb52ed83e618c2975c3f502954b6e24592daa2470bec89152e78faa1e1a96dc2fb053a0cda8dac021017646d2930c7cf0c2220fa924c425086149160658022a4830dd41bc822ca44708541ee8451072548660c182ec850b0fc414251f78aae449a18fc329063e2efa455d38311560962096c2b7272d04560f891f6818b04b40628114a3ef0b2c4d251b7854e50ea891c29d224546d60a783f11475037600580dca2ef07c420182cb051d223608c8781017e22328afc29d07ea566c9bb8f96a24f06542ea512389160fd419b80c3118136fe2d28dbea23f11d425a51018c0a43e624781c292070894481438b84c60e2c1145081a10245dc154915ca1030aec15291c09fb30b7c3d686969f931984164869089d31d442744fc585be5a1a7dac68f09fa171a7cbc19502951d9e2f987669f2307c478c4f5b8b52524278cc29528b20a42701c22f087a1a526dfc0c702b536f63a083949b772b7c34d8ae686cb1d4c08883c284e30d941b383e304e136e6082813a9b5b0e34114412f816204ba510c709144102f618180bc9b570a74b3e4d95853e4b9a6c8c6cb244510c61e684308f831664b36445588aa1f0211dd321047535ce30c96829adf009c04a4d5b8052569a6a3c4152201351615c8f18992f0ae464b474b822e1d2a5f4c2c117d134e61d995cc80ef187c03b4d3787b6563a69ac7232b09074623f81d09a1b0a8498c495b8db2256a37ac0b50de90496234812494b7029cb154a57815e545a52ac50b2c25294e392963094a31434b044a4f8152588221ec43d2b15291e23495928f8b111c3e2442f889210ba520c6612c4d28be33494ce93570f7c4d54a27821245b24bbc75312ed287e27c8692942f4b5c0a74a1396822c1c3ff8b4293e712a41b549f18b3e506a4f3c05b09e624e24edc50b1395275e05b930e93a7143498749cf8a1a185c98749cd8a1613cc29649cb816a249a4e3c493066d270e2398316935f02cc4d749c191aa175a49cc037127126de0598924936b4e8c35d49af8a1613cc8ff49ad812255124d4c62725852696020963493471b7c3494997814e1f1a4c8c4f11269263627a8934930b186c294412f930a020c0978084930b016402b92db04c202224c1c2c507fe0c24147496985d24c7a4aec6ef037e251e003889b10ee036249cc0b525d524b62fe85570ba924a6307852e924f1b8c2964925806a3ed2490c5550bd1241e1f693da920b046c0df48ff8a16138a478c2fd2b8923b6054803300b6142c279960e914b229445c40e381c6008a2dac5b50a05239602494da91c323d438d48df85ce1a5246ec6670525222e28584ef0a59221e2c98a72910b529c42a48838a9216cc97b48818dba4b82421c633098d20c607c8228905f02bca3e482b8eee1eca3e1c66105211e5601c84f109911d6627785288eaf0954024802b0e6e01b23a3c1970bf2591a39bc85525ba530a394c50d0a5d1c9e0a094508df314d42b246f58dba13d497046f385620252378c1eb2a3d1bbe0cb94e48dd31434b2b46c3817e59fa220c441051211e449046bd88d21dcc1fd86b191c20e0233bc6c309f21af2218c431272a54b2312c621015a14ba306c1090275182618595968bc742040ce91228bbf1cb49ea455b8e8603dca824547847a1a7431244958e4212461eb875a85ff11a417f446781fe5502229c50109f602443ab8312886714248fa44318e4a0e0a217c3db08171cf41ca43f7904e0f9c9ec43f39f8a041409f43e1855a3e421ecc59307a31c9489343cf8e621d8a1c7c08f012224921afc4810fc109e623c86c08477007c00885f7266208b211ac509252908c627a949a836f190411741458a0e4a12090c08f012211049ab41018a0a3caa061c8b5050102f6a749418809b023479780bd009a102c047808d018611440c2818b01f20484013802f036e0514118846708a2210c080808f011a062c0488a1905e60bac8b8915323161e8c1a983f504f220e49dc85e307c108c61109366828b38a40a2908c836f38d487c8145844257c2090c0c3053208ec047804d011a))))) (q (q (q (ReplayFast.packedGroup 6 0x286e365967892e7408c7ce817912e643f24bcc6cb025925ce4b984eb0ae125ce0c99513151213d472245718a1a586a090c57122d214540908ee90dba24a48c7882f2e3d04860909720871f1b7444541218a2a196c0909091011e4bf2090c57122d2196c36b81210d260b248ac82df22e614540a183f528c225e41c78a1a824325cc2b8916905be45cc164915928c2023c090897907ea42424b9cab312e65186b799704956715c48b486d71aca358414c94612afa2accb1387ad2e092ace32d851501225c2a2b8d715231e15c487e8ab309fa168c2d290912e4a3ba40b88177204645cc05f97292e4e45641fa9639112a239cb1e895923415c9e55984fd0b461694b928ee90ae243f40bb9715231e5c9cb96c2d52e3d5cae9a889d9099d5c9eb93931eae5345cc14c829d263e4564b93c0151e315c96b8a9704aa8f16842d184fd0a2a1f3c3698b930d221aec3cf9546956714542b890fd2e2a463c55997238a0e3ba2559ca4d22b20c6c046815f02ee140c84891730cb64c641fa829d05da2acab8ac57121fa05e42b890fd2e2a3ba4b7997218a124672b8ac31b012202348ac8ee9053e25cc0bd82ea8ae35c542758571231e13d47229185023e3e749e790912872196cb8fc505233915c62b88f9cae3b181c56645718a2a166452691590ae255dc33196f3233a5c74a61946b009245ecb878e44ae3b0be415088711192271c4ab91a08ae306cc18d808f1f3a424417c819312ea15c44b7571b811a56b49b5d36b2aed5c6617487a517255c5e0198968ae2b1454971852b233a183c282918eae271854adf5711815e2202b87c991286a1e52b86c6d50a5d5c2eaa18502ae13234c8c2570789762ad2b82c507231d4cb6208878526592aae04b8aaaa8af09243178654a493155ca2b95b087971ffc92440d5879603541c35703ae065c1463587f7195d5c163fa880d18f15c0e40488070fde31ba1c6c041071a08bab80c7e716095136a9a8b2e82a30ef41d5813c8217042c0a880e9289931fe0fc8c7f078517862f085db0a055bfe320804504554f3e024819329e6000c43448bf8c0a4f3a29ec53d021a034244bcaa7153a0c9c54c414d912e22fc0a656fd86f20ddc161828e801b07ac1fa8031017e00349c856fba5aa50eab75c3b3074e09ccb7b437b8b4a0ddc1bd96eaadf31f742f656f786f20dd401e82e7044d35ae1818d6aadeb361414f8d74ade7196cabb56f187660ec41d383b5299d06de1d983a7036e5bb416d8272addf0c641b056ed86f20dd4320822cadd7067c0ad56138012584aa8bc6612a2d336e66a819319b535f66be82fb05fa340ab74d6e12dcf0ec41885559aab20cc26becd1d05f235f2b72c04929855b8e02282e5036d5b8616995ab86f20ddcad556df80aa50f2b6ec2cd2db15b6e04b8a80a36f4b548db56d987660ec41bc8377051e0a543338316ad9f1984b6756d786ee0dd4b6acadb15d2107c58256d3aab204b2b67c37906ee5b3ab68c03f05ce06dab67c2d505295b36046803f13655b2e17b828ea7470ddc1bd93a2ad930b64b4256c783d6081e0188206ad8b0b740c456c3aa26356c27596acaaff0de41bb957ead8300e42644cdb83220ddc1bd8cd519b6065c0ad85a519dd55d632d9574836f0de41ba81b6ad0b0994b42542f86f20deca1756bf86f20dec01a942e8dd7105c375892aad7b0e9c1da813ead7702fca7956b9913206fab5bc77d0e355ad63168652ad6709d4b2484bf04555ac6063818aad5f13ac4cf484583d62112b56c5432b595aae37087a30d2d5a0e0ca96830f015aa60ca84da91f7171434745d38aae57e43de88fb123e174a422c0bf07ea211445c966aad4f0a8cae64ab19562595453056a585563c42b51d4b32b49449e8938780a91b5234a1f56a1806a020cb4fc0f12b595a761fa963b25ed5a6e9bb9390ad33170c50f56978c5219b437f8644a24f449c44b892298970dfc62554a989f252a2b4ac5091dd15a4e38887b0ad2300c406bc37f01ad5a3e084856aad170804218568987ea07ac151963b2721081e1bf8206aab717f448e54a1854e556a48ec557032a449c48d891d111e235ca508148aa830aacaa04147a6ee051ab42c0372b255a0e447891b0bad59f6b2a8088acdb0aa48a95627ac4e45641549172a7531c0c9d44d4f9a9e35441e15665a6ea11625f4c15b02c21032148c2c505212f965f48be4acaf1a042e343e587ca04ea8bac049298d2f965f291bf054a45d2b29c6e528ed5936290836aac8f0bdc1b3563584c6097c1e144078612101ab18c193246558ae21a815aac4f0a9415d91bc93b713cc4ed48ff80b613cc47f5621877a0eac09d54a1800e5282aced59d04960f0ab09c203000e019406b4e3d9c7a0aa415d8e3aabc70eacaf1560f80b613cc4db5571aae23c62b04c19325d557962c68587182951ee286860f28f5578e1d48318829b05340058282ab9b07acb2955c585be1a5c3d594b0ab6f0fc46df49d38c1e274a64fc5570bf61ef464f55a9860647b2ad3c47106d13f260fa82969c931b8c7e44e3d9c7a0a9472449cf816e273a4f9c0b713e556963d68694ab3f0bdc1288362ab370674adb54ef806a0214a778088ab3311dc3605597a5aa0a029e0c37b2781564e1ba8379044d563e0c8931489430c242508360a63b199c98e558d8dca2512ac5d2e50d3a56eaac2c5f30a61) (ReplayFast.packedGroup 6 0x4a61566785da4ccab1cc02b04aa01b2b18c7150c89586e173869091e7143c47956118a621a2499a55bb8c022cb2a78c6bb136a4f8aa68c49324a9518627c868ea8b7142c277888b0a561b9431144a586d2016402b84a4a87b1c543808552a8474c846c79416a7f3142c27791fea73f153c9cbc0432c2946860139544a32f13d4b08518fa73e21ba8c2c5c12b5945ee277949aa2e71a1ca8351698222056a8acc4e12b9e518a87ec50f149900660098018a1230ae49cb50238596516a7ced3f92b613ba62fa8d45833a492264ecd451939391600d801501093586239847f03cd32e61898479052931de65b8cb318e732dc65c47e98fd232cc65b8c728fd31fbc3fb87e918ed357e38a91f89973200c65c4cb790121fcc65b4c738fde1f9c6394cb78ffe32da4b9c7e70fe231b24aec3b50e32159a482d667013d223617c9559298502962fe890480a32574774805121fa05c481180a50a1645ec8ac8f9c80a302947ce850b22f601540289197032e536c437891f125a4612052c9731c8a01444ae8ee91f3a012405290231abe43f408c888d2122465c0b6951d231d25ce446909112ba3ba4054964309ea26340b6852d231e1a24b8f488d814a408c6af90fd12ba3ba402891970f020654449886f111a391447694231f3922360289197014a408c6af90fd0f0222441a4895d1dd200a44468d612d5902964ae8ee9014a05fc8c740a5ae3e01448cb8d5f21fa17e4052909112ba3ba441791691f3a25cc0be9172a33f065c4344d5f9abe3e728cec4ed009e57e4a27808a9abf357c8bd895d1dd205c4811915980a2465c0af90911b230674a784d5f89de25747748171204602b429591851f3a357c722811d12ba3ba40568051232e057c0e781d92122067452e4d5f815a00cc02d81d901052576b828d5f12ba18748ce8051232e364472280b3135e263401c91ff22f64614264850f0aae45642a4854d2c921594593858f0b222c7c5e78a6e9b2325747ce8051232e467caf58d90a33f3e748ce899f20462574028919710d6223ca568d9092bb46747ce90fd12ba467c722495d933e408c0289197032e00e48c284c90bfa046c2a1895ca33f01448cb8f9d2a1a46128cec4eb22b213bc8bd5159a30a3e7402891972b6654f447e90fd10e64c540ce8d9182c642426b2c6b5049a5ad26b1c48b2cf1048601c893509921cfc029c6290c890146090916900a6467402880af2d290486029919d00a20484774808d0a0a463c28680a9015a183c2cc85031c8a3e7487e80491ac6027c438886d11920d240c19173056e04b44e386c70d964684294919f11d235843338191000a50f48ac4d6385fa0be48cf866722b10486b90805380a2014c42f92dd11ee143409090fd0166185c4e78f9d1c8a45a4982942705ee467c32d86d50d7e14a432384eb09de56ec8bd412182424244029885f25b24b74b188f9c9ac313bc8bd86fb2309048609086610b4a023c3e0c50d0a0504863e08121231d1f0628691591ac616940478d651ac205bc3e094f502b6033c28194b30f5215349ee4121814a0484b914d638b4a023c029885f25ba06447ce80a1262a0c0c8bd94bf233d274e2d294d0814b05a48c781652e45014e4e9918f2e46014c0288d9121fa02940b88d629b23014c00180011b224244a798f9c9b2305940904d639c8a00a481149d380a6274c7748d5f804e00b47228ed3204525ce0c992351136226444792dd2c61014e02880531dd202b405480af1f3a43f4722916913a625cc8c7412193a604848c749d380a202a472280ad21fa3e740bf90232d8605b48484973824205f40b291732122122ca88886f14b25c22090c051015239147ce8049015a43f42869023024213ac27785232a26531c8bd9091060b21542d295bc824302340288f9d015a43f40548e452046046402480af22d214346b28d61266a2944aa191a10a0622fc32d8899233e4b749804053812a1434283918f0c1e04a48ac9627053e1eb48b493dd0dc63f64260852880a3357c6b18121233e01447748d9112e6391401380531f3a0c1404a405380a23ba40299159055a0a7c8ce916913a65c124b9c4f512e5364627589729567144402d84e5135202124b9c0511dd215c4b8249378e36152c2a048c389ea1ba2455c00f00be51b426543358d1214b2029c053066a463a237c4f50ae10cd60288ee90a1a04a4b90430590be4b74a138304858f1984334864480a75c8c028c0510242014c0b5909080a73e748cf817d2046014c0c9817721f9014e55992d7287d0146090919f22e601440b8803b02ca43f498f90911f3a064c55982c710d64564447960880a345cc4b98f9d231e00fc98f80512e5a4562028c051007e4c7c14c88b710ee408c8c78121233e0c0c13f8281000a002c1fa909102be43f4a6c918480a3408c8c78121233e21ac02891590606027c0048001000e01247228033263e461414c854504fe22e445d887911260364b1c811b2122057c87e40518242467c4358ab3126e230c6af8d6328c2027c029804900a239140198a5b263e45a414c82d5233a1b2c6c89675066a11bc45554618242467c17e957322d12ace050809d05fa0c0c024916922b2296c722497382da408c8b9817921fa04848cf9091017e25cc0c88f9d142e45641639332942f0c0c1fa8a1701410b1e14c82c705aa45a48ce82fd0916)) (q (ReplayFast.packedGroup 6 0xec17087b50dca1f9452b816526ae4c7cb118171102e0cf4416842f104e12bc394852f0a1e06ac0338b3915262d045698b2b0d3e173c7f990e303264512033c0af0e5205940b881ab00ce2b145408acd15862b5c17f884d2a59019e057831b00ce2bd45778ad90d3e0304a964067846e02bc394816502e206ac18d836f08ca019c5948a91167a0bfc4b293ad01ea34d453a80f1162d019e232836f046e019c11cc77304671a7c0dac38101fb1b444a0896680cf1d1454b8ae72a5a25244a89383116203f407f825b14f6018c09f404b815e019c59f803b263e588c18d808d04ba119c59d804b15560cec1a78ad5160a0f4c4048b3b021e2cd412281b512a2250436886990d3e195c32996b5168613cc285870f0a064cfc29785db0fc506d63ad952d0e462b9407c8b18821f08f434e810e809702bc12e84671676019c59f803b02ca4c7c0bf8a5702fa588c18d8171011a0f5c1198b350472012c19e8ad50d3a043c3f287ef100e2d0c596847709720eb40d48a95036a188a087c6d1127e24c49d686490dda1d6a025c0af02fa00ec52b816504ba119c128838715e602340b8962305c24c7c0338b3f04662cd459d83d7053205fc18d8b0506d2202417b849f09ba210430a804b2212479485091bd032a043c54a404b8096435c28290e6809711741b783f5092e23bc47588af0095137692a90eb07ea47c224fcb3b167e2c144048481061a2d0c41c869b25790e1e9a684792b4d08ce119838688cf02bc0338b3f02ca00ec52b817d011a146424f932d15e50e1e2ba83d704a21d1418d8b3b11160e1c1de83ab076e093c126934d01c2008c56a836915e629e40738465097206a41b78ae50fca2a54233952c870f195402887010c4e2ccc1008ae501ce0e5401183db09ba2c1440483868aeb092431781f884670c6c119823715aa0d0419e8b3b160a20244458387a656195c59986990182125212ec0af00ce2cfc01d8165263e05c45899711273a2cec296850d0a1606ac54a825d15560e1c11982390cae2cd21c3c03b015e4c7c0338b3f16265c449ce8b3b0a5a1434285816502e206ac54a825d15560c6c46c425d86360cec1a7827515aa2c1459a846b07a6202411e869d1bae0972033c03b015e4c7c52b817d05c2588c0b8808d14322b942ba806715564d4c99a40678636019c372838726422cca1c3c20100a1019e1288b1301a614b4285806716661ccc2648645179e1da4074862b01120eb41d593ea84bb1d24368864b127e134c4238b2101fa15aa033c72d079208041c388cf1162097412b806300ce08cc11b8a7915aa57ec9854575815e588c0be803b02ca4c7c52b82e10aea2aac9a393532c0515d650c8ae500a208045998733284613bc2608645179e1da458c80fb0e1e29e4257810d08222c145908af3082e15d4921449f815e00ec98f8355160a1b940b28a5702fa05c49ce8521165a202c92a849f082e06ec57280ef14f14e76057803b263e0d0456a8351155608dc18d8b1311b323645728725273a29e463fc0f10991236607c80ef163229e4391939c836b02bc0b2803b14ae05f49a68af3263e588c0b8808d16761ca430a88d9160a06d492a87f710122d0c59f85e10efa4cc43ee86b706d1236619e834f1a6e57f425c8ad515562b9453c83c507ce08dc07f8b3f0e8a1c9446c89552a5a1d7c3f785811686177459041b5882e2b940778a1914f22cfc0da8809093d043e05781650076295c20a934d15e6588c0b8808d2e822c1420b8ae503520dd41d683bd0782043c1ca870118fd5d06057931f14ae588c046835503525d040d597438c2a1ca2ba0c415075a0ed41de83c1021e12e463f8b050e02105c1ca8ae4adf70edc1d4826aa9870be4a61829b2df55cfeb9f8098a9ef550ca7b573fa9360b9c32094790a4a5cf62a5855129615ceeaa186830a0519f633e8502ae73010c28684f5131a132439f95430a9653dab9bc6c10d76093432a57358b324d9c2a7850d03024f7428187390eee1a043d857338a9e4d9c2cc850d29264f72b98c0432a2a132ab97c4f525c55cb6013942ca91b0674a4657298aae5232b93d4ad25ae57aaaecc1970149530630794718a1a14a2a1dc6611f21443610e970c8c971b443258931127d0306aec86d080971d2411c825704b64e0c015943b03d6012c06094c0879708041e5508b87ba102a777c4d90cae0ef48b6449fa21a0fd4845449b890251c21cec49f073a126a61fc429084230fa76fc61d0a513b7627b84f90f0d32de7778edc988710642138423188532ce3f48cb3196e31d25f2d25117ca3b7c1538ef0ae4b0eac1de813eae47016c2788039291202149aa89a909cd5c862829250ae1b00e4278805b010d5bb67368d4784aa014264bcd47192d1fa63dd87e892e71fcc4b941b7808a06daa7ec50f2e19128616284a0a9770b0ca5d535f816e53f264ac2b926bd27c604789f08e971d2c64a5671815a51daa80c29b2ce11cbe02296ec81ab1cbc06a54fb8b4253ea494c50d12514e3e0d1938e818b015c06241d1820a0742086c10d2a014f1e3a293c6a69351249a455278052549ab8fc77d0a055c56504864d2e1d57e627695f8ae131ce49ee570585f250eab3fc3032cfd5ab608c919ead2b1cfc2a9549980aa1f3c28a91fd8d821aec17b8647293146fe30a924e918702cc4614c97992e46fc14f91fcaceb) (q (ReplayFast.packedGroup 6 0x5d0c1b683f5067646340ca814d124624b48c0436d815e05940b896230076295c0bf931f05320b840be804b04b60494040878d0f2206d403981c12e8606ac8ed81950cea2a4219dc3f5067a07ac7f2828303260154425951f10e24a74a88971109ea3a220e0c25d0a1a0702039c6e50dba478c7f69195255607ac0c98072838314b429784eb0be607041b6833b23b624748e7436da31a24748c0433b867a4a6212ed1e3253e0cf48ca41c1ae864a920dac25b009602043c8878d02e200ec05782e102fa295c0bf8165263e0a640929623213a437484786e52e8643547b781eb032e06d4287850b21b601cc85f41b58a5a4324a8684f51c5502060b8803b015e0b840be8a5702fe059498f82990096096c0929623010206d486c878f21de1b94296852f2e8613ac2f990e1219e3dcc17f950d249238c427990c4836b00ec05782e114ae05fc0b2804b04b605c40be931f05320494b11808104ba070414c833b03263fa43c780af1fe206d47fe433b86da07ac1fa833a86db588c057919123321e3c0da91a484bb096c01d80af05c2295c0bf8165009605c40be931f05320494b11808103820fd42e4819525ee2254447884b1236097419e945b22f90cf697b88951096573212ec92d2cd6461a0e0c0af2146477c3c791f50dca5d0c296852f23ce13ac2f991d5111624748e4408185321434285825d214647248ef915b23ce3ebc3c785f9032a47d404095df10de247c19e40818dca0db4001800b032a35ec6bc82f7067a246c491888f114622844398f972a22106c20f8e550382080c08b8251094a02021b6c559111e246c19ed1f723a90976285850d0a1e097400581eb2126468c7cf917d2cfe466212ec50d04ba0bfcb4e81931fe10bfe87081971ee50976285850f04ba431487680731ee50976286850f07ea5a748cc92b31fe2052c9bb9418824b588c057825d21fe42248858125227a1e3c8a686e52e86450c0f582ff067758ec0a542ff833a3e2a12ed623015e1e4489f910721f64214372974303d60fd489c82831176224c0a5819d1f09096e0bf817d249602bc0be803b05c25c8211ec5512c0508e637f934e8467313c20b8c6c83f31c5438785aa836b1b94ba14125a4a24efc844410f9a6e03ea060c303018103d60cb819321bd03065d58ba70d362ea2039c3032dbd019e2858502809702bc0b2803b263e05fc52b817d05c2588c18d817101a6023402587b526ae1f94372806700e603d43db877501822ce459e8777104a14345948aef03562a442e78a19249e105c57040c186361ed43f280f50f6e0a64087833b018103d639c873104722bc459883c7036903063da80c10eea1db438781250eee143c28580f4824b117422f8ac481eb1f9409280f515ae2bd434e841724a50496092823327162b3a092d38b166d03063ba876d21161ed43f28ac301822b9c236877712ca143c285893104ea4d4456f854715b9043e24287b50dca1f9418d8369024a08e43db810f08ba08f450c81f8847b2b8c3bb840b07560ea498542398e621cf457141258f6a1f941e381250f6e1ce43988af1166206d649584172712177a092c3c705ee1ed43f2876d021e1174495841711de23ac92888cd27e60db41fd83fd03d609fc42588710a0a44844459239262e3f2a087c7750eda1c3c3f28af50eee118c28795a115da03d634d81b480e7019c24280af02fe05f401d82e10f6a1b943f28a5702ca4d5cb11831b01a602340398369021e03d454d952d12964e1c529820126a22baa087c0d326ae04941e9810f08ba118c56c8af50e7a1dd43db410f8f6a1f9408781f90f6e1c0c38e87010eb625444a086d10d3219b411c852f0a0618542d542398d321434285849b0cb236ea0fcc70f0eda1dd43bb8ae70a1e142c0da86590d362b7a092c7b50fca2bbc07a8ae1021f1cf420587b707560ea4985877681eb0f4c07a407380ce0f4c057817f02fa00ec17087b50dca1f9452b816526ae588c18d80d3211601cc5778ae101eb1c9437540c195861a7c5734073ac4602bc0be8067090a05fc01d82e10f6a1b943aa816514ae0c6c039883f015e05fc0be803b05c2588c04680c10eee5caa060c0af02fe05f401d82e12c464d4428b933480e70f4c3aa84850f6a1f9404688150eea1ca4297853113b21edc287850b0e061c7438094730eb60ee41db845b267e25444aa856d03f201cc03f894110a22e1c01186d1092e12747ee91d3219a4a2405d8197142d019e057817f02fa00ec17087b50dca1f9452b816526ae4c7cb11831b00ce0cec1a7908b158e2c045748adb01822c0c1e6952d021e254457f89410da21a6434f8b07102a14bc28582748183119458087b50fca204411c8b0680cf02bc0bf817d00760b843da86e514ae05949ab931f2c46030403383c507ae0f242058ae3104e2b6a060c7b50fca0c6c54e8aa71536205c19e8aad153211a411c4067815e05fc0be803b05c21ed437287e514ae05949ab9623063605c4046806716022ba41b480c1160603d44a489512166250409286d1102a120434c872928e5049658087e5160e20fc23487730c2a06d434d8aff0aea049407e8afb0ba206ac54340fd92ee008c26f81130ad503d6a96875b15b61c8c07c8af881832c043da87e51022209458387290a5e2bf4887850f0a161c3c0d58659150e2bfc17f869b01f9019e057817f02fa) (ReplayFast.packedGroup 6 0x4dc16c82992b565bd4b218cf286eb0b6409b829907660e9cb21827312660d2eb6c8d54866f0a6cb6c8d78826f0b643718923026e33cc15f8dd4826f0b6414c813706ba24cc028413792460e9c38286e527b60ec438986dd0fba1b8c16c829907660de41da837706ea0d2c6ef8d6719ee5a144998ccf068e0d6c1478d790552494419b84591a9e1ebc2e18181026e24fc697434b8dca1b8c389870510321ebc16c82990dc61b9440c87c7066e0e9c38293db07621c4c36e87dd06f20ed41bb816f123a0a3c1a3834b126634040d48d691a7a34cc2e181932a6a2a5a48ec81912460b6414c89632d0a24cc1a3835b1239258e66f82ad1aa924763e3816f05b20a6437186e5066e170c0c086dd0e260e9c38286e527b60ec43ee83b5026e24746608d811a7e348c49fc1192a6a29ea48ec3b5074e04dc49183b10dba0b641568cf91976337466b811919aa06a466d8303168d206649182d905320de41bb8375123a24cc1a3835b051e116449f82ad103124fe67182c11ad924ce1bc8375008a089a48ec92305b20a641bc837706ea337c48e82ad08b235541a5828e92470b6414c80af2665247648e82bf0582355a48eccdf057a339219bc4a9066d20661558ce48f8f1c4c38286e30dca1ec219bc7130e0a0ddc1ba845902f61eba16cc3370dc6375419b82d90dc6258cb6489328e5b529496a946685b30cdc371893f066e1c5c38283b3076a00fcb66806105b213bc99a86e30c890b461689332866f361419b87c70e190cde48e87c70d8e0ecc1d883a7076a1cb44bf86df1bb2345ca678dd505fa509c024890510d621c4496881911920cdc2848cf312465b7401e86331aea564c33c942b05c6106c6ce497f8e5a1f1c4c485210a4a285c1d983b1062e1b1c38283a7076a545c6ec8d17299e4f6c6ed897f00922b3456987f11275285e3e386e69313345c3968ccb0e5a26224f2c0ad2cbd262602487c70d8e37643738903293624b2396ca090e5a0ecc1d887c7062e376468b8da500a2258ca8b8d7512cf5404425887126051cb648e83b307621f1c18b83a7006e259cac986891312376468b8d9d05fa13d426489e50e5a12d405981d7011127961bb83750916352c0598ac3082e2b12396c7130e0a0ddc1ba8c25184e107ca978c2e89231c7c39687e7116625542484989923a259c01b95930d120b8c49f497f9afa361c6b58d04923b1f1c38683a7076609cc50482510d8e36146ec8d17123a36924b3c037248125061bf8bc0923b0154481c2fd12091f1e36a8dd50dba240a16cc7c705b20d74ac9490392ce250436c87170e0a36146d2891d1206597c322896589de4cd2481c7130e0a240a48ec6d91bb636141d383b312ca09cc4a086c706f20dd42928d1712fe00f4b6e8923044e35d431982e305f224746ce497f8e2e1c14322933492071ec4481496789a225941d98941076a0184b6649659282143c36a896492070c6c1d383b1096e376c4818d9c92cb02a4b2187170e0a1c644c684f52b5a24c4322821901125a7c2a949638e0a1c5c322898c928f13d48ff49418daa24fe6ea89338a1233ca498d19709ea4612496cd472de1248e01e9240923b1e3424689330cf1246e572841715e5240e24696d691df0be48db946a8adb179424181110fbe1c442b6446b88d603fc9c148eb8c7a53da46ec059010923664f289e90b0a27ba029c67b00a5233e1638292919b0d6c25e88bb876e09b2457cb13166a134c590489391263b94783829b1ded224e44982b1053e4552449d165054a46b243ad71f0bcd21363bf930c908f1c2c2a94827a5ba21d2412ccb7056620923b7c76f03ea092c147482585423b6a3b7c1f50ede0a5240ec50923211dbe280802281a3167c2cd80d08edb424465b475b8a123cfa3aac6010bea3d123a4c81d131216144bf472d87ae08dc12c472381de062238ed2511e1a0a7477e46f1a45a141490e46ed85720a8477846eb83e61c6a2e7c5850ffa4a1a2e6c5cd0b9e2c8a368c0ef07be4b2a35ec1ef04551ade03d92c684c30984a77469b8586585a33ac4e709c6144c25f465981de04da325c77b2b21136626c856881e7240c6de40e381e6038a11fc243047d11a63b884690ede1af44b182a12a4519261f4960700f25962317c0290a8a4e522efd5bd10a917460ce85f52e5115660c992bf2d71151e559972289bf4b6444c80a4895f13bcb0a85c10a55129627e85f10d5e1adc24086150fb9127e332850288db18543734467aac2595cb014465832e539c4a380a488c701243a3442f832e1bc21fed5b12932155427e944687f751ec42a43cd815a02621e4c59f00cd0f1e02a91fc878b1d8c99087310d1d0e1e0cb953687030c2c46e423f847e008a1b6c62b00450d160e3889b122216c219dc77d0fb50b86120831684bb01140f88b6d05864e8433494152ac61c6c3a1822e84b713bc73841c1a25e420c1a28f6c836b1984149414d805601a2092c7851e3102060288073a43a0954745404b82e200ec05782e102fa295c0bf931f02ca0a64025825b024a02043c68791036a01cc0e0825d23c605348e2425d815e4c7c14c8a572c46097419d86e525490cee28697430a5a13bc935425d867a498c0a6825c8383588c057919522f20536372888a80e706d412d804b01021e443c68171007602bc170817d14ae05fc0b2931f05320494b1180730382)))) (q (q (ReplayFast.packedGroup 6 0x28d41ef89ab01ee04145e48495191a084c112810302aa11ac0ea8ad282ab0f4c3b0410598c20f4c4058d3518fa03dc1d28c8d0e421d742bc8c8310f601e458a40d599223184645880b2a5a3184645895510a232441058b8101aa202c1e9810525920e7424b892b176606cc22d83ca820b32441e9872501aa252c9c393d501a60e0c0fd895510a2082c5c0837d101628d418d83d9036606e458a8bb307d204145e4832f064608040fe8c8f186e3234605847f03a21a2404b81a90a1a0bbc0aa95f687b3118424c8bb308b611740e483cb820a31540a981a884170354392880b07a6164c1ec81bb1296254c4aa9387109e21441c1839d074207ec18d812700c609541378bc881ab202c1e98a35082a108c21284171816324c62a84410ef6560461b8bb30796252c4aa938710a24b2418d8323064e2c545e48c8f012e1a2c17a81fb14a6034c1058b8101aa31f41e8c5c513b10f2e1ec8d3507a22e0463e857901e2171439d83ca88d715e409e8c83010a016c5134419884e1064649444581a603e4091858d18f9106620c8c5507af054c23d897e87ab10fc66b423787c60d3c25b41d387ae0c6c18e83250646302c6478b1518c2111441a83db191654ec646872103a632ec25d845b08e211d40d981e118aa2ecc5c0836f01fe164c9e3875e83a70c74605832318c211141ed953b191a0c946478b15106a322c18d87e503a612d41dc83d50da22e020e9c7e5092a254c4278951123225241918c610e422c5411b83d70e8a07840e98b811766164c23587790dee095431a43d58b261d141ea847108e611d462a8c3717660dbc11b846b164110c61f1834f09690f2e2a98535190508066248201192222cc1e58430916732446248201082a10c62188809191e202c645852716290f2e1e58c9304020f5c20b842318aa302c2208c3704ae22cc4aa84950fca202c4048c8b191e170c9d94cdb98aa110461b4cd78512085a41ac1e5106a57d266ad71f2b111d7e2c993a50ebd333e2828e8299830784977475f8b261d7a65dc3db088a12da413d317104e537265bcf0f223d093635d824d0d8132c616e964291c326b44704caf9e1e1da2654c6d50c892e9e1db81ae925f0a64b21876d974e1db477e892f1dd52e9e3b6882497272e9c5c94c7b89ee14aa375c2e52d450e363ce87ab28f219042a586eb071931de6538ca90ffe31a2510c7950a9215344c8805b09e200e427b84ff0b3a309ca178a210e3531be9908d8f099d30be33082d32d0d309e3a9875109c1308e05b93f8983f1eb43d386e6980332bc65887ff18dd2ffe32692ec978350049b04bab875a0ea40d7465987be19625d4c51d0a052e9e5d38bff0fce2ff25d3c7f30fda307a5c9cc2318021ffc6104b438f4a0b4c5c94b37aa8655d21c6c2e507192cd6b7d93fe966709540158adc947b1ddc51e4b2381de595212bc2370646095a129c74504a64e0c590c9490ec1094e129849d275e1d8258cc65b0daa0f12317c0bf0c5d210e2a18842962f0b24a54894e8a8f00e42a34b13856647ea57fc2b304aa2b5257cd5710d2509ae120826a95eb0504b01464f8482193c1394af38b461f2c76e85ec95e32b7cae84ac585722b148a3466b8cd610148114ac5958a0ac4320805095df223c0a54aed8a1a16842814ac5856a0a7c1588299158a2bb4283910695db0a64158829f056a2b14576850721f52bb614c82b1056a0a7c5628aed15cb58745724aed8a0e4482562cac50cc21a54ad287a921ee01149b381f12dfe52041174aebab7206ba562cd3f21e6440c6a08ac495cf14dc2814ae58cc229040f88641008a380a571c0a91cc9193e1d4831680bf017c32784e495c31b543604adf9066027a56ec0492ba220cc9804ad78a061ddc2d54ad58d9659a2569c10302752b16a3c95612b492ace32d86d71f892ab6b629332910715344414aab931a189cb874aa7a5f64fc2442c04f00db22140364a9b8a2a1b4c88d4a978f0a0564ac849078e6a241a50cc039047e282a50bc5a30bcd192601a808287d30fa403c960706870ef4139421782a60d0a105c1d50c92581c10582170205262608995ec930314d4aaa497f8886553a4b1c33b27a21a4a46fc64128f255842e288de9267142c27985288ba717ec2e94923817e4c9a394c0af0e511f1e6c2833712661f1c27a899f12451f1e01c84f5099204dc05a85310e0a1c643e349339b0a24cc02881b71baa142419b4933926636122e9c4ed0ba524feb3081be92670cdc09b83b307620e9c1da8d17299e24cc44584ef016e258c49f8dcc92c7352ca868db092670cdc1d383b3076a0ec4a67802f026e1c640308da5126602dc2b48db128ee37348ce85571a56260402189b29267345c6a5893312c613ac6d8850729960fec6e14963826e24fea6089229267352c6e6972d1b61248e2838dc2923b1f3c887481986fe29921bad44311310d2e3de9682866f33cc3828719007e5b3419b882f015e012cb11834b06ea1f1e2e0855286eb04dc1d983b50a6213d4030434b8e2e1c1432284ce866f00fc19b80af263d0cde04b813711150b663f48c7718f504de09b8d8505b20a6419b95ab06960a6c6ba434b86ea014219bc375026e0b6414c833705660a841a5433786ea04dc16c8299066e359a1bac375026e0b6414c83b3074e09cc499437583f60b643e38dd505420ae41ba8cf28f8f) (q (ReplayFast.packedGroup 6 0x32464b48188991f07c4572427d80aa09f2614c2b3055e494251ac51514690e9628a83a495ef12ec62e8af6863b0c746144c8d85ca36b2641d25118fb122c4694a2b87820eec0d48a2a98e704647594c658cc20b4cad24835830620d2631c4eb2a993186245937a98bf28a4ab04c5d981248c424791fa98b7540449e94108c6b22dc31a4c5587b60e4a624c53902b530fea99924e986f199c28a89ad2626140a06ec031055e0372610c0552985081e0058206983b1454aeb8a28917b4c0c17e96d2847b580c11e88bc9837531c60cc3e910a93056015942c981f198416a86909813122ca684c058a2a575498685029807064c0b290da8daf0b2434944058dae10125e4c5072275101616f879d2af90a4e2028292871b0b941c6869497671694b154b6785465062591d6372cf909f664c948e829f0be41fa819d296a21ac44788b7029e002c13e428388fe502418b4125824a0a520a5d4410295051e0a3828296431e142084b138c6a0fd4b4d4af990f2036a572c66115f1254e4a99533259d19de3a8867695c30a8c97f4a9785465b1a529c477102e55ea51ac7cf04a5285e2cd85492c15274e2cc95669333190434b49558a1244aa4a9c51526f1254606380430045253635c849a86df17d42ab8545023a0dba1ccc74307ba0e624a5c24526552526a1b893492571d0c9cc4919a41e012c795490d811e16a4a9c49098e7e4e1246fc8ff1412263424389a926aa5c3206ec37f01ba081a45dc8bb11be31ac2bb8c6491bf163c2be8c629177317c62e857918b522ce3f687f3167d037e90c933281b7037c00180da849f11f4b79896084370f7410d8dbc84930924127802291630edc02f87e291574f8cb8f87de910b263406a848690f7142473048598a1613bc27188ab09c12146a1a84ca909f14341c1484d9a8e4892424c091062512ae2558840908b009c4424835857a2c4a3bcc5570ef11f66899928b032e3f7a3c9c19d10d11de602a87468ee34a8490e86cb25451d862838f248ebf0eb49b84359a266046482d407d80fa0d64139443187c610c410c88ba8ebb3c3c6dc47458a0a3a6239ec5051ced1c963ba873128d11c862848d508e3f205cb0046f7a1023bb41518efe8ddb3a6473687911d150d0e1d683428da30c4c23c8a408ceb0904b7d83168caf13f4ab64635853a4e02316c2df1d81173eb6888de8b5f02344cc44b7856e1bb224fc74f1099127602d867484b713d412d4499884e30fa22ec7f708b9125e1728ae48857143c2154495815a1ba2243c4f52d8111ce21a8a9680bf144c02f446b88ee4df2230c0012c25117e151884488bb1b1c639445bac224cca228c02b245511260ce9086888b112498d443988e6566218ac4830629106644788b72a810fa696e88f72b150f66013885887ab1d441dd83bf0e9e0c4436243d38016080a1e5d4ad2a1656ca1d2c5a3093d087e107821f00450e8e02d80570ad10e861d68d88873b00e42d089352d2a13221cacc05180615e460443838b3215342a488e086e71c0cb494371942e06848b6436f8b2e549448442cb8cb6143c570409d80aa065c04e8289a9c248d2135c56713a615a2133c5071d15096632882578a1e094e126932b0d750896112825318321fbc60a42538fea201c6104225983630743f88c12842b2cdc265420b8caa195c31687d90a2a1b020ddc4570375080616a931e83a70bac330868e83771714a2841b981e24b320aac4850d8e0cbc44b412783e20b2cb3b412396ce161c2c98c0e820b099c01b80891c8a0f7c11340ff811e015c92240d5a87a50d2032cc9118c20f4c06a8c49020a2544458806501fe302c09184152b0e324c20d8c5501de25349118b230dfe2f240fd8257186e11e4144840c8247035462480652b0e03fc6058c9101aa31246308c8b101620ec228925481ff019464880d5189204144aa8851129624344a493f318c2322c40583d301fe561c649883b0e3e495421d8c5508ba1dc49b1849705421e4a07fc4272b0e324a032cc9101aa3124082895510a23184645880b07a605545e481b900ca302c194841925922eca032c1b902aa2f246458c61170206ec648859301aa3124082895510a2254c42789511162202c1e9820b042a121c0e9832f186e323c03280ff17660f5462a841b19261a2c1004065986e0a641e98127024600a4129806506e20dbc1b9884918aa212c144827d1afd085624e923108be30dc19f8b14841706e40aa8bc9191631845c081bb1922164c06a8c49020a25544288953109e2544458880b07a620fc41d868b0402127422f845d19b5080620a83d30636121c0e98c37162a110462a836f012e0bd40fd820104a6049a100c3a301fe09645d98063039602e20dcc1551792322c6308b810376324406a8c49020a2554428880b07a612641ce845f08ba0ca461b8c55181610e4220883b24a905566458c61170206ec648859301aa3124082895510a2254c427880b07a60f740aa8215181606e424c839d0742117c18d8127186e018cb2e41b987a61054213841919262ecc39e80ff088a0e5a0aac0d518920f746458c61170206ec6488593020a25544288953109e202c1e98155082a0e4c1ca840b0e86324c41d8c7d0b5e173c0ba913682ab12641ce83a108be0c6c0938c3700c609aa082cc611916202c0828b810b260552082cc6107a6322c4058d3518fa) (ReplayFast.packedGroup 6 0xe664d58399010d2ffe97a8bfe981b141c94d4c0180b64d5429e910c97cf0adc9274bd5828224225a0c5091e4101de03b8a4c967f1edc4ec941c96770c6c3e382db283e2cea59ed5611f692cee3208d3f29612ce68bf923d06fe414a403c9910a8e1e520e9c1d30d2d079616c81e5100d2cbe31e868e912b19046de48018fca32ac9ad93d11001117e015845e9003568c40046f78dee420478d4891984e36a2230c50725450cee19d87db0efe140a22fc37f0546117c1fa9391112a118444846a38d465402580ccab26b631a24c5c303014524f6af183688d4724f435140a3833a566cb4080a2912f5a04acd480b8246262a20ecc57083a31323f8d3d10fe510a6b8184290fe2202c3fc8cb48fe310a4b818c750fe231c22afc15126790fae39883ea82ab225c58081550abd2c06580832315a12ca60ef85c693330b6c4cc46d1a6b20b8636882e08feb43ec906934c8fdf1fbc3fa8b390fe22cf23f7cb2f16561fbc5944279a63209e2560c4f729e12afe15b8d6a92e70b3c64746f7882a1bda218c34f08610e762cc839c86ef0ddc4b945f7a64217da3fbc4fd0fed2af60468be6871b5b8c1c649098ea62422092c4fd024901f61f1807c904b325441247d18db61f42127d3b9049d254604789508c97125ca2940cd8b42033221bc4370c9511a69de964a84b3189c12c4421884211a2233c4fd08cd082e1db820a9433016450c45478982151a555caab141120963378824919f585c467425dadfa0972252c4f909490cf6153833c8cef0efc33b497183ba0764044470192e248c233bc3bb062219da2afc325158d0336066855e863f1c0438787b284e70ebc1df8272863b0c7c18e8bc481cf039c0c64541a64a15023f3cabd157e1f9c56049738f0a14fc38d406580ca2cec4b996509677322c64487e7190d2cb66b688ab04a51fa604680911e020be4754443988721fa2200c65b0f3a1004600498b96d2579460647ff98d2304c1948bd48ff71ffc3fd880310122cfa3fdcb030ff62c122fbc5f7266208a23dfc7bf13152c869e29535289a202c5a043eb8bee0fac114480796722cf43f38b3a8feb201c3fa8b409237428c59647f796421e147c847f392361fcc40487f716811fce59c87f316791ffe59d8b390ffe2c025f3c08f03190f963af83e4946f445c08c903a882f2fb45f3841717f1284e29e802284f353d413c934c900331dc4008cad101231b2400c80310021fec63548b3942622ccb808b028b1b28dc524858d1341108e3f684229803168c9734be389322f8a3f6cc0112e632b43f68c6a89d31d4c2744423884649525f1d2552a6a284a119cad90466316256ccad9084a107c6284ad99882106c622491b96022c0c3f78b068fd3093418886c089335b5448d841b084a2b6222ec48308fe1b02214d7032686329c3f98c68884f310c5f18499188e107462942d98fd20b64659845d0ff631e2211cc17084e313c2118c6c884f10a42138c44982f2f9c60b842517f1310e2428c4317c5440e6f685071cd543fe57a94072c052bc60248af0829f0a740a750fb8f0a103287cc11900925472230c8a910f2118287bc34921e713ac04550bfa7fa0252778c1971de142ce04882ea89bb201c26e50a396521fec595501d805a407284ec5072405424e79190918a0e4992802c193032e4012844c1930bf24222845c89b1132223c96e9232a1134afc44c92348aeb064ca1f40358aea00d44af50858236165a841d3531071408e301811b12453fc628392569fdb0be40cb9678818b00d4adc80c49fd31ccc3b44f959f3e3e5415a8f929fbf3e7c8b082b522dd3e7e15d8f9e9f5f017c9aa970d04da0eb42b34f9f856247ea7cec4f129124f2402f92f09f2f0fd414e963d0186238a7c5c7eb03cd3c1e1cd87430c7a57c211fc23f04d93bc62ff90f89ddb09f495f8003290901c601e8099011a5bdcb75807113653b9625d8a869d830ba4b434449832e11226ebc0551bad39c6b4085d49c070a7c26d4a31847628c2602c9890ad5250e0d189428c0b0e9460241c3892618140e14dd7a7d2523a3bdc02d28ea536a369c5151bad1a4632d864128f2125c52082cf0d221a543bd86d328a1377e27594289bb70ea41884dd78cb62cdc69c85029b9b4cac4da4dbb8faa1f2431140c78192031c2d548158eea20543d9497192e2261c197897a92bf023c4af4db1902a55ea6d6c6551369369643b88a3041126d635f89b50621367617382c09b1302a4b9748cd87c623326c3c08f2a353606a5e943e9aff5bb48fd4d7d8aae2f426bdc0412d6203ea6bccd471e1535d61d383b304e6564a6b6c3b7265626d2160c64126110ab616082ad23750b9632d82e5033535a61328d689ad71e349c94d69816227221c6d4790aa2152ca5986410719359e15a829f2381355e15a829f237535560868b869aa3196c36986ba9a9f507c02284cf25da557a6a0c78f24a134fe2a494789a7b004caf94d378cbe54fa69ac53b0ac934ce33082d32c5134bea1e84ce9a4713042e34d0591d2274c0c885551f3a4c52680c59f149933de8ce8eaa99cb0b7cada4ce3a19a05bc9214cdf86fe036a54dc65b1535337608c8029233d30fe0b58c3e99b7166428a8a2926d5335e90f809922c93266018805508bd24761d2891c87a705dcb33420980620abc1bf83d3055e0dfc1044c938e82580a1c9c3a90725))) (q (ReplayFast.packedGroup 6 0x12ba537ca6f1dae44a47c491311c6e48640bf9016a43301548ce808b07f64502537ced7015205b40bf88ed1323121c27a846f0b8206ac90f81c1151104265048ed30f2a26444d4862702125c3229ec17902ea14f45378ea51e5e48647858eb71bea012408e8029284e13b4435886d1e4621dc1a480691a8e0114b0a854302c6537476552199d4a3c2c75b8f2f1bea304e0248c13284d20062fd87bd1001225e2fd8896a03b3a9475b8f2f1bea48647914a6f8c3a1a644d780b31e5e3c8c80e84eb0ae2121c4c68f3f0df259242ab8b270b22163c537941b163d40764d780b32039487e243846f09ea1be45858b090af615e4535941b162114f629e8ea51d6e3cbc6fa8c231e4613b490cc11d0052532442a919d243114f64d780b70c3a1a6429e82651e463cbc80e84eb0ae2500c044898d1e7e3d2cb4796490bf62c9a29ec9af06361f1c05b861d0d324074275857128063d2c5e9853ca43351ec79f501d9e5e3c8c243846f09ea1be4a458f3e8a7b58343719403016e263401c894904721c243ed812f09462c82273c05b011a2644278901d0c760874961853d09cd144628894f8a41b222c09b91f6a407230c46f4a13811a142c019805b09e6057c50951fd8dca18928fbc96510b200fcb0a8bd5a87a2f52257c50b007e12ba207c47d081e4f5a18ac3150bcd47ce2868128a227121c27a85c108b5249e37189272d3214c266bccd7240651f478f4cd78cde3cdca3e8fbb222640dc66b8055007e05dc0af820123f642ac00691aca3df4874b1191e389ea1e9a8ddd33f2a0946de307850d0b3259bc2f381a122da15a40bd837327b945562cc860f0a1a28a404889ad0706140c32b817b27ba0dcc2b483b903423354b37431d863a45528d2c43b05c2089a8d1c1912b6d2e76b6d8b9ca2f30bf49184c8782ca42c23e8d1fb190e48c2253c16b248d0c36823816b200d082e186820b0fa1049e16b826507560ea425381272ddd09ee1dc827a9ac3358418c508584ca00dca6982c329ca429a821d2372086576492743ff8a8a42121c0c2c507fe0e027fed1f5234a3ff483d8c9921dd187e3d1861f0b8d4076a84879513225c3431d810898c352bc1cd854d2be126067588c611e211836017901c893b3f4c028904f238e2a5c91d410989e200e424e91790c1a04241d58653130145e602d84e709c651b427d9178893b593caab849c952f2d9c4528a96a32b0e6422c517987562b4a8b7c4bf296e51b28b4c5091e751eae3d5890898ff010c63f448189023aa62f685eb0b423aa28adc59f1c5d3aa62d18ea895ab351c0288ad51fb945568aa8bdc95cf05042a9866d15cd455e33f8aae9c770ac414f8e3aa2ab53fc5fc513f86360c4c55782fd05f247ca63bcc7705fa0be48f7501ba27e047c08e901aa27f417408c9134988f28a41c1453d82fe05b429e4bfb988e52aa4f8c1830a26199c52681f1059a27c40924aef94824d644a78479292d1b6e3428bfa8c230fd40a3c19315de21ac0a394de8ac7166428a8a2b0c22274c47486db0f9e158c2ae81a9269644fa8a2d3a10d3656441b041478012001c0a346e18f461b8436b514386320ee409e8d60a27f11d441e46bd84be1af289ed5dd024944e62849208a26f48bc18191b0a25f394c0068e2ea243064c05e511f8232047c80f511b874a34be6978bfe90fb064ca6f841910d51146228887d2d4d324e1cd854d1925443eb6190daa21b064ca719510a217047c08c9058a04b00ac0149024a20f064c86b50fb805600a481050a3805600a4813508183260bfa5afc37f16bd40661a494c89703578c3b4469f97022dbc34f8b7a9f3b25dc8b485669f230c0c77d4f01a3ba0c0c9514eff88924d12753cea72bfe3ae2754d16d2ac53946999817d05d92ffeab194150aa22ffcab2464f808a4d6432082cf03e2193c1154e398a1239da6dfc5071b7b14146fb4db99cda01445b38e529b53493c5b38e50989b578cace46d78cc21b5a3d5c51113591e0e3c187aa86b30d6408f8c4c995b18f465647f5881a1e0c3fa4a3fae4a28fa6c0c1410cd935ae17b825c9a5f152ca7d4cb585921984022864126b2066c1a394d69967455ca4d91e6995b52cc6c34af995f222e21e8c77707a24d44b014caba8f21904b9e4c95859206d23d5c7850a051a56b7082d30cc234cc2018295004207d40fb831713860eec1d4847f1eb61eacb328694991f2f6404b8ac6851317e414448bd8d9622f2645c47108ea36fa144c19705120e1a625c55718953226284921e930313c402d84e713021e52439c8732b1d321e3c6878f243d31e633f850298ef3eb417d8ff898eb0ad415c925098e314d42e3471d85f20bf477f44b7896e325c38e4897912e52d2635c2f905fa4782509c4e32c9e284a634c57b0b2256c2622c03909e21e544c8805b0c7a154c29a8c4509f6138a328d6491a5e194262cc50724391b46368950291e302fc47847eb82ba1faa62bc2f92215314e1da83b32b9506c60d881e698a34b74b724c4f9c423a0c08d8e38989b047480c48478dfa211a56ac2b315a9311e1d58316988b016c29c8535093a008a621cc61005a349c44d4c418772103259fc775167d305e6c0862e8f4f00e4ad6943d129112ae30f87a70955252e38196308a8f1e544c893332792151c10c8f9c91bb4cac4a588dc982720cc04549ab975636e207bc0f715a5) (q (ReplayFast.packedGroup 6 0x532029c53d00a6001475240dd8dc62cea002c0dd000a0fa407e8699299a526c38684eb203903f60d980b90d32143430781290ae224a41898f2f09d603f21f4c483000a1b8c06e83e919da2cea1f4c6990e1a1b8c95e8df507d200a4a668cd91675120e00286e30b3214343078a291675001675280dd000a120c0d980b9172a1eaa241cf2f090600143d5c6990e1b142c27793ed008a2164b0a863b0a6a159c32cc3bd0ca6573a241c0dd000a183c18d81b30d3213bc9f68045273e2164b0a87c70ae2530431d81390f561b941a68659023e3bec2418f4a8cb337846f48dfb0236120e181860716e1001606e800509063cbc95e899f2039120e2758f2f085e0c6c2cc850d0c1e2e3a002cf2f1e16001406e92bd090610ba180c30126a6429a241c57129820d3409b80dd257a06cc34c899f048a04e46fa8f91023e2dba002c7c71e163cbc2758005085f10bc79143f3970e0f5e081813e84f7502c16c842724a9001606e81b30d32091406e84eb1f2206cc34c800504f615541eb854f26ce06049ee837328161dd4652856887af12c46fa809f10da0d2446b94c72b623ac213dc60f0a1a16642f385e9062a120c9ee87dd0a9e1df409c850308fe023c13d81a8800b0374275860f1f221434258809f10d621b445b834911ae0f5c2aa95b11bde3c9477993d3298e0014758827f03025a921ebc59903661a642f385e909061f2c1eb8503011e0fcc0d4827b08ff27fc500857b13290f5e04f886d06921a6433686291bea4d9ca638eb6848b183c286859914520114a0f8091058607c44708383019a4b049ee824506120c1cb1a8061214e008c18086591aa9091628689ad0c1e1664514869b07ae110c521940b0fa611ac37296352081037675280dd1e5d07460cb8b7281bb08c406e40fd8dbe3c2c17e8f4b0c0e30cc2928acc81bb037401b81b30d32074428588ff1412016c2798aeb184e03f404780ed109211fc17e82451402183c29393df140626c43659080848b160c2c8858f13fa2654a0d8a0481fb12fc12280fc88ff1a64076884905fa27ea122c599097e1c343e096b507560edc12295c101c258820e8cc7301ba13d4769848729821be40e88f031e423ac41c385fd10d621bc4478a590f0226040b78ec283a313d4a608ed308fe3c2c7a38f3f1d6e0bf436581970aae046c5c58c3b03a22eda639c0dd18e63b4c6c68f0b1e8e3cfc45e85fd0aae3c5c0b792529b1b3c0c7908eb1014b065c1c3886f14b20292639c6990dce04dc3a04b8f9e163d1c49d8f228e83186c2868599145213d49f684870a9250543e592390bcd037675280dd1e5d10bea9e8f3e81bb099405a84f508de24e40448047022e539c79f40538a7a03747528053085e37c47828ee300923634a1382550e8110be02981b3017237d4028842f0ae213ac5c74b9589de15c25c7cb331e152dce0c98ec8930b13bca6043e9823e06cc34c919f299621a4790885503264b7447b83e91d924b94a9584d702d23be435081390dc20b244b18b9480a73a940298f2e8e8321b42758349133e31cc0a6405380a637d4217d50d1e7d0d76372898483ff3c249558ee080a710bc307850d0b3213bc9cf94710ae20d7437283571e5e06cc09c80511bea047c7a5860716b626845b481ff03fa140c5c78b730e82014a217cf2f00a210bc95ecf2309da37d2217cf231bea00aca3d88552995037629e842f01b949161c1848681bb0374752484f909e121a06ec0dd1e5d2bae28589cd09e6209e295861b0dcd03769228ed3090e26342a1863300a23adc785811b00624c0c413886b1d9621dc45180dd02de3c5a23fc4d1036613d401c848708de1be47858f3f05fa065c2ab8acb151a11fc575442f9d4a3b4c2174d5f9abe4b0a151cf171e7e0a8c77d52abaa7a3b9a217c53d085e49125f2c0b50dc6451436b442f80aa14f479780b51d6e046ca73846f1e7d0a8e151842e857b0af45f252539d6e3cfc8938ecaa4931b8c617524583661a640848f22a28b13d424385bf0a612d9e0249427023e00ac12a949c95f307c4161914493830dfc57c8b6692d727044b5508f89da2cca810d0fb20424634847811d19ad49062768c12a47345b4652c1112cdd1fe602a80a280cb01943f688bb0aee20143fc8ca49d5f3abc6f552339be613b47904f099bce13b47704c118bf63042725ce171c4e392cb448e66862b0c542f44eaf9e063abc8ce8f08a447072cb3751efa7d24c0a49dc6cb05fa0154981893b10da1eec46b95ef0bcd36367828b331dc5335e05f94dd297a3632155c30305560fd4acb809e91e3067426a453d8a7a23c489d4a6f8106593c07048f18a7a1a6453788f11e6e02b40b892811d1613b4906926491e329bc275853d0d3202cc79b817102be12545098cd71fce418c86b88f12531335e29e8cd723dd29be29e869914de3cdc05681711fce418c9408e8b023a00a402494c910aa4b74980809f243a55cc7804a6f8a7a1a64537817102be284c7f392652502435c6eb88c3253129be79b853d8a7a3b5c53792330d3244c471b84ed244644a2919c4eb015205b40bf8571210e23b48948f89202e36448a0522b8fb62f8a537ca6f1dae1a64911d2231077142c0468965007e216427796150e7e1d4cb2785491312159c3078511298219ec02981370dce060ca0a87cb0f3205b4b378f0f196e1da441d5223815e) (ReplayFast.packedGroup 6 0x3d2c0ae87c31d96262c77d480980a62d9c40489cf0dc602dc445836f9bea4af475b8f3f06de3c8a404cb6700ca0c6c3e386e3016e27344e7869909ea2634243803928064c8442381410df204bc3ed84a31e7e3c8c7a585570f7a328c633880919412d9e0298b658a0a3d1a5acc5051dd51f0e33082c90f8652dca2e406580ca16b429e8b5916ca267c76984eb1c6e009c56a911696cb16b429e8b6516ce1b8c18d87c70d32267c9b386370c7a01446a6872d280244244a791f305921b8428d851712c6508c3f7914a96cf3b4c71b4b658b5a2d7e4fe853c96b305d40324b49a44a481c6eb90ae962f009c4344843823a296c06b90f710c5035e15d8a5b10ce218c454887919be210c06b42078c3a583206bc20701ad28162fd948c80cb16b429e8065140a014458b903b202e387c59982b11b2e59a430e84eb09da1b1c827850b0a512c5e58b811d0e5a23148d88091169219848f99225233a5c9c90383c9215d2d2608e88c510512c5e71b8e5f162e05ec7364b178a123a6417e8a5b1b2a217c72992dd012219848f992e51d2639d4ae4915b00cd2bae284903c95ab351c56e4a05940a2b5480b861d016e273c3718c230a6241ac82784eb1bae058c8034ad5940a0194028831b0f8e16b429e8ad51a9a38dc39691090122198472491f30c6e18f48a09401233a019c8944ad58dc6187405b89cf184614c40bd84eb07960124045885710c2296c927919d24750f2e30e853109d63a4c73a83cb02c638ba52dc02f2bcd28162d6853d13fe019402885ad0a7a28144fe4a1f8a1249ca502cc23005e280408e850924e613b48ce94c907f64ab2500c5091d31035e01780d680cb16b429e806500a200bc34c8a01222e042417e8ac525be44a2500c17b090e26bc059846f0df213d430e8531131a00e47cf8a1f0c3a13d4059898d0c664b4c01c82f5129208e43158a051f3e1a645008a43a3f640ec54b91b0943f1a2436f8c6f157528160b18f189403142489f406580ca05bc03280510b5a14f45008163202e449405a898d0dc618cc8a28a970dae4422500c16313f901962d6853d00ca28043d682df0f561b8c50f4a0182f627f24ffc50920e5019602885ad0a7a01940c249fd8a12451a058c7a309662c5c30f9349290e21041b4873f170101964d7861d016200bc34c84f5131a121c237940317a614c42a186f90b8a2ddc371811703ae08e43ed806521d64ac466b9076939700e427a89490e1204ba198c48b055e0cc24d8c53d01be014a4c8c9890acd2316015804904aa527a2c1c11f2a26356c2c1910c9177047c08d8e0e88a3122c17e819308a2543c2c88a888b9f10540d98193173a06e665b8c8e81bf037c027c2d11fba1a64b1181b305a220ec0c181b91f7e381c68c8fcd1fa6047c2e7804f09da3fdc36582b711763eb489192db1ee223140b2834901163d8245dce65059a05fc09c8b6b0a4a2d920dcc6992c4606cc168883b030600f4054964308de13d4243898d230a1be410c80850112015ca0d81b911763efc2458fcc92f3060c921966302fe4162228c48b03261142361c29d16b911468c7953685a3060c0d9869908a2588c41d82d105fa1b0ca138871119225e44c88db32486173c45e928e92f3060c6d3923b0b9e25e49394991830613b4609817f1a5a173c83988bd208d1b0e0c18ccd1cda39d42e788bd1d310b46b118e5f242605fcae99207207613b4a9e82d10115139e2fe855888a306cc34c899708a20bf4054964302da11bc732829901ea06ac1898b9c88a305fc0d984e7132e481c81d80a902da11bc73290af244a44dc36140df88a2037c4c84995823e046c6fe4991811a06cc34c899104de01447df8e071a2e3f7468c8255023e00ac41d8fd3285a3fbc2cc850d0c1e140c0bf84670272060c6148a5f012e2d624c8c1b30d3201447ee80a902123b4c23784f5090e060c7e98c931ec21be47f791851f9a17f462540df88a2037a41acc9923a520660c9909881bf06cc34c80df106a060c41d881900a2484c740924305fa0954a13848b055e556240cc05110322d9c0288183036639d4736817f26060abc09c8c931c3e21ac4d888b705aa36e241ac0df03661a6441d883524264a3c56a8e80906b014440c88351cea2bfc939483580a2423c028805505fa3a6441a86cb117a060c6bf89049033397c903811f0056305427694c905a30fec91240df90322aac054964302da11bc27a80df05a20a648c285310d8e03d44c8921324860bf46b14991815211bc0b680f509ea46140d981ab090e1be44c88a8d0aee2a3a4c8c0a902da06cc4c848198152444a228c82f08a1184608d837f169111463088fdd007e060c02889950366012c05784af14ae04e4649816d103211440278fad1f9a3dc40068f6088a33f1c7ac8fa708a23daa40cce011bfa046c40c4611932a02bc0c181b3009604e42578c93266655cc0b6861124860144740905923a611448664611853201444e592510c22047c532837f20e527ee8e49051001a4312308ce310c2239524e5c299139648ec98391bc9397272c08f8a6506fe413c983902a939738bc3088e529363046c5af49958d322606053817f00664c7c0b6818314b611bc27a8487131a31848c285c5047214c420886e506aa4c84915405380a63cda3d5c4f51395120e28584e522b2003cb0a43e9aa7a3c7a07ec34904a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9402292c11b1e087c831941f236e16641c4817b0b8a1154115c22b28fe08ba22ac35106aa0d04116855b072e079c1d485e519aa11fc3b283032061087e96080b70dd213bc27594770dca273c1b2812f008a087c2038389045608bc0bd947e880f1a64203421f816e51dc37286e92582363c27784eb139e185c1b2812f008a0b5c1a88355068211b411687430ab60e5c0f383ad0756042c22a916d00c2087c23f8765060647c2236c69925820e24203cf010d350e260f9801f0a1a507c8db85490b321d3cb5b850286cb04bc022869901220b0c0f883650c6a1c34602840727da1324180838904c611b21c4c1f105860244853866b071211b609e846c8cd7156c236c66b16ed101e34c82c3008a1c340f88091180a11b432183010982101c131813d170e19ae30e9062880f02dc3aa840688db07c41618cb5008a535c960822f268e51fc23686a3095219ac1a3835f0e161874af082d920d11c2e254842902f641a231accb5016e1a64a3b86e90dca13bc8aa906286cb07c41618091025e02dc02286990c6a0c041b2870d180a1c2c26487e3020604f4b178263214d1f8e5bb861d16e63a2c08e8a6a8e1707c402280910d321c3460282c30602190c05b84eb09821c2c254875504c604f45c3861d0a42591c34d475583e20b0c04880b7214e4f9c1c48521027a2e1a385c4eb05860c040f88091180a02dc2038263027a2e1c30e85210d360bdc0ef8366827b040c09e46a38c4212cc372826926bd101e16190a729ca4e64b268b8686cb07c41618cb5025e02dc34c86170a1a51dc37489ad0dca13ac277840722aa0634254898329761f7434d82f716da272427e865704c60d942f6469b8ff23a2a31ac1f1058601149f694d7258208bc275947f08da0bdc3fc817b1d1511b621d869a825f011427a898d090e11b4321812f0c691286a019063209e41ac83b902b0c3a081c2ab85fb0606128231ac265016e13d4a0184870d32480c4c68643229e230c37c8e4508da08c431a8d6906be1424950927325764ab430e8c9e8c6b500c0228397044e14248f68303254249cc95d92ad0c3a081c2ab85fb09430d0461c412f84ca02dc0449085094204bc38588da86df00645b3949b09d61a641b782310c9e1a8c0ae8cf51e1637d47658efb071a509c78b863510d51a8e2c58df48b23011427788592c2a4fb42ae86430aa5162e75b8c131e150dbe02985ad0d3202dc19b8b670c8208c416d8cb5293651e44e786e309de26640cd94650cbe4c3c310945127ce339412f8319077632ac1b7446d816e13d41329412880f067c2d284072df104d60ce8c1680cb13d437180b50f5614c427c862d0c4501662828ed88033016400c8065179101ce236852a80b3006476b40578dbe51da00cc06500ae162c02c813500320f7428580510a0e0ac40398e8b2cd22074366862125490f760f18051005e141c5b98ad523de39ca00cc6990166480c27a898d090e006404286f903c6014428386992c920bf495286cd0bf61ef444b86a324ca37146e190d723ba155c593808f2a3219845d48b1c83c7141c94c413580ca015c2c58c5900b1021636f93ee80b3014402980591bea02147859427118a2ccc435886f0afe164408e84eb257a22dc48f850b184e3cfc6798eb72a0217540218efb033a132c3308d871d95021648d8df480b3014434c92031e160bf47918699240613d44c684870df23c2c0298039003201643108f4b0d9a363c31b873f0166021433d91730a3a1a2409a8131011253a4a628f3f18b63bea09ac0390282154c3ed85370a06005c46881e3010502167a586991e7e155c3de8ca106be30ea02cc73f016614c429592d3026e1b7c990868909f62ddc0988135108e154c29c823f1c8a0214a06875519722b3200cd203090e1be401c898d09ea02cc4428239026226dc00c8089002e016411f935329720ea41ee8b770fc60574310817327861b9c17a827a903b095440e458b9186185c02b882b0a0e230c1378617130e01444828f0b1a8e231459985950b22162c2758bd7179a29446c7498796b2241448dc91b15fe3d1a48dc5051e1924164618df490571434032805301020144745921d103b012417e82b11666241427586c70a51202604086990ee220744c58c89056259a23e1c0b728ed058605b965280af202418d87c700ca0584283805683cb02dc58789870a2e0cec3f981e5095220aa324cb8104d1126e31e8551282d09a641f849b1081028e3f793d11235015e05b805701462dac371888b16e6499494c8dd702ba435a051c9cf16d5015e05b86990262583c46184f5131a121c32494e90112500c99086f9008e015c1348b770be6272c94c92a51b8a05743e190d71e02028a4e5c4f52806263499081311186583c24386f916ee02dc32480170a96154434c89cb024208e425187db0f5e05742d585030a3a0b64952416186361f1c28380b716d61b8c44589cf02c2418c932919d253105860b08e8a96e749942768e8a96d71424950498b8a123a323fcc11d07b1058605b8699110a480c46184f5131a121c01c86e328062f4cb068847028217cc09787db09464a6495282d9275633940b0926505ee1fe486b480986361f1c4048b67139e1b8c02980b71116262c95e8f231e7e3ba40ae8eca93171b8c05b89cf026213d432494e90112500cb06804700ae09a42f98f3f19ea) (ReplayFast.packedGroup 6 0x4bc0f880911186143430b804509d613bc0e4941f0b32068451485c70a0623846b9816312fe03340f281e7982627fa0f2c027009202440f281910d5e043401180610ede0a6404a885f10c651ec1a4808b2065079658b811d15d5072690e8c1320c506862cc8c46827b2cc44438b24825f230c50040e186de006418d87c701c104ae5858b1b1655048e3bb87ae82271bf438186ff0aa2558a085cd8f26424b02073c70d016e188425986e501ce4b0413493470e6a19241b440e78c8604f2072c50524e5038628380b7008a1a6408580e501c21c34073812b25821324a3c8643027a13aca118175254a044c2908122822706842b289772d1e15ac38880fb02261ebc10987bf004504ae34c870d01ce04bc05b854f0aa21be45b981c9098204f474594230255072634c870d0a9e2dcc37c854b0aa24fb41c587690d46072429081231b8a52c2091c6990245072605b81a10dc6519498741a1957605cc8d340e78d321c3409780b7008a0b6c16b80e725821324321822109d605d4745813d0f6a4a940d081172846083c29081df0ff506861ec83030a12477a09ec621069d039e34c870d025e02dc2a7855116e63a2c0738d8f179e1da431084b30fd6079a073c6990e1a1be42a780b701ce1304095cb111612160478083d881cf15442a782d705b602dc34c93ed04d21ed4073852102474a940f286c92541039e073835526b61fbc95240e781e2079c07c82172bb62f8a070c0e5021604bc05b86990c2e14344e794770dd21b942779423027a130412180e10952128c0eb942302ba05d40228b87041e039c0e682130246044c3a4898882471d4c2b4968d1d510386a11813d0c76190c0ba8045024604ac10f817502e6182c070412b825608340f7836103920c649bf8480824705745c3817303ce083c07387530f6a06840d1821b06c231342c6876502460ab49544243827a18ec3218175008a0b5c110821127660d54107821f0eca038609581c901c24dfc7548061093e0edc66a421f8a124aa2107cb87021a03ea09ec175008a4b0409e838b0d7a083c1ad8830841f03c40b981e70f6a03e40d081a3042e109c9fd413d85ae4ecc1a88355027a03e4116413d83de083c07881e707de06840d1821709324fea072c10b025e02dc022869901220b0c0f8813d0602087c3868c050d465acc0ba8b7301ca090c26485211d16009c0ef836b06ce094417b8af084870b0c02283010d3213042a582430fc23a2c5868b1116122c542c086a107b1090e1dd830904b903960f8804501223014161813d060202dc0728b8703ae04ac0f880912976018407040e5812202dc26092d316ee52dc095806101c9087e0f882c3012202dc02286170a1a51dc374815d135a1b9427781731e32195c086898900460184121830715f104f60f882c3008a4b0407c822e821704bc1b2821f021609d483182750c82190c34c870d016e011430e834f18de04f41c48263095209fa131c509164241ea09ec0450d32190c30e834f18de1c3413a8641016e130437c91ff16ee13ec0a881e9094204f455d89c9234d04f6131820d027909d634c870d04ea2dcc20342758c82190c34c870d016e011430e827506761324275834f18de0e241cb83cb2b2a13ec602817b170e04f4a72954a87970f2c254835b14890f2e30e80b70bc90e5e30e80b70d3208641cb959509f630145c3815103ae07a41b443978c3a18d21c4d3d10fb61dfc2e3434f816e12cc372864926be08641b4433b84ea187434c870d0c8202dc02284c10df2500c8ff8d8f09f61f8c0a8813d03d20ea425687e106760d1e50084ed143d0cee2198303186a30c42bc8c3284eb187432086990e1a02dc106821103de07a44e4836104ea4d7c2e5827f83ae2e1c2b2853b06e62ca213ac0b709821be4a018d8f03ae1f8a12fc509255907a6af1914282171a64097825f20c6042c34c870d25821be49f680b70c3a507c2a488db03d2565427c83891b1e09d40cd91a7157509d634c82db20e641ac83b86c9100107a630e801f03d21be427580b70d321b9437185191b1e0cec51e81630ab609fc114834706b6108c13a83031c3e0f642bd8aca84ff0a641aa8275060609fc425887128ce387a13acb212061097e9f684eb0d3204bc1e5840702174b0438680b7008a1874a0f854911b608ac13a959509f60e5c131825f069e04f40f3944502164faa1cbc22d072e24ac49e427586a208b40b1855a84d302dc022862109661b9429784f90d4620fc420826905b60b5c59f4269a89209a441f884106d21dd413a8d4e87974fb427592c1025e02dc00f845507960b6c371899928ca1cec3bb95950f663a2c672811d05ee0f621e5c6990e1a4fb427580b7080e11b41e5811d07b20c0c25fc50923d911b6960941f0a92236c00f93ed09d61a6438685190cd61a6419d861d1b1e1be405b8a3d02c6156c114835b084612fc236811d162e2c842e691ea8ab7156c1cb892b1f1519ae34c801f27da146419d861d2582363c2758635816e0d542f2c433097f0c0c3fc8a0088672c84219446d8a12395222ad3ed09d64b0409780b70d321884372852f09f2101c1c4c4b3289212fc0f7941f1a9e1e644209347179e35841b4421f86ca04bc05b89cf28ee1ba437284eb09de087c2608389080e418a1c4d3dd236e05ec3ba940a843f02dc37484ef28ee1b944e7850d0c2e)) (q (ReplayFast.packedGroup 6 0x2bca3e874481c716b4006898d090e007c39f943d0c8a1eac2868065001a16b40c740c98a7a014c4d880af003e386c720803f2ae64ccc08d8e4f05ba39ac54b94331381007ea9091e2801b05440d9801f0019030602080910cc20b3c520935903e21b4423c82e10c7218fc1808317022a089c1de83bf0756092c07180f312be0324075837712e62ea4ae1400d8d320b940a881b300320cec18980ad02ee05c4060804900c608cc2d68319241a09bc0af834723f600342fa834f200223c4819434f826a42ba1a3c2fd06c900368d791672072003485640c182a206cc060801f879a007a0e7cef31dd23afa060c34701821a640a881b300320cec056817702e208cc2d6920d02be014472580551c3e44bc73640c18d320b940a881b300320cec189815102be1a640b88a132c8600cc0568177046616b418c898d090e13d432886330d121a0c346814108b602141e287db03be073c16c9255069e03040ce900d152e425a1a7d031214a17448e6434782a206cc00c817702e208cc18c924f06760d1c7218e1d1b521514018837f117221e4684815f1c590d1e0a881b300320c6411985ad0d3205c4b2180ad131a121c27a86890d061a340a0845b010a0f140ef87db05b24ac219dc0ad29050b960d982e52c46007a172c151036602ac00c4233836614f4049801e84431b34ae341d78cc20b3c520935903e2531423c8bfa810700dc0414151867606cc17280930a7a05c405681d70632057c0a885ad0d3248340d892ad03d249cc920907283d30884904415185ca02b4ab99623067605dc928803f02be06cc049853d0b5a05c404681d706321a649068151036201241a78ffd0ba64ab20d8ce771c623a542e88e2082a3188425986e523760da40f483b7048e05440d84221a07a174485841d786760b940b8817724a2057c0d980930a7a590c0bc80b30632263424384f5110a190c10c8221028239943db808912e210440eb82330bea4ab2041c4f300b623fc50493b11abe020a18cc1b30d32230c1728093011a14f418c850d015a185c0b8815f139e34dc04c805702ee09bc1a382fd06c20c4c1b3835b06cb351c54c435b86b60d947174367a4aa35fc3008bbe86cb36ac7cb80bf1c490d8633082d525e63c621adc03f0402394a1a3c1b305ca024c29e8319139e02b40bb91fb00ae48c43c786011186057c72f835b068e42ba1adc2e50632273c0b8903a868f1514317887f0b610c6617288c3063205c424a84eb06763a64609907286330b941a3850d0c2e59c40bb81b3012614f418c962306810c660d980930a7a0c641a0c50524590c668fe81b3012614f42d687b502e202b40248699241a55cca2a815f06820c64928834f1ffa18043c795a918790d3e4fd917c868f230c74c833b85ca0c660d980930613141429e4307812219844d692fd04c50b960d9801e85af02341e842adac3a1a52155c60307fd09fe1ac8c4e81c31c4407042758a1e5892134c4ef0905098e167943a84bb0c6c6404243863612da115c4fd1581044e382811283eb07d4a5b421f8daa0b9210dc50f1aa1085e2879550826315345e040e18e0e243200fc0190d320dbc070801f042e1c34098823129365334275821b03cb0794a13886d11ae078cafc909083cb0794097421ba99a3162098c6990e1a086c0b984870df204c20b9ca01284e21b446b8509255a57e49394131816613d44c68131011205cc10c8c7514c22ae42bf8ab6842f007c34c88c302ea085c320949b0c9e13ac10d8267004e509c56e886b04a221846468d6f0a0e355a10dc17518b1085e0ba81a08427141c5b9420d8a0e4a82097c5071ce5007e34c801f0e1a04bc118949b09d6072410691ef1cea304c827420da0d6304c749412f8d321c3410686990e1a02cc27a898d090e453c32186f9025d08360e481e78d321c341a381e683e73a640f7c4ed24e5079e0f38e3903cb47bc74941c99cbe481c81d919d244904be3b4812f0343141c5b5412f89ea02cc30e921f0256163c2bb8b1e803f141c46186170d3204bc08581a12936193c275831303ca072446181b728f2526c320850d0c2e011434c941f0b3234fc0bd8a292966140c00f822b03de149434589750f7e45e20f2c6990c9e0c4c745949b036e51e4320850d0d32507c2cc8d3f145252cc28181e503df1a3c3cd83151dde353a0f2c5251cbe0bf44ba41a18d32185c28686e70a5213bc27588c30342079c41441a19d16166472f8e3912763a62097c8c30a1a185c0978641293651e40db86df09d606848318e8b182648720d0c59918be521a097c8c30a1a185c02281a1025e0e9c38281371aea1da429482f109d612ac2038d28825f0684461850d0c2e011434c812f03ca4fb437484c90c7607bc02481f316e613b40bd8163218649cc8e382ab247507ce34c9649062607242cc817b0a9228a464b82f1282a301c5ed87cb0d42302a0f2c1a1025e1a64189850d0c2e011427584ef039216640bd8d73192e0bc43fa96b303ca4b049ee86330c761e243cc866d1ade140c433885f13ba27ac2f7947b05fa1a7433c920883cb1664514817b283e011426081e483df21642c889090f96488a0f2c5490456007c0f985030e361e643be837115e50686461850d0c2e011404881a1026e1d6462941a18a1a26b44618617008a1a6409781e527da132431d8909034221645b981c883cb) (q (ReplayFast.packedGroup 6 0x41b42c190e0852b0124928950d20da210c8cc42138042024c00682c3030e0da4162831b0f8e07fc032811f01fe008434c8403052a0a8c69982f704260f62151c1a100410a5628584ef2c9e0a8c14a957886d3003416180210126063a1a6c29321cd0b1e828884322f90b0e0ff8065023e0084013836902ce0b0c2758507220e21a2161c04306d20b1403280fd012207fc08f80210d321324265873f0a960b1c8b7834d05861cfc16394350c560a4417b81ef07b10d36048850b10b2593c03395cf0522159c2ec8c7b069a51c21b4c0fd06361f1c04881ff00ca047c010802706d254341b584eb0a0e21a40c990d91a76435433080eb1c910dae34c804300ca03f41b4836b0042024401381ff0992132c39f82c7058608e4a1a862b1e320a646b7885f10c64b741a495110df643121b5c31b0f8e024428584ef10b25854613964f0996262429a873f266e159c03385d9024a31ec1ab947086d3019407e809103fe047c01080ff06d213ac28383d905ee4a8433082c90dc632540fa82710a36056428143698d320c6c3e3804300ca03f415180910992132c39f82c706d20b0e371804309960c6c3e38021004e07fca8682c30a0e367c075926286d3083401042a38122142c27788592c2a309cb2784cb131214d439f82a28587047c27680c518fe2dea149c60322190996162829281ff018c07f8064820b1c3413084ef10b2038c2ae8cc905c103fe07e80b504ca00840ff84f5046224e40448047022e083423794e7255903de1328e45011200dc16190a7020a03da032c02101fe019413383670042014405a8699100e47741b4926480cb03fc01080fd04ce00842838021001a1a6402880b506361f1c048898d090e201c39f8dc52542499416382c901d6019494c86f92496155c15d8ab886c32964aec40ff81fe0084028802f06c2394ca5282a51096219c04a4361816a014401081ff090e13d4237850906c21b8c2e0853086c347b41b092ac86d354ac96a94a486b339dc13f8e9500aa539a07fc09101fe198416486e324921b5c3d4835913b6019c666859f22790d6607f924923e61b840ff8be51cea3a747498e6d00aa065c1ba8ef081ff003401081ff00a203fc5558a0081ff0d640b48359140202d401c898d09ea11bc4a4816f0c5603fc4be804706d2539c08d89fe86d341ac927811b01ad0d661ac8ed314010d661ac8e1f1c5e54a473a4359816a121c27a846f0df203d40d58a89151a15dc2be857f151e0d6430d8d8e86cf141c0104361832e53aa1adc4ef0a16309c26384cb2ac216cc008806686b329dc3ae8a92869f141c9334295852a3594147434789de58545ea84ca83ff00840498019001a07fc3718bc906032664320947905b62cec7ec96ab0b7e0ebc1dd874d0e9e354c25c8428850b13b490c4261808a142c277870d2c2a309c1c141ff804207f600689fc81fb142401040c589da306437d4021868e0c0419b80c5069e047c00680530c061b8c01082db293613ac27780fd19ea32aa07ec06302720984119402186020314029834f023e180c88683370092018c00681fd00860084028802b1f22027c4368349299613ac95e84c9099633d4765850b0a9632b2010c0430dc6047c301910d066e018c0488661059239240fa81ff00560a14010934100561b8c36b87890c06047c02483590dc61b5c3c48e49059219840318c9501fa0d8c2a192c7086e13241e0851b1b0d008601586e30dae1e240218603023e0124010835985ee027c435886d12220d242d88ddf2995008637186d70f120b240218c95292a008407e8543099203ec28d843d02b2253a07ec3450b62121448980fd06c50a160248063111609c495e82f715be532a0ffcce11d7a03ac6c3850b03fd07f61808053018a0d3c1ac82851d6e0314029834f023e01242a28efb0606027c435886d10ee22dc1a480db283207f40a6428580a6047c301910d00923af47568edb005254741818ee7127e027c2d2819110d621dc45b94d90176002c142815a86b31b8c16486d70f12014475b8603023e01242a283450b621214487891325ba0d2404f959f02990d3e18c8347905e0c0218cc00d1dad0c065b380c5009200fcb1180af14ae4ccc16e830124a20d1c057933305ba4944006804b06b200fc52b962300a241cc18c91ec868f26c48c88ae123bd0c662a289c0860314140628309009600fc52b9623066e26c487d804900c61a648fb8b732996215496e8f01013d0b96a57839b0e86580a170d41527d90a8e99b826a84c3012475b8c1b1e4508ce0938b7b1722148c53a41278d8e2de4290852514e104568df92548193442454b9124818b0314b1180c9066e045465e81270dc6054616d8caa824f0314b1181151b7a014a08ad62300a608c45b240e38a1a26b2062c0c901c6012c0628df481d71434b8540c5866e012c00c85ad001a1a6405a898d090e13d4403854b01d6045409387ab0dc6143429880650df2188c02880c502a233a4a8a82610f2e1f342048edc82a30154151412780962d9208ac5ad001a2d943d5850d00ca062a075c4870a9602d427a8337009616b40068b650f561b8c28686d70a62188c3cb8cf52e61038e064804b00a5032606480e32c4603ac6fa40f38b221c32075c00d0d3216b405a8265006e588c27a89390112391400b8ad3024e063a071d62300a5032606480e31bea) (ReplayFast.packedGroup 6 0xafe07e821304ce024c03982a3800a3a2a133c2fd0a0a08a4b2180a909ea0a640be8c7f2d424944044804709160944aac9300845300143a242138426014c28482291da64a82114c0051d31084e28285071e8d03fe0028dbe81fb03f407f802101ca590c054898d090e13d416a81650a8e1a242a596a10a5a0e8c286800d03561a640108313226e489407a92070aae2e9207fc0fd01fe008490e81fd812626c207fc0fd03fa03fc0ffd6430152263424384f5043203c404441fd8b5a008407680ff0152263424384f502ca05f407880f901d247ec0448a1904724d4413694b907524f0c24c40ff800a00842828e6081fb031407280211da64872072c021000a397a062c0210a0e3c2a060c661059e03040f894c50a1a269418340658a1a4bf2002c065000a14f42d6800d0d32031407280fd01fe05cc6a591f681fb031407e80e5000a018c010800d0d3207f4599805100e2526c320947901320b9c29280f9195609cc11441fd82e635346a580dc82e713b489440fd80ca001429e800d0a0a451a072c0050042003488b40dd807e02344b2850b09de585442c964f0a9626244758566818b00140328318800b047c0108005018a037407e88c51826014404c949b05ce01c407282d10a4a3714655906281fb031406e8005004203f404c949b0c8251e417382d10a36149429185430d2e55a43c4921d2a1a047c301893f0b62064448988f902e624842cb40fd80420374002806500e6487403180211b0a047c00686990c0607f408f93cf0042099a06ec0c5000a047c032802100a60374a1388c510de296463e805119ea162c1c68f16818b0014010869903fe03f416880c505fa509c6098871119203943b892a120c604b40be924a81cb509c08f886f14b2304c9e78c7d061a05f410940c585a2008490e82d1023e018c00686990c06039409c80f30466008481d920700520312072c11f279e0084072426782ca42ba113c17d24a107f609c91f704660084028920700560312072c505190d0376032804f80423c2a002c11f00421a6427584ed000a526c027808d007e56b499a80510c6e23146c292070a162164b2789090a6a262469b8566809f047c032802101ba3c2a002c06501fa0394027800481cb03f40fe84ed00c61a640ff822701e603945b94227a84e21c446482fd09d6008434c817d044e09143b8812d2495089e0be942710de296408f860318fa4434109c165217107fe0328b6683fb13b408f806500421a64785920705a203cc90e81650c06443485740fd823e019403980dd01f9079e007834681fb008437840738b5a26c2032c06501fa01cc0498019004200340fe94cd222e03fe609901680e7024c07e8073003103f60328027023e03f4a65919f10aa0f6418182fd00c600840068093017203fc0ff84ef2936079a0ffc021244a47cca3d91a883cf018c1378571109a2a7a0b9c021244903fe010809301fe13bc912947b227103fe010800d017215c491240fd80ca018c010800d012602e42758571023e03f4a4d8051118a543491240fd89d6267c0318021001a024c05c857109da047c34c80fd03ce1c3490340fd933e018c04980b90ae2012434c80ff01fa1424462917c81ff142c413888a81fb48248b09033240a0afc3bd40dd918a0142032c065001a2f22039c06309d613b4a4d807280cb009c010811f00ca141c8cf83d910d20bf41818193243646b4855850d0b4a253c644406589d6047c0108065293601444628c5880cb13ac276806300ca01ce010800d012602e434c807300421a643868173240d01ce28680730a59019603180210a0e2022010c065004207fc07f8ccd01fa037474c402183fe03fc133802083ff019401081ff0d320124013811f0426519c181850910d621b41ec8877069213ac276850700d2094412280452936267c264927320e6150c386850b01b653042b8964f06fa0d5c1134245a9364a82109c02103fe01941098245283e0c6c3e3811f004e35dc1b7808f0b3e0a8ca65919f10d221548f281910c1e1434a3d85e90a06471c2ae94b3097d0a8e010821300ca13aca4d84be848b0084109850723b9084e34c800d0426019407f831b0f8e32d4130824503fe047c01082a301ea2c5c27584ed06d6267c8619727209d0a8e34c831b0f8e0194109826103e20244022800d01fe32d41228c0503fe047c0108a1706e254341ec8dcf1ad5084e0328cb50545019602882c7004201940ff836704260da41b7c11f2142064c2c18b172d5e40aa1b4c2c7004201941b38213009205a4815884302de46f2163c02100ca0b1c1b3c72d00a10b1e109836723b90b16a8691e68587035c927421383fe019408f802106361f1c07e821306d20b1c1b79249058a0b0c2cc860f0a1a28a41c193dd11ea110ca8384c7099e13ac00a96cb07b10dbe163800d00ca03f410983690042024c0c242c78426167c0b7800d01fe019407e821306d204e418d87c7012207fc08f80210d320b1c33082c90dc61b848f9894f03ea019c4b1837107b20dbc17b851b04e10dc6a86836a86df0f6417b869e86d713b493642c7804e012492882950a1a183c514838327ba23d4a8384c72c3e13ac16385df29950da60ff811f0042009c34c899f09d60f648cf886905ee064c0b490e70cc20b2437186e123e61a4c64a942308fa4394924879b0b86564421442c3aa1a)))) (q (q (ReplayFast.packedGroup 6 0x39e408f8558847f0014109c5072539044e08d8a371c25038600292a2819341bc161919a80b350f46c0404fa036046c71140218226143c277939701c2309c2a58bfe803313ac4cf8b72801b13c402d851309c61e5429a9538800b003402780210a7a024c00c823100090036006804f16be00860108059000a00341098033015225a404c823f009e263431980510192405a11fc00500b2084c114c2d52c85075e520935903e246940eb402180b208a41098005009e00340b29643053202a404c817d004200ec046898d090e13d4346868901e203e407496a10a5a286404480470a1a08fca5c805107524d3414181eb2a3e12642f14283809e0034884422980b200ec1098201015200160068005009e38da110c0a90076023428584f300b629ba109c505009e00348a34059809e0014006801900b2141c1188de480b30034027850700b1072601980a91921039624585ce818b0314566861518b903165668ac70c2a12ea060c6c72e85013e0608021001a1a640278093007e031407288ed2c8602a44c6848709ea08c417482d511ba18cc31e80730626154c29a81c905fa2b245658acf09a612720e4c02114860142072c04f000a039406f8e8a81cb003409c804f000a008434c85ad0c06039417e81c90236084400082830a1a084c99a84eb0466049c3668c0f1d3a0c4c30a8b70842700fc0468c53058e1904aa185af060d00062a2811b2a3a000407f4211807e25948fb96150c7a084a062c0c1009e003434c821101be121c4c6873f018a084e38c855284230304027822901be0a8a0f2c717286907260028e1e818b121c4c6873f09ea02a4b21803f011a478ca1e88470282154c73282e30422086429c8ae7031202242868ad307522eac2068f5a814b180c5b8404f814a031428681e500a616b402781c909ea08c4622839d00a2253c79189671df507260f281c8809f013c0f2c0a504260b3c1188221018a143405282cf09ea0e744a781e50462084c0288d95238d0b3e10982fd014a003401080c5000a1a6470f81390172143408d8a63062647cc4a785a5030d084e0f280a50042031428680ed01ca263427a8231073a140c4a7867b29824274109802d059e217c283889301290b3e01092dd2a5646c2109c02120750796052800d0042031428680050d3213bc42c8c270aba079417e821302123112109c4ef2936143442c80b90426222c29585d902ce140c1898e3b22ad07962868d8501da23ac4c68e5e818b029406281c9090e08c42a180511d6e3cfc01880fe839300146fa40c58d32029406284870462237c2a181c903ca0886167930283cb183482780ff24d9072606284870a86008481d802d244a03fe08d8464818b1a640068021014a02e409c80c501fe0a0c16385fd032e0e1c283886b10de0a8c4308a59246a06e4028949b0c8206dca0f8d3f09d61baca9e9042837300bc37940ff80420722062c50b09de2164613888b0a56257436f82690c460d6c31e86370cf651b4a00806707560edc9ef93f5097a25ea052cb67014a03fc27a80c505fa008400686990a12141c079813b25423754186413b89ea0e7428680391292048447a87c1062624bc17789dc81e703cc55540a581fe031434c88df0276014c28480a5260621bc52c92ad2bb241ca052d26f014a414209dc0ff0d32237c06286030a0e3cfc1c381e510de155c52c95d91d6103fe00280ff1402014a062c02101da36140068699018a014c0dc850d027613d41ce8503024203cc110830da9821d04373422180423222079c10901e506e6062805300421a6409d88df2076046c89c805529ce1424913413b800a008443d8dea81fb588418b83b9075204ea060c0fd0372030417e8021001a1a64186822103fa0a8cb2180a905aa059418981ab01ea2a02186c50d061a590c054898d09ea0cd2186c49b02fa00ec04680050d32099c62982c705a25cfc183c0051cea01444b38e5285a3143469b866108d22bb40758a2e858f00146664267811a143469b803b12ca585442c863719962422110c17d05fa008434c81e30442590c054848709ea0b5463f86f90626298c565857f15910886301800505060a240f285571ccd078e28584ef10b2309c4ae80dc818306e407e80c1000a078c11894cd1d15078e02982fd0d32099c76984f5058e078c528926500a2088495241e383c60e1c167c05110d600bc1588d2684cf014c17e80050042003434c80b90426099c16797331d150b3e00283dd133e13ac14185fd032e0e1ca9e886f14b2060491a8e668507001474942218562124c11040c18372030407e41e5832e39c41c341678122198403340c18c0616b417e80050042003434c8167018208c4a4d8313017213ac2778acd0a422b443668e9d1bea18540f241678d320a0c1638487131a18dc02882cf0a0e3c5c67a8cf31e465594981816710d621bc76588b7123e54049ec8efb01c63cfa167c2fd0506180c24582892a1e141c67a8cf31e7e3b2c0479738858f13d44c68a0900b626a463f8a0a857f141c6f74283800a141c6fa42678086142c277961510b2222cb278c270996152c4c4813711d6518a109c84912e906e6109809301fa0bf40028021001a1a640398267057e3a34b2180a909ea0a640b2817d21b24944228848b050606e215fc21301fa1b2c15f9643015213d414c8c7f2d42022402382511205) (q (ReplayFast.packedGroup 6 0x1d6a1ddc50f014e282447f805b184e19344ae898d090e00e4555854326aa04c404380ed27be263c10c81d10572264a081c50f1262143c08d81030b32183c5148395131a121c27a873f0a92530409b936b29da266c513875d0bd10e563078a0909e604f4499957728721aac4cd875d2cdd040e081953d0eb5040e053850f02360eec4c684f5090e150c2a483cb03564f9439f87630df200e41e8812112921c5c31583950e12040c04888191371040e27a93e5090e263439f87630072143c2818883243e2ddc037810301a2008a1cac31b04ee0a8417783d513c6220c1ca43d1835615242a1863b07821c1c389813101ea26e21e5c08f0b3e140c3328121078254f42848cef19e250521e0c3c1005a03fc6d08da328290f066738ce928290eee2878a0911fe13cc3a8864d12ba121c098935513350d562828e1a85bb122c3c88344857b124c3c58344827b2824352893281db143c047859f0a06293418d84f314124f94352816f1266090c1788c09097617045fa40a7814e03b4089c005245d03b616e80a7027a044c07695770cc60e9428a85991b0a05b451581310c1e580c9ee818328161ce45c181a18db232dc787876924c1044e09e82dd02fe029c09e81a105ba0af40c181ab0272044c1aa83a3832e0d4430d8c5d09762d2a1aace5d215a5b0c81c43518bfa065c5a942bd827a05b416e41a185ba04f42878930827b029c0d08f0a814f0b7400282bd074602341dd8599014e588c02580af030605b4286860f1252013c09c958d0a0600fc6499573266631bc98c969706a20d54b018a3d14e204f45328a7714be1264303968a877f391cb619094814f029c23743bb87460af416e83bb2c46012c0578183027205b40d5800519260efca8683970326438a1dfc0051d2e391c7378e23032e18421ddc99713010e8e15e81a1067b00147a4420b815e1b7449441a98962378c6f6887d1bd1044628a89d311d204440d4845d041614042b142bd85ba0af40bf86f505ba0cf415e4397823e297219ec1390dba143c057852f125256340c19623007e0e3cab98c6f02da17040d596031296159407a8397023609fc08f88bb1c22385470e833d1c190e5e5ab8b4f0ae62d4215ec6f505ba0af4b5782bd05ba4e7c1cb81a1085d0e5e16e82bd0683166430786dd0a1e153c9b3816903024f7439c8b830682274c2f387d528150d0608881a90ad2082c1b942bd83420af47a343378052467c8ba8f4110aa5304a3d84ef1e490af615e84eb03420e8c09c82dd0a1e1b749f2852929820d040d581d1072e13ac613898f066e220c263839b969e4c842c48b56872f0e8c25894e724650d0616e82bd09d61b74a6081a1257a05bc1a042bd83420e8c09c82dd0dba0af41cb84ef298206ac0e88b4c872f068416e839707350e8e08d811f1bc10e6e6f78ec32a263ac21cbc3972a7a37cc76495131d690e5ea3d88551bea45d475b42bd8dba05bc15e8f23130a0d06287808f0b3e140c3328a4d0dba0cdc2778529184e220cb0a961f001e01144a584e31f3a31042b342bd811e167c268842f00aa143c2818665149a1b743078c1d066e4dac682947b26ca21543d8940b079e507c26782f3004a202c9e982bd1bcd0a4618586670522515c98e42dd86820b7490e439389ea02a428792e10586465a1a0c2dd06810e36287803f12ca13bc613961512961cfca1a953902ca07e206ac03f12ca0354b0a421d843a5c5216ec1a105ba0e34002801f0dea3cea1c6c2dd03420014282801f0dea3d3218cd4e32629007e0259623003d0b7618c92a106320e34025827f027202bcb118005266655cc16e8e992a1a0e4c275971106ce4aca1c9d2510c0640945358a712992145c42d82d714b229e4469841b084a299c53283930fe90e3618c81a11e8d0aae3018df7023e0dbc766808f000a3d3409c8eb91d4e08cc2a2800110ae216c7a0891114b2242c1d280650b624ba446982ab0322200c2aa84a512b63d3a18cc1a10632143c36e8505071a588c02580af2e2200fc09c931f0a5e13ac16e82d71d1617cc08f90fb2a1a29d453c94c90ce2216c5398a59295e071c5328803084a04521c6c1a10717141479b4389a9320ff427e88fd10e617b21bec02b00523ab21b8c7910f1604521b7c193264e06fc001901911390da62588def0aae1d1a18cc00506320d9c2828f3a86cf0234b11804b015e00fc98f957305ba062403280592d2e580a18cc0050a0a0c36747950d25390a5630180051e8637e40cb846309aa155442c8f26834320a428481a10dea0c320d0c509052a06840f98e99032646820d0c29503421424285939f09de09fc18686dd298214a42f9855925590a560d083190a1207cc19a86dd0f8e3a6428780272996215c42a8861052a1664a3d90fd218a47240b7925106af0aa46b74295804e532c42a88f7023e467c9378dd121c2529cad8808f0cca198c2aa813102d2285cab18294866b001474f9279023e009c8cf94cb07f64aca18cc1a10a1614243e3939f09de09fc613830d0dba530429485f30632388474a81972bb2539c44c804711aa596c99c43198632023c44184c9008a0a560b7829486335434870430d800a4ae2183c34f2a7a3032167c507254d0876243854b09ea263401c850f11fe016c613911b23f225dc10e8086858f14ac161c6d90c450a8e05a846e850700142fe953d218e) (ReplayFast.packedGroup 6 0x7ee28789310725079e3678232824f1414825409f808e027c83941039c3a54f470b40d1811e0f2204fc0470a123ada006c4f527ca121c2a4898d0e7e143c18d8c2711fe28844ae856726aa00341d085c11111026e2878d00808f029c08d80d1013e026c08181270c061514491813d02720c1403e804703ce124c45f8345113622743c78877069249440f9816b2a4e38c20f3cea124f613b475090ef009200a4035953310aa31448fa4047811a145427789650e7e154c29b853515da138499c86b3008e17c40c88375037d01f636c86152e26255c5c8809716d20c84195832d16e22d6c5ba824100f9049e04d80d12541040e04d809f0a2a034408d80a70636040c0938139017225b40c3806503ce07cc28382aa824f263424384f50e7e0e74b89855321fa14d447f8127117e47d493d95831e9d049e44c92dd0a0e3c94a358efc8207145418d8127027202e44b6818700ca54cc0f38102824f371c4c6848709ea50f40a0839d121243f447f81028137027c068811b014e049c09e81390136180c2a2892305ba07ec15e8339a4aa05ac8754305ab5a29b42918b8483f71b6430a971312ae2e1404b84c10ce5026e04d8515023607ec19c85f30c0e3a4493580292d8613b437d830521b90ce65b982330d9e4a920fdc09b0db218545b98e8b24ca45d4a2783fc813700fc0468515023613bc4b28c272c2a5c4c39f943d0aa61c6429b853515da30dc270933926421acc0238b770be217cc0c881bf0a0a226496e809b05f2477209ec08d074a145418d80630152590c8cb898d090e13d44ab8bd3053259ec0dd88850be608641ce92e103f6597c28186a70d5230240628b07160628cc2488a9c824f027c068811b014e0c6c09e8139017225b44ab83a5024e180c2a28a7114da578453c878b0a123d2a0f3c4ef111604dc35284e103ce1392093c31b027a02e44ab81272a66061a162c5091e6d04f627a839d2e2643f428281278236049c2848ef6824f0a8417c81272c32231c4e341278a123cf204fc0d1013e049c09e92ad00020d64746919d24cd04f6053831b01720b1c0f9830705563ce2093c0a701a2027c1c9898d090e1cfc2a985370a6a43f447f810300023d04937958323cd040e8ef8f392b06499a04fc0d10236029c0818139058a143c09e83c1013e180c2a2892305ba493c0b590c11c5a00a427686fb024e215496e94a72dca199c84f409fa4c63a2402a84ed2d8645d486a885d10aa232496e88f72dca027c26b91db05ee191c3338c3f21ea1afc24582b7231a1b1c19c43c18a1e00fc046811b09de2594b0a873f0a86154c29b85350a06138435285290be64a6449182dd249e05ac86f413d814e03440818139058a00041ac8b7302790d6601f811b09de2594b0a873f0aa614d499c804729cd0b1608d831b01720b1416383370c0629c431186d925c213ac283842e866f142479a42c78a1e222c27782c6858b046c2fe800114e2188c36c92e1111613ac09ed53d24c9040e068839301a2121c4c6873f0aa614d447f875b023617f40cb8001063203b62848f1e81a3029c18d80d10272143c08180ed011a0f740b6813d02363a542738e30827b06ac05396c307824382076c1030a1e034409c811b014e0c6c05c896d01da166430795771252255c5268a710d52181c53182f923e903b606880a7063602e40818139023603b42cf81ab21022972076c0d10272046c053831b017225b4081850f149a140c07682f9058a3952076c10301a2029c18d80b901da07cc09c811b14c61aa409e87f906b104f619b8df68207143c0688139014e0c6c081808d027a0f762cc860f145200fc1eac16d07a24dac9b2960303431ce404683a50c1e060c5c181a10f610f4609b898518a50f2e531809716b904f6053816d0356046c07a813c8783046c18d839583060e8a09eca5d0636060c04b83a317ce2d12081c50f01a204e408d80a7063602e44b681030b32183c49489572aee293453886a90c0e298c17c91f082070344053831b017204e408d8103035603d452e410382360c6c2cf90fd027a3bec15c8102827b0c6c150810394c205bc17840ed91161a9413440d18a1e24c4287811b014e0c6c06885990c1e2934514898d090e13d42a6854927ca53043b1813726d603b41dd87d5282a0bbc3b689e913de163c4f140ed827a0e52068c0d10236029c0768103078254a487343c1823649bc27390c4820713d4243898d0a1e046c047859f149a140c09081fb07820154a738f412b0632ca076c4870a86263447f8aab01da4d5460081ab2102263a068c50f1262040c27593e50a1e046c053831b01a2166430794c1149a28a409b813d131a121c01c8c6f0a924dac1dd87d5282a0bbc3b689e90b1e27ba1ddc60f0b324d74b37413d89d6530430793e5141204f43559577287259bc3ae8f0f134244742c789a68447065c2ab8ba081a3046c08184eb0776029c1e581ab01a203d498a886b111e142476587811e7d034601c84eb27ca31bc24386f9131a143c1e8809121fa0f042d9894918f62e34315806f044603441b643d1807231bc37c831b1682065c1ea83d1078220921eac6f9007213ac2fe819707a20f04090894905de0f5438b888317450f062a485430c760f04383871302610f464de857d13890f2e24385490a862634275850f0236023c2cf85030cca04841e0805529ce))) (q (ReplayFast.packedGroup 6 0xc6c02382c3004200d402082c5063612ec30a87cf115a1b64645907f096a0f6c1f3883701de0e944ec40ef863605946bd825d05ea202a020c169024900d601a811f00c600841618047014e0c6c0208c0903ca02340b2817f074a1ed408a82230c0e31b45ba80ef24a21e2c85b8d9b1b32064c5d68f0f147d088e604811f00c649540778603254903be6368b752bf64f0c0778ad8822b029c02382c3006a0c6c0108063008207940b2817f011a0e9411187b50076172428785230a4e56b42a185510a96508c12185f3023e045495d82dd2549088e3da8c09023e018c5348b0501de57ec9e1849924a249543c5924a83cb029c161831b008e008401a80630082302405c807d0cce25eca999577031501060f280b912ad00d601082c3008e029c18d8035011a0594162817f058e30243da82ff0082088c3768c6c8447143c0bf808d058e1ed401d85c9060a148c29395ad0aa2152c111942304870b643a785e10486314c97a42238f6a3a8408a8223056e28ca182c7b50dda2c1217fc0a909ea31fca118af714d2165458142c78db2185448e42c58a1e12ec3af8cb70db21f3c30a97130bd617b429d84d9284909161b88d40848717842ee86b309c1088e75083711d21079604686d90c2a05fc48e41a98152023452a8a0911fe27342ec807b8d4a019a01ac0210586011c053831b006a02e44ab8c09097601f44bd95332e6a062a01ac03506363b4c27a9713181212ec0c584f52e2650e403d8120806b143c18d939f09de309c099821d074a02e444581371a5e00d2099c08f031501f618d807c80f70c6ca99824305e22ad403d85f717f901ee03d8bf30afa16242ca8bf717ea289c5b1407b80f6148c5b1859317f1049625d8cb711d103b693087a1195d00d612e82f5063600d405c895718125c1a01aca0900b6062ca9980348083181c3018e908043029c02382c300420104092816502fe047c076834d253503b60d5924f0916047c031831b056e04cc0c980ed012e2d149b98b9e8267141486a4125aa1a0082020c02100c60b0c02380a7063602e4020924f09160da40d4836b024a05a409941a98042018c19c4133860a3cd2092c063014e0c6c05c81ab085e03b40c9850905fd03b6031831b150e4f841cb40418042018c053831b0172047c161850f0bfa065c472886d10de235c52c95f9038a122c60492510db214244a282c71e21008602081fb1d26011c0108041024a07ec07683510ef21cf2092d39712ca07941aa40ed83f616b49cf80192a7a39d2020c0210586011c053831b04ba0bd402081331d2501060238ed3008203b46068f4081db141419b4041814e011c1618125090e1be4769831b00420bd412e80ed24a20104245822324cd03b6053831b0586008412e82f5008e049424386f91da606a424582230a0a03b2111c2230aae4eec5fb41a983521de42838f108353142478a4133863602e40cb8a7f03564eec0b48ab50916440a010c021026607ec74c413380420b0c02380a71d323b4c27a8125048a01042838f40824b08740998091048501063bc87608043011c02081fb004205fc28283508043011c28782c3008204940fd80a70a0a4e7c7448cc71cd6393c010814f1c5501061618047014e0c6c16280b906d206a404890fd03e2010419cc507067101061b48041180a314c1a8854f0b361674ab183af0e9a16dc1f941a9858a14141a8816903510da69cf82c6843b5afc10e42c59da614141624125859a07c45268165024906a628481a88587011c0be82c286b3040c0284355811a4e7c1c643519d120064a9e8e7282070124081434585f2554c68642c38586141c7a3850505850ce6053831b017216b416392bd085d0c1e1b48df285870b0c5b58f36860b142418342c38302011a155c50f0a560b0c9704133890e263439f971509ea016c099876911fe25749aa821d2e1a090610c899313de16544f141e7a62e21b443788d714b248d463481bc8207095439b814c813f2a4453e832f150d01f617882431569011e053831b008e027c0818127027a04e40f3807d04fe388483290510c0644348049533205a51ac437816b14b2320a03ec08d03ce0e941aa807d2e26418c12084ed209d090630195ad266a1cfc3d7811f16f22dfc1b786cf0f220ce203ec355023e01f4301906280fb13ac119807d0d9e41da0f3c03f011a143c2778965184e5854b89873f287a154c38c85370a6a2bb461b84e126421acc5bb85f10be606448398355023e06fc44c92dd04822df2093c03f011a143c2cc89310c1e28a41ea4103813e011c0fd810320da543471041038206027c02381fb03ce0aac093850520c1049e472886d11ae57e409342ab9c3638743bc8e1683cf040c04f80a7008e07ec09c803f011a143c27789652c2a1cfc2a985370a6a43f428184e10d4a1ad429485f306aa047c0f381ab200a2d1c120c2f92055079e08f854302d6543494c82dd249d040e04f80a7008e07ec09c831b02da06ac081906d04fe0e52081c03f011a143c1208c530556040c27595ad03ce047c2768d25209a220c1a841e78df232fc70e8e17110617f40cb85571769040e081811f060a181c0f34305a0e254f482a42aba7ca186c2758103023e0d448354241807e023428784ef184e58549f282410c0e387c287811f1a5603d44418b52848341c46988e250bfa065c441811f16a5) (q (ReplayFast.packedGroup 6 0x39bc85d96c302fe412203fc16d006901d601a8075015211ba03ac0a70042006c01a816d015205fc476807509160c6c00281ab008e2a1c02083e50bfa297408d906e80eb001485d9049247a02fc13e846f249d00d60108005006a01d416780350a1201d60108074806b029c18d80350172008403f80830ae213ac28484ef0669020e03f8021006a001428492b32a1a3a7a03fc021067901f608f85fd032e2394a7081c4806b0084002803500ea0b3c01080350a1201d600280ca806b3b4c01a801b030901be00282231d7500d600d8021014e001403a806f006a01f416780050a1201f67a68f3b1e36180c3c882b700fe01f42d8407f8916245448b88e7114210b48d19234806b01fc7a68f3b1e3600d475d406f82d2029c00d8005004201bc03a808318ea023c032860f0b4a143404e90791bba494408d802d091602544328a59037a0644b3785e90efa2634243862912110276002801b0042029c03780750a12020e28685a50c1e28a4047806502d233e475d811b0106181c7a8810909ea1d0409040839e9a3c6c15b8cf90c1e0c6c5b4884f05e101d6010800500ea032c03fc509059d01d6010800500ea3d3495985fd010501d6010800500ea17f412e40758a12006c01080a7000a3c6c7a1809d02123c9a037c07500dd01f62a1848680eb008409d406f804200140378169025501be00d818f014e0c6c00d83e5004203f404780050b3e01f403a806f00f226cc03f850d0c1e28a406280cf0a124ae2067c50d000a3d3478d848b056e2f64922871c818b183c2cf850d1452023c03289b305e20bd41468ad300460f7c0678d3d11c21cfcb84407f814e0c6c00d83e5004200144d5807f010617f40d24083800a006c01080a70a1249449598109013a49e203fc0051e9a3c6c7a1848b032e03ba03ec08f00360084053800500fe11bc2fe831b07ca493c959848b056e2ad403e82f5010607c401b968f15a62bec1f68579160501fe053831b00360f9401080fd034e183c062857115fa01fc1918aa4834f006c01080a7000a26ac02081970585069628492b280830c6c547861b18123b9200dc01b02fa01020a9c0051d1e047c747919302064782065c0cb025501060108041000a04ac09dc507000a032e2828f4c80b3208c40f8a87064e2a4200dc0410042029c002801b030e016483390792016180c0c9908b037e013cb2188ed149e0b8c829902f11de409a02cc0410036061c010800500b214340658115822a408c8744115a21e3a3a065c08d149e2634243873f287a2b9a02cc0050042046c0c380a70356011c1218059027229745a9852716aa06fc04b8899168a4b74196832116fa543c7194059800a0084121811b11da0c640a9401b82d60084002811503ca032c0208021014e0c6c002811b0276006c05c844b14c20164301854514e218542838f4d057a3d4202cd2a705723cea00dc08f0636263424384f500ca1cfc4238059086a112c2a996d90a722ecc50c8475034a270c1e1828f07c6006c505413b800a0084020811b03ca032c053831b034e02e453484932546180c53886150275069e2d2808f0636263424384f500ca1cfc02c8553080614e450c815b034e0c5c8bb888483cb032c01080a7063603f409c808f0082263424380650e7e01642a99177129504ee2838f50825745a495340cb82d6032a083c2f923d1032e00280210082090c053831b0276046c095844f088e10d422580cb020e02e446f898d090e054c39f83190aa606442d38c48820f29c453c8a6514ce298431188230e561f942108a7a819704ac225843500420104053808f063604e496680fd1356032c083815b131a121c01c84f70e7e233c1b68ae6825700140108041014e04ec08d8243063604ac05c88df131a121c39f8847287a154c38c853902a6015418c94e703223d0c7ad958303c9054e0029271000249a2095c0a700420104095813b0236001420a8a6909261224163814102a629740cb82131e85054e0a181532ade299c53d87730d62291a163c11b000a121c5368545061904ae00280210082029c121808f063604e407e89ab11be263424384f50df21cfca1e85530b4e14e40ad843f0806110ca378ae7025601e428f831c82570b1c311890702550b1e163851d283604aa163d08302a90b0e959825d8a123d0a121c5fd0c064a720f2c40323d104ee00290670a0e3aea020c183008103be7a185fd175a186c2938f510d9e2eba020c1810042001408a816f0082121401080a70636001408d80ef21da54a49949279256613bc08480b90ae103be002802102de046c0208485014e0c6c077850d0b32097451581e4822b3aec284907880830084053831b000a010483c811b02de43b40c9952924f213bc0848139017229742b881aa80830084002816f022a0104053849300420c6c121825d01721424286859914560084053831b000a33e47a8884f02121c743a0813a84bb14242b884eb000a3b3ca89846f1bf1090e01085090447001408d8ecf09ce3d0a08ac021000a01040b78021014e0c6c002811b01de14342cc8a2b022a079605c8509000a046c7678cf9032606f444c92dd0142213c38e41158c1e1664286897b14d224a42b8850302721d7427986af183e289c9ee40ef808e06f444c85091d9e4afc7a140478326065c87140418a123aea01ac6030236151416e4021814e) (ReplayFast.packedGroup 6 0x4002815300de03440278187022a419c80582931c4504560028114830f00040a9806f01a2023400d803f105e20ec0c38c53047d01d67318e6f1cae0a7403a418780de060c000815301a2001402781390356011c52e80af07463a5c871906f249e598c91440d180de000400d81c900de00cc00d9521011a054c08980a92c86080414c831301a214342cc8c7912510346000815300de060c00281ab008e2e7402082f90bfa47a2037c1530002006c0028187030a1eb412e8139009e01bc286859901924f7451584c30982034405c896d0a060f44ab040d18dc63f62037c00102a60974002804f0272006c0c381850f5a06ac0238a5d01721b8c7e289991fb213e427e865f0cba09ac068806f0ece0c62135c31b0f8e13bc42c8b4d06ba24241cd425d803600040c381850f5a054c01c898d09ea08c424381090a8615242dd806f0a1a11bc1518a51298228ac1dd81370d12545412788eb0fae005c067c39908b223346608a0a80df001403780cf21c641bca949270847f14342cc860f1456119c28142238a0e419a0a9c0010036196c36a850f02a60234281803f03ce07140c481d105d25c64b01961504270694abe41e7807e362432d850f011a140c36a95d50b320744b0196151a722cda0f2c769075637320e8c5370105071632d850f011a140c36a85b70b7a53f404b957c82a700040a98186837f143c36a865b153629444ab87cf09de02e435d8259067e4c220d7c65b0daa1a3c41e883707ce3fa20aac193032e074428390d482a7006c32d86d5000202840aa81531251055600d8001014205540ad8184834b094c6b6957a8257143c32d85030b6a04ac2cd85b90aca2e1a0adc0010356006c28786d50cb62acc3d680b90d1e222c07ac2531ada03d44b7827482ab143c36a865b128a054e05c8fc5030904ae28786d50cb6140c2da822b0b72516421540a1803613d4243809d8b8210aa00cc48709ea1bd47d788fe800300640b280008043001473c87791d2d000600d801902d60084002812b013a04e4027882f042200042d2850d129e0284077815302b6055483a418f89160a744464155800a45d442a815525ba48f4a3591c082b700148fd903f02aa45d20a9c313000a4884926815323c231ac17386c281430c4c7318e6f1cae0a7417c83ca80030014050811301de00d4000906f0ef2414a000c00122ea05549274035800a4934245803482ab180c2a2885710b6244443b8a590b62036c21288d2813b04ac00d801902d6008404795210462263424384f52c8602a404e863d0d061a24346814108b60b5429c8aed0c460c4c089815514320224136932308620ea4a104155ac424bc41f28154825705b400c40ef89da49d2050c0051c463a5c0008e8e8033008408281690032169400280210142006c047813900ca05bc6ec850d0c1e28a48f9956102564f741cf86f70d0a0f3c40540c98ae2530437180b88033001401080a1003603240d2815b031e08fc077953d0ef200620c7c0430a1613bc9cb8c2710b2132c2a5895d1959056e01080a101920694002804f02b603bc02a94e70425056e01080c9003621644ae84ef0a16309c42c8347001e13940ad84fd0b4e5464135961f077a50f4329415b8a1613bc42c8347001e13944bb808f00ce197cb5a83bd07560edc4588567035e1c0c29a815b0ed2587c0c78435088619ec41c86230a51069600282951e7503260b481a70042028419e80050036013c064800501a20694669972d1ba5069e1da83b1035e4e8a0d2c0d100aa167c047812b02de0014a738e9720de04ee8cd8843249d04ae320947929365584281851911f5034600292748193006c01080a109de526c068865f0a16309c2cf8167000a013c09c833d10b22574ab084c902de131c00780c90dee545434184e5032e15845a28ba72d6902860508021020b0cf407fc00508c103be28392688143006c04780a1131a13d4032867b2981028600d8021000a0284118848711be3b4c2a192af019f00140cb80cf262a41d41b0886e819f0014829860d01fd028619e8021811e006c32d86d50a1e575428185a70b3e00846c4803f02ca020c267961518a632b2041d55d165e154a010c0210a0e006ca6a865b011e143c28185a90b4e167c01080830142180c36a95d51be633bc6c3868f0f12033c9198f21294e215448786fb0b620094a1840cf8daa196c34784ef2c3e032caae40a1803654342838001060e378427780ca8107020c2838cf28043006c32d808f0a1e140c2cf85a70b5253540629299003617f40cb80210142032c44c95d92a1a386a050c6d525ba235405085d705ee1eec10b40cb8cb6143c36a95d525c25cc405c80a786361f1a010c4eb09de029c01040c58cb6023c28785030b3e370c04140a7aa7a39cc08f8027233d02764c684870c7a154a041c65b0a1e1b54aea8d87131901fe32d80b50c5a188ca7e402187d23cd200dc0050042006c0708505257101f6245800521b6300c0f39268806b0014747807d2539006e01a817f003501d618d8313091638cc72b82f90b9d006e0538021006a16b403a807f0036020c2458005009e0274062900b0326463ca8840c5814e006c01a802100ea01fc041848b000a013c2d6809d2cc60014874409d800a334474f8e331c46064c05f81bd1136226443b841925ba5a4472b9317077e041473c4083800a))))) (q (q (q (ReplayFast.packedGroup 6 0x141489540cd848a0dc48a6409d8036000489d4021815206a427982aa8037006c00080052291006e00d808d00425bcc105812680eb1a9c1dd85e706e614d49ee40358dba1ca2010c01b02fe000401a80630272006c0b6807502e6450400090870092008404588331dfd01d628784ef184e352c03a40358036000401a40758a1e00fc04684ef12ca58549f293210a9204c44418b770c56264201ac1fb1c6d006e00080052292000400d8035013a02e403a860f29fa27f203ac01b013a02e4000850f018a196c36a92e32946222c2758075210d027601a801b000202740248027019a1b74307805909d613bc8948d0528f60a148a58855202e01ac02193670a9e0d04b9a9423022e0604107936d07b62252066c0350036000404e80270a1e1b74062865b06022acca51914100a2449484380cb857601fa062c035000227f204ec0011c6d01fe95f948480fb045c2a185870b1901d68a08dd7225101662b894c1008f1b7405c401b800200d402384f50036183c21589fc809f22b4997401b89ea121c04e81ab09ea4f942438d8f1da6000400d86f912aa450400090870892155c5dc8bb10b1e523480b401b89ea4f9437a8ed3090e2634000908700722aac02d88ff0aaa4d54600801b010e2b141204047806a16b4000808f0b3e031428784f5090e011c30794c1145204dc9b54047a946198c04781a70e4204c201ac0011dad008600090151bae404200dc001201e48c450291148003001400d8001009e01fc02c80470196008428690e9032600d43018075023e0dbc18c84eb01de22446ec80dc80eb20bc0be808d093600146688cd300ea099c1684035905e05f40028dc91b96488492680dd00f90086002882f02fa078c1218113006a008408f80ef06de438c3bc90c6819701fc0828047809e05fc027801b299a153c9b3807f000a011c2cc93dd030214341cf91f30c1e1a34a4983cf0dee2362023c04f000201fc02c801b299a267c275939f01960014023828323363a5c0179544819701fc19e4059809e010c00d807f0002001406580cd011a05f4a9080a9131a13d411884872c8631fc074845b040202242a586890d1a2864189826d0a5a0ebc1d383a91e1e1434a8a934d008e044c3118edd00b22a02066c0cb00fe0412065ced3009d02861588eec80ff013c000801b0cb61b5428795d500fe028406594fd0856126c02184ef019a16642d085a31a72545438d868f01a205f40258c0f0f660b1454d87cf049a20fcaf4831081a31b5432d868f0a1e575405c81bf2b8a0c7a066c01b009e126c06594fd014201fc36a865b2aea023405c81bf019a4c249b3868f067e4dbc10b40cd8036032ca7e807f014255d404680b906361f1c02781bf1632007421584ef0086126c32d850f0daa575431b84c104ae35b43ea9515126e0334068813306a61adc9e5957c82672acc2e395fd088a083a068c01b00fe028404681bf019610ac2778b190daa00049b680d1032643aa068c56d274e26fc4e28a270b0a26ea065c0a10036196c28786d52baa013c30786150936032c046817d00960e942f087b3042e0934abe868f05aa5b9cb9d40cb8036028430a804f1632183c03f850f0daa196c00080d10b42168c2ed80cb049a1aec27584ef0a46096432a93090d1e0c7c22687f3078e49da068c60f01a2010c307865b0a1e1b54aea8637026602e4291831b09921f1cab28405031504ce31b9575003a010c24d865b0a1e1b54aea92e31116130412b87d50bba24dcb5e93c081a301bc0c540a180fe006c32d850f0daa575402780010142023401d817d0096140c6ce817f04de07e406394fd085613ac2778c532e6e1dfc96785ab2aca14ec04b957d0e4a294c5e58b870e9602046bf872302a6180c20b884d083a0cac72f40c78a1e196c04685030daa57540bf81f90936012c0be803b0266314cb9b8dbb102a031c11e957d05aa03440aac249265504ce32d850f0daa05fc311849b011a140c02584ef272e017c2a585ab1b761e5c10b957d05aa0c44af4813282a717f4a8685592a7a389a099c4391071034635d86bf136a36ec1258247018e008a050c07f0036143c36a865b009e0344a7e842b017213bc18d87c701ea028431682df04264c2207ac42b09de126c32d850f0daa57549b3854f0c6e50042e387a30349034600d804f0086126c00081ab00fe196c28786d52baa034405c836901ea0554311896f0a06314c0fc97370f92206cab2871b15262a2c29d8573151903d6027801b00fe034405c83690a1e1b5432d9367299a186c0d282531ada056cabe90b304e9034602780430036196c28786d52baa0c6c3e380f50a46267c26584c90c4618dcab28dbb0f2e034410b40f58036013c00081ab0cb60da407a86230c5a062a07ac50f0daa196c9b3861b01e9034619f957c814300040c5407f8036362400d804f014201fc4c684f5090e126c37a86370a96087c06881530265087e21586370cb6143c36a95d504a61f542ed9731149a0ecc6d6413388561b5447f805f0bba04cc0c3c453042d054e32d850f0daa57541d884012a2904ce36a865b0bc21814b748216822b2744511832b13c1034636a88ff1266176409994be80ff0284000818b0142006c32d850f0daa5754027807f043e263427a84870856152c31180191686094c6dd973107663732037c6d50cb64c2422b868e809f) (q (ReplayFast.packedGroup 6 0x5640e780130002188432d86d50d1e55f427a852327ee077c0ad4159839e023c00980010c42185c30e85f30daa02dc093888109d6077c46581590a0e3ca47a28d451da1073e00980010c42185c36a865b0d1e143c59681dd111506fe05681770daa143caca86252ce2023432d93a902be2b5a0d8c081163101f62c6807d1472164c4ce407d80fa16144d341a794a610e20cecf1f1d8e375c79a418b888225841654173839e3be208ac115065e0ca44f6415b91961c020abc1e1170d03560c6808f0a06055c01140818f3e143c36a865b10221da4165824d1bb5004e0008013010202b44ac817902ee035430b92a10f6a494495d878f2b75035600080130a1e02b40ad8959029e05c40bc807b02ee1ed4040925102be4a8408681b102e603520adc17902e2056c4424173800205cc3c78601091a52420b9d2b520f6467493d415b815a4ccc4c684f5232e08644b8410d815a05e44ac81770f6a49440af850f02e20234b118aa70dba1bd4086852f0226077c45582d8829f363c9909602821b3ff493d407b80f6222a06ac1e9244d02062828013000202b40b8814f02f20354442895902e60c6c137808102b6185c0c58d8f0219062eb0193210219056e0a78001002602b40b9831b07a643f40af817902e2056c87f41738026053c0008171015a05dc172850f02f20b5c442895902e6006c13787d123f602040ce916482e7004c0a7800102e202b40bb82e502f2035428782d7110a057c4ac815b2c064cd457a85431b1e05cc0c5852f0dba09bc3e891fb010206764a0903683172dcc00085f303be14840ac82d90fbe044c90e4173a04239020adc013000202b40bc814f02e2221406a8b730a1e05dc16b815f12b202344a58239264216ac87e83d30dba044c29788ab0be6077c16c8159a53e43746a2926a806700cc056944b03b229520a7c013000202b44ac9623267639944f2815f02f20a64282921d2496435c8ee92a500db0fd403688e3157d04ce3c883f517e2025c525406d85f2030a02fc1790001004e02f8f47041a0004036801300be439c00d922d1e8e04cc013859921fa47b414f82f9012a217c061817b24a104ce036800111863a6402fc50900be0e2a086caa5155216142bc859315422a8c5138a5e80bf1424000806d00be05d446184b1257a043475b808b10aa51ec791410d821a01b202fc509000205d475b806d021a00049c7859921fa006c277805f0622530409b85150c2e28a408e8f0b1df60a8417c8359008a58549b5817b05e22772086c9050001004e30b8515011e05740cf837b0b4a54ccad783a512862fa40b18013068e0432085c3f5068901b603692ad021601b40008133029e05640b1820c82b307bc8738dd724e5053e0368f468267042c0368f47041a00049cf816320e65c9c8734127816e0e3a085c06d255a01b42878f470216049c106850f000201dc0f981631bae38c2093c0011cee01dc1a7410b8002027474c406d8a1201b2082c03909ea01dc05988850242252449280170a0605740fc409d935e0272036c50500d9027605989cd026e04ca036c06d1e7d01de059894680db0414000814f1bea042c79b92bd000201b40ba800102c601dc2fd8127005204748ce809c80ef3ca46eb8ed080db0004287810500ee4af4000817b02c605d4757806d1bae33da085c001029e37d40858f3682a7363c990961e821713bc2878c270092000430e939f27ca3b7c09b816302a63c2c75b8f4b1d9600a408e85fb2bd60674436886f0692247c03485d51a8e15f408541538002187428784ef1dbe058c9f2939f02a609bc1be8d7923662f1c0ce85fb1da1054e09b84ef27ca143c613804527da18ecb0a85490262005c5168a3109ca138c2fd85930d5a47e491887e916dd042e27793e50a1e01149f6810b0c7658545248130829f143c05984f523fe3cda099c0392c1e0d1c47f41058a0a0412093ceb11a8a3aaa089d33f281d041628480010a663cda078d4a30cc604c2062cd47143902763c98ec280db3c847888ef3029e3b0a00dc6dd0f850006002800100364522010c2b303d6528445295308037006c000850f0042031432d86d5013a20bc6ce80511c6e352c88b802b04aa0124074912902e601b2074c65b0a1e0234281803f0daa575427789652c2a14a410a8d87018e0742062c001228e000406240d18cce023401f8c53059a43d40f8938d061e1e140ac87f70876350c117834304e618ec321941500c20ddc29b853b0a81031600d80c4819b1b6428787cf0c2a0e22062c5052275027600d8001013901ee09b896509de56b439f803f011a143c2a983470a6e01ec2704021803600044c684870e7e0084048866721fa14dc2a980c51a96143c36a95d50462121c29b84f5131a5cc4b9c877f0032094a062c01b090e263439f802121fa14dc2a986670122150c37a84f50072143c000821d018a0e4c0549643149e465c07885c92e26178429688dd05320224362825105ee44ec36385f3019a445c2d88505122a453446491190665008600d80010042362404ed13b0a0e3b5a010c6f509ea006c06280a9004239443d3402189ea143c06280a90a5a04dc363801b07265c4c8cb85f32c860a6404683a5090e1724010898d0a8618cc37a800103fe0b8c31d839d12121a9c2f88191013a445c06685b1122a243c2f792dd01a219e462b95de81a3) (ReplayFast.packedGroup 6 0x2c6b19961a81574de4185838104ca1f7a051c6d526124eacabe408b8232009c02496ad01161bba050c5f92c7d022e2f984eb085502067968ed50f023b1203ec5df22e901be90a91332516018494b40679e0a14cc79540618232065c47294e12799017e054852c806700046c890ce804b124c7f64023806623b2009c5091d05001650484f303523cac4d793e5298216643078f330d561a94033823b009d00060128507000200140ba8080800b001400080130046009402f804900c2028404580630c9e118407791f300de351c50e885511ee01f405195f920dd028e8f9817b015501f60bd807c81170014009805f014203bc0308025009202c40458507014621549108c5123c102c6009800520e9028e002801300be028407780610092022c42a92dd01464674a3d92e5020e48a2051c85525ba018402f8013000a482cb7291ca8143004c00290750046001400984ef29360184012805f004e012408e922f00a2351c15890bf02990186012805f0092008c0098001000a018405080a280c3008c3718001016e222c4e7805f004a004c00280610445028e37180b71116273c30e817b2b2a13dc27c80b1078a01f4055906f20fa17ec05140aba33a04ea03ed05300fa45fa050c0230dc6000405b888b06361f1c4e7802500be004c002864128f232d44cc82db01ce0fac9e8819b28ca197caca945100c212a43f9907c80bf001402f80131d360094009800508c213d400080b3004602145e988c30026480c24386f9131a08c401280050c3a14c45bb8689022e058c0bd80ab245e014495780a121d102ae00080b30026480c0118231004a00147ef8b391561017e00980051d36000427a80230dc6081c00980ff004b004c000800501aa03142d6805f00c6008c0098001000a0094055803f015a0f340bb833b042203bc13790a3062648bc6a383652ba20be442b902f22ba36948e0405f80260004002805f01ab05c47a4405f818a16b400280010026008c02f80d519a237e47118e4702ee47dc19d815f1cde39e472b8c991c65035606285ad000a000400980d50046480c4c684f5090e230c0428d8f02821f6c7a4817702be4ccc22d945103be1a2416c92b720fa49f42e890f081ab02b40598df8818b00140008013010205e47a4405f879a08c46fc402380260004002802300be05c40af817920f243b495380c51d3e012431781350f724acc42d90f309290316009805f000a000401180ad02f24a9c0af90ed02e241e440388c324f21744959405f818a017c01140c58a0a020600980e080fb210c91e406180260014283806080df482c914919d207d018694e919d24d10096009833c8047004c00292b9002600142848f4880270004009865b0daa143c011808d015a59c431281bf1116076434740238026143c36a865b000201bc03e89d7085613bc58c802301220204347863d03c9008e009806f0a1e000403e8b19085613bc27594fd0166275c36a865b00461cc40d888110f461da434882cb04360964b9b83c7075a0bdc9848715053215a401285eb032201840248b7d10d621b44308349018a351cb1c8a1d1dc103166b78f0280c30afc7394025802601bc287800100fa2c644eb94fd0166008c408821b0daa10ac277865b04b24c2414c824d0e621da41d680612e6e1c54a2b82cb05ee13ac1e387a303621a4428181f912a2020c267802501aa03e404a8863069204bc02480c481f337bc6a38af081ab004c000806f00fa53f436a865b085613ac2878b1910220f1c3d189d703621a443d284ef0166574c8fd8eaf22c2396442190328047196c2878503163210ac27786d52baa55f434781af0c7a13143e4876918a60eb41d5951500c24cac29f80230d7e0a1c4da407d8daa196c31083c480df004c28786d50cb600040ab815913ae53f421580b309de035409580f900de004403e93090376133a03ec6410d1a1304137807d13aa078408a936d246101bea6a865b0daa143c21584ef025653f4059957702b64c2403781bb282e06320adc4ef0daa196c28795d5098a1b4a07cc0130cb61b54287815702b210ac277812b01aa53f400081a501f24c240ea81bb00f904ae38787752e6d03e6009815929fa00040ea842b09de055c28786d50cb6140c3bb815d0026143c0ac842b09de035436a865b0a0608aca2b8d3502ae0694984818b09d60004a7e80b313ae1eb49b385b9025651e40f0855f05d62f2c14b86b908520f1c9188d471cf503560098159085613bc27581570f460354066909281ab055c00987970f461e940ac842b09de13ac00094fd0166143c4eb86d50cb657540ea81db107e057498890fd0a06005c008808f00fa035426086f901f24c2417581b7045a55941288631129a11fc0e782f902b6141c0b9415b802610ac27784eb000253f4059850f0daa196c0ce815b1c9d073e0478b4882bb34d45c381d102ba501a0adc84523890566009800102b6004c0008157039e004431086170c3a143c36a865b09de0694267873b00de20540ac41cf839e056a0ecc50f0daa196c59641cf8c421b5430b865b0a1e140c115861d09de0694037831f2e6e19541db957a82b30c7cb9b415780261b5432d850f2baa0004abe868f02b253f421580b309de131426082531ada055c0ea807c82af140c629877f2e761f7c69a815710810566009800102b2056e0ee92e282b3))) (q (ReplayFast.packedGroup 6 0x434c84ef01ce496c9098ad50c9e560c8e940e78d32055418d87c7139e1b8c05b8133005a034c0008db323a61cb41818af100a209440739479167626649f3872682ab1b8c05b81330092018c0008661196a0b240fa827105ee4c14435886d10c20d2450e825113e6014452d9242826704bc27a8132826b141c93f4133825e02cc09985310c3a04aa099c12f021604cc059808517a61b8c374972f0002263411886890d0e484c00082fd252601441588aaf06be1f9a099c10b025e02ccb97812780024a42091c001046904360008e8282170004082c509251d027e0008384805f027c06280010dea143c080865b1566528c00a9243038200bc03f8d6f10be4b7496c8eff23a24bac865407f857659b2017c0011c7e39fc7148e3d005e01fa080c04101c30004947409f8002027c0808001008245440938f31029e043204fc09f00020384080c82f1e5d038600080410dea04049458f3122664a0c02590f920b5027e00080410dea040404f853301c20414559882f1e263bd47968ed51d8a4bdc96b8efe820b000402080e10a661bd40808f312266433c02596c320b50406741882f1be10386287816d2946196c79840c580020104a2f96231e6203e400080410dea517c74180490c12475494585332266536c435888f018a433c97b97272486060482d40c580820004a2f85330fb2588c79886f51d0636dc022831b0f8e143c04794a302d2198c13f813126d22c5a055c50f0cce024418586dd0d7e1b042f0852909de0a44a2b89531475005628786dd26f24c74333830b22d655fc048809b01564b3c5128fc9147604c432a80152c2902ae36e850f0cce0a4405584ef27c90186000927f11ca44b2020c509000b141400280410cce0244abb80a08083010403040a180024a02040c19701422392020c08101c204ec0bc80010082001487e80ff020213ac74080512262031494441018b7656b2070c005010201b404fc09b0a1e0244000830b0a662a9c36e81c11e5a3b547628df1263a4d14435888f0f0246d47598043273e05549b340818082001433380810a2a027c37e87092baa32a44c6409f800a199c04880812aee1454020866f0002041418d90fd131a13d4243809f00ca1cfc1ce97132846048c0808a4f0152465c16285e111660382082c667012255dc28a87c70dea43f4b8a898d09ea121c57680e31e0a480439f97130e36293c054919705ae1f4431385d9115d020602080050cde0004b8a809f03f63cb478e8ed500aa536c435888f020207ec04d8ed301023aca020c5090081034609b888b1a7101060028105008243f42878609008a199cb6e938d01a21e142778c272c2a14dc17040418082041400290fd0c1204ec4f880d0820b0014287809100022634243863b15c633b4675813102010016284800480cf143c03b40218a961322002c66f00020014010850f00ce0234056817702be25640bc83d32666490c16b932d029e006c37a86dd0532044c29788ab03be0b6494391d90266434a033c021000a19bc0008ef51dc60a9c0338f052e0a212c438809f2dca37c204fc50f11860412033c001063614140334021800a04ec00091d300420186000850525010086030809f00a200ac12a875718c6008204fc50f126204ba030c06100db000490940618a1e000436e804b015e05b40c189290a5e09e492182e5038206ac2e18a95150a107c541404180020402012c0011d0e5c4c27580cd04b5001628280050276011400080ad02ee057cb118179263e256486491cf241e48fc14c806d250d0016022866f00020094020800509de13d409d808d18a64a04b11808d0a2a01142cc8cdb14524d940b681a1099d001602080250a2a01140008529099204dc002808d19b64a02002c001004a145402085290dba011426484cb0c7604d436395bf0a563bd476a80b91e660a8417c80050926571c78e4041804a00043079280804b0004020809f00c200940ae813b02fa055c0b2804902fe042a012c50f000214a4adf899f0d8e4a1c93f912d239e009448c40618082027c00080610276055c94084f509d605640b68001226225e4866415789ea04be0008e8080c3027c28780450cde000429484cb099256fc3638137264218ec09a812f011a07ec0ab815b24fe44b482b8061250d056e0468183026228f425d874f1b5e35246e085ff0fd9055e73e8cc5026104be0008ef51daa3cb479980258542009204fc50f00021bd436e96230a523bd476a8f2d1e5637c427588e502b621ac0b4888f1d8a4bdc0c08f12808300042f9812f02ae13d4291809f02ba0104024813b02ca05fc0be810b838243248e7810b247d05760008f0502fe483a04fc045025e055c29086770a4613d427784eb0be600040ac804102b602346299281008a4c7c046850f0002186c0b688832cf607040d584cf0432027a0adc0011daa3cb466e8eb28083000473e8df11c6a39fc0c1816d032e06ac0204159800240d4908911119ba396a0abc00102764614940413b80023cba09ac7c71e0a483c6c1808d026104be00096231e5d043eafe810e8257000408bc50725010456208831b198638a47348e4d0162122c1fa826f01fe2f0a083c0011cfe38a473490891cf903fe6a38e8081f30004077c5072505028e33386d52d9e0b54aea954701450386282928681ab000494192512112433a062c02b2c59) (q (ReplayFast.packedGroup 6 0x13c02a407b8002192c035c505251d016600091d280ab000401296232425013e28282f9004a588c01b800120b2490c947829d05ce02646ce949b04620c4cb028e8102322d72026c0010a0a475201bc0012262000401280ad0a0a4a3c0bb9243079a01440b89059006e1a642d6803f241a057c100925b106a433201bc025015a05c428285ad00024a3c948807b006702b40b8808d037e143c36a865b03ce2564596868e805f20bc012402d8d9a12346154025801a04ea00dc6df0cc20b4c751400d8256042c04580330a1a006c00680010252009470c8e4d030205a41818e691c520aa41fa80c30502217c4258871005a273c0a38e34805b022c0008e5b2cea0252012c02d004a21ac430808b0066042c2868129000200bc0c083911add00b6012886d069221ac43080270092022c01985990a1a183c514810b003600340498001139e1b8c06484eb00d600b4396803720262cec88f403783020d5c921402d8216022c019860f0b321b8c2868a290252006c0068001205235c40a8803722a5009604580330a1a042c094866f003600340009467284e40a40aa8169139e000484d95112209006e0458033001a00040938041005a006c012805501de4e7c1a040258116049c019802d00360c6c3e386dd001a000432d94d502565bcc3078fc502220074008804d18de016470c80250a9e4db402793dd0e3e03ea02cc127005a517c000808b006602ac32d86dd02563f14921807f0036024c02c84ef09d635bc42f947b24b500b6093804100024a3c049808b005a02e40198127000253f43078116818b13bc010c04300425cc204fc00120b1015600080548137000489980412269022e006800120b20004769811680df0004020972f2429015682e804120b500ce097810b00660144013802f00aa0004095818102d2490c06590cc805b00b4017405580024a2201bc0010e5a474a019c02f299a04aa017c001001a4162016c1750255004e30e80f4801b000401b928900aa004c08c8049006613bc006850b018a00b4049819711ca1bbc3bd886d10de17cc1a48a590a5614a403481bd01720ca4371802f0066004c02484ef00aa142c00085072c8214240f6928306ba4852017c02f024500de01984ef001a0314049812b0192042a009c00d000200dc009405b8122142c2778c270706144413094c12c3e4f743349172806f00bc000800d1d0a330c019850b09de309c02a949b1c7e00dc73f819729d639340b3805b0b3e16742cd8e292a2a136c6328e491f3d016e006809e806f000400680c5012603241c2402f81260314006803309de04ac020800127ca016401780b925c601bc741400d8066034c47f84f3001a00dc5558795188a10ac29a80198c1e006201bc03700660314084403781a603140198c4501e5003601b803313ce142c02d84e9141213cc47f80c501a6000404d808b008219348998db5242a26342438347001a190c48493e50262183c3b187d5009e4a5a045c08b024d026e01984f32935022e01984f329361a6401980c501a603ca03ec6890a5101b62ff834a806700cc02ac0c5000244c2019c0010066015492d40338a1201b40738001248600cc047809b00fa04ac0459289018a0004b20877b057603e40828e83230e02d427a80f7090d04163708cb5231503e6154807f23aa08c472640e7825605bc019d6bb00fa000486585092d76026c000877b053238a4095806d000202d427a8927006642f204dc07d005a000404d84eb2d5a4a2204dc10b00925aec08c812b0002526c02880d719c501f6095806d018a024c00082a300fa13ac064810480fb026c08c812b0c1e1664286808b0002142403e83d924ba0c0c8f991c2813704ac03682a3025d022e036809b021a039c00080410dea027c07c808b0269043604d810d00023fc2086c0e7008254a4000810d29aa03ba086c0010add026e03680c50126000404d8113026654a4948860f0b321434000804100b213ac03e810d29aa38a2099c0d30002497c020925d156653540c2411380da03140178126813701b400086f5252101b6095800100da143c04d865b2946044c90095292151044e036850f0136196ca5186d50002044c85e81930266380c8e141338daa143c6178aef1fbe136a089c00100aa54a4ac1909b23e630bc86590b5056a1dea04dc06d0082000490a925d2a52560c867809b23a901b6089806d005a04cca94930310d6218404a82b50002338a099c00124b5044e0368001028a497cac1813310be044a0a2c06d0002497c94680552a521dec86882b502de491a099c0c501260004307947b09d651c42b881370172183c2cc850d1452213c8eb4113805a00042848095056a0ac48c4929523ae125c92340c5825603140b1800121990316062813300025c9c0898d6f0a12051437480b702ae48540bd8c7482af05ec8f98390828b4a2c0a282b12936460a089c133018a5c9c42f92dd022505568d591f324290516908928b0dc6081a089c0012512530437480b72426509c94886d500824a3a062c001018a0412073c0010289031607384eb000213bc0aa89cf02260314948411382aa0004089925f0a663fc2089c9cf0dc602dc099806301a6049c287865b0a66454408983c70fbe22ac2028abc82ab04cc000925b24264a4436a850f0cb6529c422885f1a8e0b0414c8d6e81cf13ac0998063005a) (ReplayFast.packedGroup 6 0x590c0cb829902fa01ac91f4049809a01040008ed3009e3a1200fc01f009205b40124049804a027c026804100020194054804921a25c9c7424065803e000c00689b1003e009402680410002434403284af24bd019600f8025013e0134337952902f2026a024c04f003f007c010c04d0082000c00680010a7a4a1200fc025000600040378021003e39f2010c06f00921b9401280af013e00a40104049813e000c032804902321bbc2ff92a480cb0094037807b009a0104032407b80f632c400192a5032e01342ff87bd0d9201fc247878d12d6203a03fc003249501ee0018e8a80df0134020800300024a14012809f009a000c000920f0d960e1c17e88712b922324864812d02d648fa035c48b009a0bf450d404d809a01ac001800d000226c4948406b809a03840e2802480cb000c000928480b3196c36a868f1a4610aa027c003001a26c2026c003014100de06f853c805f000c0068001230226c48c4402180925ab408c84eb2b0a1bba005c11901b1001643a86568007000c0009291004a001401d804b006e06cc04685ad0002143c08081651b12196c36a817d2baa140c00583a515da0b14051804d009200bc2688c5300422cdc27596030d1e0334a28404d822a396a017c0250a1e002c04681010cb6140c2d6800502fa0e9405180370366012c6c4804f000200bc0748d851b2635c4496818e805f0094287800b011a040432d85030b5a00140be83a5014600dc0258d89009e000490091c3246e03fc0c7400b804a023428781010cb6140c36a8d89006e06cc00281650b5a000406381f9085613bcb9b87bb005e02040059258805f0094002810102fa362401b8165009616b400081071cb5002e08086d50a1e196c01b81b3004a00140258d8902ca031c21584eb00020704a0286470d7e0bdca5388c1011a140c2d681f909de5cdc3dd817d009e02049279183242221341984005801a00040178005251e0094017803f0a1e002c01b81b3011a16b432d81e70daa575428181d12c2a580c62981d92a325c640c4402f8016000c012800120ba3a14017804d105e485a026c001000600dc87c928d009204640279189004a023412a8103029a475c42a866125ba0194a6f90d0805f00dc005800300023a14024905d0232013c8c48025005e485c12a814d10ae215443b88a325ba537c868803f0412129a017c001000600dc0058e8520ba43e494681b3004a16b41b3400b804a16b400f8025000602a4000800b252200dc0d980250b5a362409e8392801700040379216800716b4012802f028600dc0d98059006e00bc0c981430d32013c0d98025011a0004282908b009a000c6c28d83242a396c02495112d7653cc0a5886b206a02ec1f88911111e00ec0be92432202582491891ab0dbe198416a8ae5036a1dbc4d181f7062e1e243cf8797075257ec38d840b15da03ec90885430bf216c2001c02f006e064c845804f004a02340009537038621ac447806b00064224b04800b1aba35648c5915323061b7c33080eb181d002e01b80030002013c01781932a6e21c446482fd009a03fc1984003800200940278037005e064c84581c32a6e21ac45b888f287e01ac03d81490006002c05d964507e2228c02681430d3206cc7349171208a495412a8b332a0200ec36f84eb2372303c52882d5036a1dbc31981ab0cea270c1028b9b065a2e6203dc17d203e417ca80801b205101ae0178037032654dc435888f287e013428280250002416c741806b044d013601780370326422c2828143009e00942d680010152013417e9537038621ac438888f119250fc03d9187252e416c0be925101aa59cc060928a80f700dc0178193009a54dc43588b7004a590c14c888f0292002c97c82fd0152050c34c80012e2e08a48dc831301c901360129643053200dc01785050326013c0009163242a02f411491aa805f01340009213005e0134027803703660094000807b0a0a461c90a80af009605ac82d924306fe01fc13f813905ca299203fc0250b5a007a03dc04d006e06cc01285ad000242a402cc0af00962ab2026c00100b2013428290ce809b01640278025009a01ac0b5800124a22bfc8b8406ba84e21c446482fd006e013c0008505230e015612a8330809b016402a8001009a333c012816b00b20bf401b804f011a0004054964302ca01ac24582890a0a4a2c8c3905b00ca0dfc1458ac318aa2b1a035d72100b3015417e831b0d32013c012800100b201ac03d807f06263934054816b02ca46e4814837f1e0e2b0a03fc31b0d3200dc012808d000205941568661045239a403282891cfd01ee7148229213501ae02a805905fa00dc18d8699004a0004a1388c504aa21c408c88c9066201ac85a817d200501ae000816520520ab48224059809e00dc012808d000242348a981650cc208a480f80651c7e43e48c14055809e0154a13886b116e540402840558002015466782770636013c01280012c860bb40be816b0046423461090bc80ab1a64027802500023a0402a81650046496c610805080ab00dc02781b3004a16b4000908d0392308411090bc809f00042d68025006e06cc027805500d60b9c04c8d9d29361904a3c81890a46146c292956915ea1a5caae844f0f4a14d40a7831525261f6c2144055804a588c000805500e236ccb9f40558a0a0382027c02502ca00940b5807b00b2)))) (q (q (ReplayFast.packedGroup 6 0x126c0518279058a00ec1bc83a700f6055c06887c7015e5bc41eb829d07ea025c5b0811f00dd00ee36a865b15da143c69b95d5166e1c6c347831f03621854ab5401b800e0004093812b000205c408a804b024605f40ae808d0a1a34dc03f80a102fe5ce4b9f80c5022604440cd80c90056059a003c00101aa006c0968d89019a196c046850f0a0617240d981650daa57540bf81f91b12031c21584ef2e6e00ec629877f047a0764a7e80972afa205c0258d9d04de001c2fc8055028e064460a80e680ab351c3ff8bbd065a2f1200dc6d5003605cc056888b0065006e32d808d0a1e140c36a95d50b92012c0b88165027601e4b9f817f1b12051409a80e9018e041c137814304aa17d40728d351af9001e2e481b302ca06ac025817d0daa143c32d808d2afa05fc3bb800d029e065c2458195000e098c0d38149053a2e7a003c00d00c602f40038255003500064178000807b0234099401b832e041c07781ab032a2e5c59a8b9e800f053c15780bc80030154b2180cd0002001c00f80552c861a6402f80712e7e51e432082731061001e000817f003e5b3c325817d02e21a64032810d000a01440a8804f01ba00ac0264001807a007c02a808906765b3cb218699012600dc0968051009e01942a28001000e1b34086801b0195022601e801f00aa590c34c805f862609bc6a38c770206014414d8bba807b007c02a96430d3200f41e681d7062604e41e680990d32024ca4d803700ca31dc02785232216029202ac01f00aa05c416a82e9021a057c08181551b5602fc096405580aa019427a805500be1a244c6405f80aa02240b2805f0a1a018400f82d502060ba40aa915f02190226173805100aa02a417382e91646007c16a81bd0dbe017c29884f90d320c4c086848b01fe1d7c41692cd0d1e10c404440ff837603fc56d41bd803e1a6416a831305d212ec62e810d020606ee17d8c2506fe04b207fc37f01fd06de2d681fc80ab007c0db82d505d2040c17d9501116a03340328055021906de1738050806306cc29e400b8062095408c95490015000606681b30b5a47dc0278139009a13b400040df81260c2428280df000905160608171028900de0998037000900063018001046505362878edf01724b8206dc3cf1b1e4f72015c02b18fa227c37d4019890e23fc55584f3126a18dc48485350a1601dc510879b0212006402c405591820152003c37f00620abc12a8119000e036c10187b90012216c03440078232229c45487b910ba5a44003814c800300044ca41b580020f820d7c0011f2906a60008d1a834b000468941a180023db20cec0011eed066e0008e08832f00047b7419380023f020c8c0011f71063e0008f66831b00047b1418b80023d720bbc0011ebd05ce0008f5282cf00047ea415d80023f3a0adc0011ee905660008f6882af000467d415580023dc20a8c0011a31053e0008fca829700047d2414980023eaa0a3c0011f2505160008f54828700046ff413d80023e3a09dc0011ef904d60008f8282670004752412f80023dca096c0011ec104ae0008f64824f00047f9412380023f0a08dc0011ffd045e0008fb0822b00047c6411380023f82088c0011fd504360008fcc821700047bf410780023e12082c0011f45040e0008fac820300047bd40ff80023d5a07ec0011fb503ee0008fd081f300047de40f780023e1a079c0011c0903be0008fe481d700047fa40e780023eda072c0011f0103860008fb281b300047d440d580023fe2066c0011c0d032e0008ffa819300047d040c180023de205ec0011f3102ee0008e0a816b00047cd40af8002341a055c0011fc502860008d1e813f000468a409b8002343a04ac00119fd022e0008d20810f000468840818002345a03fc0011a3901ee0008d0280f3000467e406f8002342a035c2b50bfa310a029c039099a1ccc5e78086805f137c3c0400b8052002a010c001298216b42988933016a007c017806b00a601bc7eb8fe30aae17f40108c9a80a714c405a806b0b5a00bc29484f71266530402987a30b8e1be402785fd190a326c2be857f194e506c5c8406f8d32124c3de85ff1601014e2d6861b00a501aea60806080a714c4054805300931424020402f800a007c363802f0a6224cc01294c10d32013c030806500420122032c0011f1101860008fee809f00047ee40498d8e24cc0268557009101360008fd2809317f4769800100922e2408d8f60809303f403c8c39064a2f42020c0011fed00be00086cd0c363fea012c61d016614c2010c6f9090d007e0008fbe801b00047dd400580023f9a001c0050a05000600f804d008219bc0018001004a0034010927f036600bc1b3920e805f00940008003001a00840268041250a012491f802f1cfa509c435888f02fa05ac82b8575219100be0018001001a012491f8021009a010494280252c86293c0b5829905c6473c8649121005d01260068021009a01040018001250a0bf43658025056e22f4096806b24ae23040c992dd21924c140b280231cf90036001800d136201340208126803f007c012817f003e00940b88049009e1724026804100060004942912d00c21b2c17e8871119205f4096923e809f0094000801f001a000c48c804d0082012c02792168093007c001800d0002012448c817f0049012600f804d0082000c000802502e2012473e9285225a) (q (ReplayFast.packedGroup 6 0x8c049860f0b32000c01c94d500b21eb40c240398092008a01ac023012614340018007090e152408483bb006a13d4a608137090e152423782a300722634286860f0b3228a4001864111d632b4528807d2a2a1a1c1278017030a1f5c06740358a1a121c2a4800309ea530409b81090776183c2cc8a29109e0a8c01c86e70e821f4c409882102420bbca518503030a4edc00b91948047143409980231262001a011c1330002008c2cc850d007a140c33183a50c1e04cc01a80011452000c01f83d126ca5c6c09884ef2c0605b40c1873900aa0494a058b830a4a03b2011c08d004602a40c180559252183c2cc850d11e601d2025c2d9119622aa014c04f00520334003803b809a0184b96806480531b8c18d800701aa142c27787c7273e00a4613835d06b609a431e8637258a26a43298859280219641d583b728c6585400885030d060d8c25c816f00ca04b4065815500da0182013c4f70b8e1304a304007800e001430780270006001c06a801f00ca00dc02781b7017224a4284804123e61b7c63b83132e3a032a013c50d0006001c06a80cd0076001430785991452019401b804f0082009c37191f300522cec081804d00a21bec15290be807700ec06a4007800e035406f8001008100c63c184128053142c3ac4003805204cc0008003005b141402040298a0e000e00280290a1200c4049800302c200b40c9403180920c6c049802d800a000c2cc87a302f60e7c30c850d14a2015c36f8a2903b621049a384c1290e074c397956080070014001802982f204ca001c0030a12010401480e1005a00c40318116806300b40bd80290296143430989d7020a0ad4070848d0d321b3401889e114464e6c06d87648063184c0e681db2cde11ac3b587be805b05ec014814b0a1a184c4eb8105056a038424696f3022e1b3402d850d0b32140c03d8a29009619f436d402982f600b40b1850d0c26275c014803100be5bcc69b811b024605746b3815b0fba0fd423b805480bf05ec0868031005205ec01681630a1a184c4eb805f00d2018c91840698c2614344eb817b005a058c014803100be53f405986d5055201a40ce80bb07ea076c5088d6f141a217c19380c280d3184c28689d702f600b40b180290062017c031c6130daa53f40ed80db26d9017e154811b0246056c24683f5141a277c1fc8477046e32ec9da9594806300a40bd802d02c6143430989d72cde068c018806300be0572031c6d5030d017e08d812302b612341fa81cd141900c6014817b005a058c286861313ae5bcc08d812302ba359c02f815a805b143412787f508f659ba014c17b0a1a184c4eb8699062600c469b802d0052093c207819f2cdd00b628685990062140c0bd861313ae47ec92a86cd053e0bec0168bdf17ba19f45f080db00b61ff44028c2c805b02bc2cc850d145219fc3418685167900a60b1850d0c26275c0168029033900b615481630a1a184c4eb8699062600c4016805f87ea015402dc50d0b32076c0e695952cde11dc66a40558b32184c286805517da2fac406880517de19f45f840558a1a34dc30985990a0628a433f86830d0a51dc7da81cb2cde1f741d89560805b0aa428685990a061a6430989d702b20bec2468055005a19fc5ec40558a1a1664281861300aa19f4235868507ee089202ac1570b32184c2868a29009755849ee403182f6143430989d70b32023c018810d0552015402d81590d9a0bec246804b140627744fc939b1652281c3e2841f13e9016e15489d707ea012c4ef8a0f00b628340cc81db0d16565202dc80d100a28449cd8a1480ab24049dc966e80970bec24689f710a627e2018c08f033a4954014d231162605d40c74003800a00a4018850923e606a400140298a1a1664526807f0007024430b850d0b32293400180e323e605ec02d80290ad20eec1dc87dc8077037c00d402986e631c2005c471086a11cc52687f48013095408c8029056206e4433886311520d2443c8069001600242a182050c66587a017c195005d00ce283800480571e8c36f861d010a14bc27b94610982187a00dc5090265003600080078a0e04ca000c0010a1e023432d85030036169ca5186d5000e034c041803f0002143c046865b0a06006c2d385a90daa575400696032c2a314ca8a401b8036000400380d303cd006e01581b30036000400380d3038a0622015c01b0002196c36a800d000e00ac607961b0d1e06fc01d402b80560004287808d0cb6140c2cd859d0daa5754a8a817900f100ae000850f011a1b5400380d300561ddcabe82e705aa0504019402b8002143c046865b0a061b54a03802b2afa0b9c16a8033803600040068007007e5854019803b8286421c08580c108be0402015c01b00021b54287800701a64eac3128188803705ac000800701a6079c00086d505d255f43ce865b1d82143c0468503280e000417493092e32023401f961503b100366c4800180020352003c02b0036143c046865b0a061b54aea80072aee34dca6a8aed2ce2062c0838087032e02c40be804b017a053c051800d055e122c0a4827907ea0b149688ae8800f00ac003817702fe03ba015c03b000e006c0bb81711b1203cc07b804b01f205f492781a50b5a367405a80fd01d200ac07d403b803600ec36a967100c900ee00d86d52ce25354046850f1a6e16b432d8503105e362401f81e702fa) (ReplayFast.packedGroup 5 0x277a006c005000204cc001804d273e00ca002c0410a1200b4002800302fe04ca001c00300170014006802c8013069404f871a800704b4004800f019a13d49f2800b0006121c37c8011002e263402986f500ce00f40478091003617142e08b77002a362c3b2401b81fa03640d08191026a0a7cb544019813e5cb404a4011801600242878003025a006403b80108033013c02680610aae0544040850f00ca17f4893815501e205b4243813300760332008c0cd001f002c001804d009e04b48ce80608017002428784ef184e002c000865b0daa10ac00794bf0b6a166c2ce8a210d1e05340539514801f13bc004800b25c6143c36a8edf085645ec000800327ca054c00b8011002a138cb0a895d28c616fc00c83b9009655f41a9814c8017002c00784ef27da18ec02296150012143c61380810261002e00780452c2a152427793ed0c76000c00493e502a6143c00b84e309ca25748fc946312120ee42e0800a802b023c0018024801700249f2850f000614a435585c50a0213fc04780910a1e1e1c005934d11124cbc0bd813c801f13bc00180090a1e003cad68014801f003c272801b0c9a0044428400f801e01742659463286a1934270401b984e138c272895d0c9a04c200ac0092e2a000c27793e502a6143c26384c91296003c00884e309ca47e42b3864d0772541c455801b002a0e8405c88b30195005600484ef2e2a000c9f28153098e252c28784c9001e138c8fc84e50c9a541c0088567077222ac00d801f075a4dd42aa823902661b7400a838f004205bc018802306a60b64012c13d031e03ac055802f0339008e2f980092e2a03340018459090a27f412f910b038e226c4308d6f036a008c0c6402185e612e43fa827a803f143c29580470a51006e09993e50a1e187429991ff02f60fe464e82f510162e4c055400981aa01cc01280030042237c066801b009245ec0148051025a002400f402580360192010c021019a035400d80030b5a00dc01d804e80430134096804f01aa16b401080368047449c09740218036000c0308557004217f403240218036019427a848701aa000c2e0802100c2449c0aa816f021a01ac00f86e30091006e06a802300360134001870d00a1008e00d804d025a027406685ad036614f4011811d009d008e27780d702f6043200dc003003613d40968061009e4674066401b809e000c030801b019a4674096401b8aae16b406a81b30a7a134400d861d0006121c4c680b3004a1be42848041005608c4344817b019606bc608401b804601040bc801a806b1fbc9e8935b0ff5008e05b861d00061b8c4eb802b040e13e401383c527a21fbc0654003806a))) (q (ReplayFast.packedGroup 3 0x1a049e894230026005c2cd94010012026c2e9808a802f000c0b4899f09d63b4c003850302ea146c01a80148027000c0b4899f09d606b40ba8014801f002c00280010266000c287865b2baa126c9b3854f299a18dc0089401129e140c00981810c1e4f74b13868d001e27a2009c50f000a196c001849b26ce18dcaea80112802140c00e899f09d600342688d6d04ae153c02194a301ea004c30d8db11632060400a810f1195005600680ab01d60674aad813c8023000c2a78ed300860ed41d393c102ea04fa007c0050cb6003426882570a1e528c000813300060604b79812927ba28d496796270d1a2c644f789ed09ba) (q (ReplayFast.packedGroup 2 0x6005800f000a000409980031da6267c00384eb0012187430d8523005205a4a118013002a12ec3f8801080270604001400d801a001400081330032026a008c01509761fea004c003133e3b4c00280010266002401381750a5e00a405c4009800a000c9b386371da6035400380cd0022126c006879b0f46) (ReplayFast.packedGroup 1 0xa000c0058001026e1b5424d8ed326ce267c2a794cd019a001c31b91730a4205d42e3800d2801)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39401 : (runProg 6 (evenMask 217) (s39401,get4 s39401 0) p39401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h78 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,Z7176,(R u1 Z3 1)⟩,⟨Z898,Z4394,(R Z7653 u108 108),Z898⟩,⟨Z1477,Z5463,Z1477,Z1477⟩,⟨Z2447,(R Z6737 u71 71),Z2447,Z2447⟩⟩,⟨⟨Z188,Z3432,Z7296,Z188⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4770 u8 8),(R (R (R Z7819 u52 52) u108 108) u116 116),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u91 Z1597 91),Z5765,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2784,(R (R (R Z6865 u52 52) u108 108) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z522 27),Z3716,Z7411,(R u27 Z522 27)⟩,⟨Z1162,(R Z4855 u8 8),Z1162,Z1162⟩,⟨(R u101 Z1903 101),(R Z6114 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2932 121),Z6970,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4018 u8 8),(R Z7546 u108 108),(R u78 Z716 78)⟩,⟨Z1328,Z5020,Z1328,Z1328⟩,⟨Z2233,Z6446,Z2233,Z2233⟩,⟨(R u121 Z3144 121),(R Z7073 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3299,Z7209,(R u65 Z31 65)⟩,⟨Z927,Z4534,Z7676,Z927⟩,⟨Z1509,Z5507,Z1509,Z1509⟩,⟨(R u104 Z2481 104),Z6761,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3475,(R (R Z7328 u52 52) u116 116),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1099,(R Z4790 u8 8),(R (R Z7837 u52 52) u116 116),Z1099⟩,⟨Z1634,Z5834,Z1634,Z1634⟩,⟨Z2824,Z6882,Z2824,Z2824⟩⟩,⟨⟨Z587,Z3756,Z7438,Z587⟩,⟨Z1205,(R Z4881 u8 8),Z1205,Z1205⟩,⟨(R u104 Z2054 104),(R Z6168 u71 71),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2948 57),Z7004,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z757,Z4094,(R (R Z7563 u52 52) u116 116),Z757⟩,⟨(R u27 Z1372 27),Z5214,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),Z6582,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,(R Z7093 u71 71),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3316,Z7237,(R u65 Z69 65)⟩,⟨(R u91 Z967 91),Z4638,(R Z7713 u108 108),(R u91 Z967 91)⟩,⟨Z1535,Z5591,Z1535,Z1535⟩,⟨(R u98 Z2586 98),Z6800,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u1 Z417 1),Z3545,Z7365,(R u1 Z417 1)⟩,⟨Z1115,(R Z4812 u8 8),Z1115,Z1115⟩,⟨(R u98 Z1752 98),Z5978,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2856,Z6920,Z2856,Z2856⟩⟩,⟨⟨(R Z617 u108 108),Z3829,(R (R Z7479 u52 52) u116 116),(R Z617 u108 108)⟩,⟨Z1231,(R Z4902 u8 8),Z1231,Z1231⟩,⟨(R Z2112 u97 97),Z6300,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2981 121),Z7028,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z800 u14 14),Z4230,Z7586,(R Z800 u14 14)⟩,⟨(R u91 Z1392 91),Z5350,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u78 Z2368 78),(R Z6652 u108 108),(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3233,(R Z7115 u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3373,Z7278,(R Z139 u71 71)⟩,⟨Z1021,(R Z4736 u8 8),(R Z7781 u108 108),Z1021⟩,⟨(R u27 Z1559 27),Z5716,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2736 101),Z6826,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u78 Z486 78),Z3596,Z7389,(R u78 Z486 78)⟩,⟨Z1137,(R Z4834 u8 8),Z1137,Z1137⟩,⟨(R Z1812 u97 97),Z6048,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2900,Z6950,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z700 78),Z3881,Z7503,(R u78 Z700 78)⟩,⟨Z1248,Z4954,Z1248,Z1248⟩,⟨Z2211,(R (R Z6386 u52 52) u116 116),Z2211,Z2211⟩,⟨(R Z3077 u52 52),(R (R (R Z7049 u52 52) u71 71) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z820,Z4326,Z7621,Z820⟩,⟨(R u91 Z1424 91),Z5429,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2416,Z6714,Z2416,Z2416⟩,⟨Z3262,(R (R Z7156 u71 71) u108 108),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3282,Z7185,(R u1 Z10 1)⟩,⟨Z909,Z4418,Z7657,Z909⟩,⟨Z1489,Z5470,Z1489,Z1489⟩,⟨Z2458,(R Z6746 u71 71),Z2458,Z2458⟩⟩,⟨⟨Z192,Z3437,Z7304,Z192⟩,⟨Z1070,(R Z4774 u8 8),(R (R (R Z7823 u52 52) u108 108) u116 116),Z1070⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,⟨Z2792,Z6869,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z548 91),Z3725,(R (R Z7419 u52 52) u116 116),(R u91 Z548 91)⟩,⟨Z1176,(R Z4860 u8 8),Z1176,Z1176⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z6141 u71 71) u108 108),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2936 121),Z6977,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4038 u8 8),(R Z7550 u108 108),(R u78 Z720 78)⟩,⟨Z1344,Z5029,Z1344,Z1344⟩,⟨Z2237,Z6489,Z2237,Z2237⟩,⟨Z3158,(R (R (R Z7078 u52 52) u71 71) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3304,(R Z7220 u108 108),(R u1 Z37 1)⟩,⟨Z931,Z4550,Z7680,Z931⟩,⟨Z1518,Z5535,Z1518,Z1518⟩,⟨(R u121 Z2519 121),(R Z6772 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u104 Z392 104),Z3495,(R Z7336 u108 108),(R u104 Z392 104)⟩,⟨Z1103,(R Z4796 u8 8),Z7841,Z1103⟩,⟨Z1646,Z5848,Z1646,Z1646⟩,⟨Z2836,(R Z6900 u71 71),Z2836,Z2836⟩⟩,⟨⟨Z591,Z3762,(R (R Z7457 u52 52) u116 116),Z591⟩,⟨Z1212,(R Z4885 u8 8),Z1212,Z1212⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6210,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u57 Z2952 57),Z7008,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4114,Z7569,(R Z771 u71 71)⟩,⟨(R u91 Z1379 91),Z5231,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z6596,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3201,(R (R Z7100 u71 71) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z7246,(R u1 Z89 1)⟩,⟨(R u91 Z977 91),Z4662,(R Z7717 u108 108),(R u91 Z977 91)⟩,⟨Z1539,Z5616,Z1539,Z1539⟩,⟨(R Z2616 u52 52),Z6807,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3550,(R Z7377 u108 108),(R u65 Z441 65)⟩,⟨Z1125,(R Z4816 u8 8),Z1125,Z1125⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6008,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2861,Z6927,Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z3858,(R (R Z7484 u52 52) u116 116),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1235,Z4924,Z1235,Z1235⟩,⟨(R u98 Z2148 98),(R Z6324 u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7032 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z804 78),Z4250,Z7602,(R u78 Z804 78)⟩,⟨(R u27 Z1396 27),Z5381,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z6666,Z2382,Z2382⟩,⟨Z3239,(R (R Z7121 u71 71) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3382,Z7282,(R Z162 u8 8)⟩,⟨Z1032,(R Z4740 u8 8),Z7785,Z1032⟩,⟨(R u27 Z1566 27),Z5734,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2745 101),(R Z6832 u108 108),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u78 Z492 78),Z3613,(R (R Z7393 u52 52) u116 116),(R u78 Z492 78)⟩,⟨Z1141,(R Z4838 u8 8),Z1141,Z1141⟩,⟨(R Z1817 u97 97),Z6068,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u57 Z2914 57),(R (R Z6955 u52 52) u116 116),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z704 78),Z3886,(R (R Z7508 u52 52) u116 116),(R u78 Z704 78)⟩,⟨Z1252,Z4959,Z1252,Z1252⟩,⟨(R Z2220 u108 108),Z6398,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7056 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z830,Z4342,Z7625,Z830⟩,⟨(R u91 Z1428 91),Z5441,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,Z6718,Z2430,Z2430⟩,⟨Z3266,(R Z7160 u71 71),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3291,Z7193,(R u65 Z20 65)⟩,⟨Z916,Z4498,(R Z7668 u108 108),Z916⟩,⟨Z1498,Z5481,Z1498,Z1498⟩,⟨Z2464,Z6751,Z2464,Z2464⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3445,(R (R Z7316 u52 52) u116 116),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1091,(R Z4780 u8 8),(R (R (R Z7828 u52 52) u108 108) u116 116),Z1091⟩,⟨Z1625,Z5787,Z1625,Z1625⟩,⟨(R Z2802 u102 102),Z6873,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u91 Z557 91),Z3743,(R Z7427 u108 108),(R u91 Z557 91)⟩,⟨(R Z1195 u71 71),(R Z4865 u8 8),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u101 Z1995 101),(R Z6146 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),Z6983,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,Z4058,Z7554,Z724⟩,⟨Z1352,Z5038,Z1352,Z1352⟩,⟨Z2241,(R Z6505 u108 108),Z2241,Z2241⟩,⟨Z3178,(R Z7082 u71 71),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3308,Z7226,(R u1 Z43 1)⟩,⟨Z935,Z4578,(R (R Z7684 u52 52) u116 116),Z935⟩,⟨(R Z1526 u14 14),Z5543,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2537 u97 97),Z6776,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z396,Z3512,Z7340,Z396⟩,⟨Z1107,(R Z4800 u8 8),(R (R Z7845 u52 52) u116 116),Z1107⟩,⟨Z1651,Z5852,Z1651,Z1651⟩,⟨Z2841,Z6908,Z2841,Z2841⟩⟩,⟨⟨Z602,Z3787,(R (R (R Z7470 u52 52) u108 108) u116 116),Z602⟩,⟨(R Z1222 u8 8),(R Z4891 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 (R Z2063 u102 102) 104),Z6230,(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,⟨(R u121 Z2973 121),(R Z7019 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4198,(R (R Z7574 u52 52) u116 116),(R Z776 u71 71)⟩,⟨(R u91 Z1383 91),Z5269,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2352 u14 14) u45 45),(R (R (R Z6638 u52 52) u108 108) u116 116),(R (R Z2352 u14 14) u45 45),(R (R Z2352 u14 14) u45 45)⟩,⟨Z3206,(R Z7105 u71 71),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,Z7262,(R u1 Z99 1)⟩,⟨Z989,Z4710,(R (R Z7727 u52 52) u116 116),Z989⟩,⟨(R u78 Z1543 78),Z5656,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2641 u116 116),Z6813,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z455,Z3572,(R Z7381 u108 108),Z455⟩,⟨Z1129,(R Z4822 u8 8),Z1129,Z1129⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨(R (R Z2884 u40 40) u52 52),Z6931,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u78 Z645 78),Z3862,Z7490,(R u78 Z645 78)⟩,⟨Z1240,Z4929,Z1240,Z1240⟩,⟨(R u98 Z2163 98),Z6340,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7036,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z808,Z4270,(R Z7613 u108 108),Z808⟩,⟨(R u27 Z1400 27),Z5390,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,⟨Z3246,(R Z7140 u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z173,Z3388,Z7286,Z173⟩,⟨(R Z1039 u116 116),(R Z4744 u8 8),Z7789,(R Z1039 u116 116)⟩,⟨(R u91 Z1580 91),Z5747,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,(R Z6849 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z498 78),Z3618,Z7397,(R u78 Z498 78)⟩,⟨Z1145,(R Z4846 u8 8),Z1145,Z1145⟩,⟨(R u98 Z1848 98),Z6084,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2921 57),Z6960,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z708 78),(R Z3986 u8 8),(R Z7515 u108 108),(R u78 Z708 78)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4972,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2225,(R Z6422 u108 108),Z2225,Z2225⟩,⟨(R u57 Z3112 57),(R (R (R Z7064 u52 52) u71 71) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z862 65),Z4362,(R (R Z7629 u52 52) u116 116),(R u65 Z862 65)⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨Z2434,(R Z6724 u108 108),Z2434,Z2434⟩,⟨Z3270,(R Z7164 u71 71),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3295,Z7199,(R u65 Z25 65)⟩,⟨Z922,Z4518,(R Z7672 u108 108),Z922⟩,⟨Z1502,Z5493,Z1502,Z1502⟩,⟨Z2471,(R Z6757 u108 108),Z2471,Z2471⟩⟩,⟨⟨(R Z296 u102 102),Z3469,Z7323,(R Z296 u102 102)⟩,⟨Z1095,(R Z4785 u8 8),(R (R Z7833 u52 52) u116 116),Z1095⟩,⟨Z1629,Z5799,Z1629,Z1629⟩,⟨Z2806,(R (R Z6878 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z576,Z3750,Z7431,Z576⟩,⟨(R Z1200 u71 71),(R Z4874 u8 8),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u104 Z2043 104),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u121 Z2944 121),Z6989,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z735,Z4078,Z7558,Z735⟩,⟨Z1357,Z5197,Z1357,Z1357⟩,⟨(R u101 Z2304 101),Z6510,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,(R Z7089 u71 71),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3312,Z7233,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z945 27),Z4610,Z7699,(R u27 Z945 27)⟩,⟨Z1531,Z5559,Z1531,Z1531⟩,⟨Z2574,Z6790,Z2574,Z2574⟩⟩,⟨⟨(R Z400 u71 71),Z3521,(R (R Z7349 u52 52) u116 116),(R Z400 u71 71)⟩,⟨Z1111,(R Z4805 u8 8),(R (R Z7849 u52 52) u116 116),Z1111⟩,⟨Z1655,Z5872,Z1655,Z1655⟩,⟨Z2850,Z6914,Z2850,Z2850⟩⟩,⟨⟨(R Z613 u108 108),Z3823,Z7474,(R Z613 u108 108)⟩,⟨(R Z1227 u8 8),(R Z4898 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2100 121),(R Z6268 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),Z7024,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z787,Z4214,(R Z7581 u108 108),Z787⟩,⟨(R u91 Z1388 91),Z5289,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R Z6645 u108 108),Z2361,Z2361⟩,⟨Z3210,(R (R Z7111 u71 71) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R (R (R Z7274 u52 52) u108 108) u116 116),(R u65 Z117 65)⟩,⟨(R Z1013 u52 52),Z4726,(R Z7777 u108 108),(R Z1013 u52 52)⟩,⟨Z1548,Z5691,Z1548,Z1548⟩,⟨Z2646,Z6820,Z2646,Z2646⟩⟩,⟨⟨(R Z481 u14 14),Z3579,Z7385,(R Z481 u14 14)⟩,⟨Z1133,(R Z4826 u8 8),Z1133,Z1133⟩,⟨Z1799,Z6036,Z1799,Z1799⟩,⟨(R u104 Z2893 104),Z6943,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u78 Z654 78),Z3868,(R (R Z7497 u52 52) u116 116),(R u78 Z654 78)⟩,⟨Z1244,Z4937,Z1244,Z1244⟩,⟨Z2193,(R Z6374 u108 108),Z2193,Z2193⟩,⟨(R Z3073 u52 52),(R Z7044 u71 71),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u78 Z816 78),Z4302,(R Z7617 u108 108),(R u78 Z816 78)⟩,⟨(R u27 Z1404 27),Z5420,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R (R Z6694 u52 52) u116 116),Z2409,Z2409⟩,⟨Z3257,(R (R Z7152 u71 71) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z184,Z3415,Z7290,Z184⟩,⟨Z1044,(R Z4749 u8 8),Z7794,Z1044⟩,⟨(R u91 Z1590 91),Z5751,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2775 u53 53),Z6854,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R u78 Z504 78),Z3645,(R Z7404 u108 108),(R u78 Z504 78)⟩,⟨Z1151,(R Z4850 u8 8),Z1151,Z1151⟩,⟨(R u101 Z1896 101),Z6094,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2928 57),Z6966,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4002 u8 8),Z7533,(R u78 Z712 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5014,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2229,Z6438,Z2229,Z2229⟩,⟨(R u121 Z3137 121),(R Z7068 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z878,Z4378,Z7638,Z878⟩,⟨Z1467,Z5457,Z1467,Z1467⟩,⟨Z2439,Z6729,Z2439,Z2439⟩,⟨Z3274,(R (R (R Z7168 u52 52) u71 71) u116 116),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,(R Z7181 u108 108),(R u1 Z5 1)⟩,⟨Z904,Z4406,Z7654,Z904⟩,⟨Z1481,Z5465,Z1481,Z1481⟩,⟨Z2448,(R (R Z6741 u71 71) u108 108),Z2448,Z2448⟩⟩,⟨⟨Z189,Z3433,(R Z7300 u108 108),Z189⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4771 u8 8),(R Z7820 u108 108),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u91 Z1598 91),Z5767,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2786,(R Z6866 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z541 91),Z3718,Z7412,(R u91 Z541 91)⟩,⟨Z1164,(R Z4856 u8 8),Z1164,Z1164⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z6118 u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u121 Z2933 121),Z6973,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4022 u8 8),(R Z7547 u108 108),(R u78 Z717 78)⟩,⟨Z1329,Z5021,Z1329,Z1329⟩,⟨Z2234,(R Z6468 u108 108),Z2234,Z2234⟩,⟨(R u121 Z3149 121),(R (R Z7075 u71 71) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3300,(R (R Z7211 u52 52) u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨Z928,Z4538,Z7677,Z928⟩,⟨Z1511,Z5508,Z1511,Z1511⟩,⟨(R Z2484 u108 108),Z6762,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3489,Z7329,(R (R Z326 u5 5) u39 39)⟩,⟨Z1100,(R Z4791 u8 8),(R (R Z7838 u52 52) u116 116),Z1100⟩,⟨Z1640,Z5836,Z1640,Z1640⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z6894 u71 71) u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z588,Z3757,Z7439,Z588⟩,⟨Z1206,(R Z4882 u8 8),Z1206,Z1206⟩,⟨(R u104 Z2055 104),Z6182,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u57 Z2949 57),(R (R Z7005 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z760,Z4098,Z7564,Z760⟩,⟨(R u27 Z1374 27),Z5215,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2316 101),Z6584,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,(R Z7095 u71 71),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3317,Z7239,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z970 91),Z4642,(R (R (R Z7714 u52 52) u108 108) u116 116),(R u91 Z970 91)⟩,⟨(R u78 Z1536 78),Z5596,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u98 Z2587 98),Z6801,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u1 Z424 1),Z3546,(R (R Z7366 u52 52) u116 116),(R u1 Z424 1)⟩,⟨Z1122,(R Z4813 u8 8),Z1122,Z1122⟩,⟨(R u98 Z1753 98),(R Z6002 u108 108),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2857,Z6923,Z2857,Z2857⟩⟩,⟨⟨Z618,Z3830,Z7480,Z618⟩,⟨Z1232,(R Z4903 u8 8),Z1232,Z1232⟩,⟨Z2117,Z6304,Z2117,Z2117⟩,⟨(R u121 Z2982 121),Z7029,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4238,(R Z7598 u108 108),(R (R Z801 u8 8) u14 14)⟩,⟨(R u91 Z1393 91),Z5352,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2371 78),(R (R Z6658 u52 52) u116 116),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3234,(R Z7116 u71 71),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R (R Z7279 u52 52) u116 116),Z141⟩,⟨Z1026,(R Z4737 u8 8),Z7782,Z1026⟩,⟨(R u27 Z1560 27),Z5725,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2738 101),Z6827,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z488,Z3598,Z7390,Z488⟩,⟨Z1138,(R Z4835 u8 8),Z1138,Z1138⟩,⟨(R Z1813 u97 97),Z6050,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u104 Z2901 104),(R Z6952 u108 108),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u78 Z701 78),Z3882,(R Z7505 u108 108),(R u78 Z701 78)⟩,⟨Z1249,Z4955,Z1249,Z1249⟩,⟨Z2214,(R (R Z6387 u52 52) u116 116),Z2214,Z2214⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7050 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z822,Z4330,Z7622,Z822⟩,⟨(R u91 Z1425 91),Z5431,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,Z6715,Z2418,Z2418⟩,⟨Z3263,(R (R Z7157 u71 71) u108 108),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3283,Z7186,(R u1 Z15 1)⟩,⟨Z910,Z4442,Z7658,Z910⟩,⟨Z1494,Z5472,Z1494,Z1494⟩,⟨(R Z2460 u40 40),(R Z6747 u71 71),(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨Z193,Z3439,Z7306,Z193⟩,⟨Z1072,(R Z4775 u8 8),(R Z7824 u108 108),Z1072⟩,⟨Z1620,Z5773,Z1620,Z1620⟩,⟨Z2794,(R (R Z6870 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z550 91),Z3727,Z7420,(R u91 Z550 91)⟩,⟨Z1178,(R Z4861 u8 8),Z1178,Z1178⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6142 u71 71) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2937 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4042 u8 8),(R Z7551 u108 108),(R u78 Z721 78)⟩,⟨Z1347,Z5032,Z1347,Z1347⟩,⟨Z2238,Z6490,Z2238,Z2238⟩,⟨Z3172,(R Z7079 u71 71),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3305,(R (R Z7223 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z932,Z4554,Z7681,Z932⟩,⟨(R Z1521 u14 14),Z5538,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u121 Z2523 121),Z6773,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z393,Z3508,Z7337,Z393⟩,⟨Z1104,(R Z4797 u8 8),Z7842,Z1104⟩,⟨Z1648,Z5849,Z1648,Z1648⟩,⟨Z2837,Z6901,Z2837,Z2837⟩⟩,⟨⟨Z592,Z3763,Z7458,Z592⟩,⟨Z1214,(R Z4886 u8 8),Z1214,Z1214⟩,⟨(R u104 (R Z2059 u102 102) 104),(R (R Z6218 u52 52) u116 116),(R u104 (R Z2059 u102 102) 104),(R u104 (R Z2059 u102 102) 104)⟩,⟨(R u57 Z2953 57),(R Z7016 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4118,(R Z7571 u108 108),(R Z772 u71 71)⟩,⟨(R u91 Z1380 91),Z5234,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,(R Z6633 u108 108),Z2325,Z2325⟩,⟨Z3202,(R Z7101 u71 71),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3326,Z7259,(R u1 Z90 1)⟩,⟨(R u91 Z979 91),Z4666,(R (R Z7719 u52 52) u116 116),(R u91 Z979 91)⟩,⟨(R u78 Z1540 78),Z5625,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2619 u52 52),Z6809,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3564,(R Z7378 u108 108),(R u65 Z443 65)⟩,⟨Z1126,(R Z4818 u8 8),Z1126,Z1126⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6014 u52 52) u116 116),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2863,(R (R Z6928 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z3859,(R (R Z7485 u52 52) u116 116),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨Z1236,Z4926,Z1236,Z1236⟩,⟨(R u98 Z2152 98),(R (R Z6334 u52 52) u116 116),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7033 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z805 78),Z4254,Z7603,(R u78 Z805 78)⟩,⟨(R u27 Z1397 27),Z5382,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z6668,Z2388,Z2388⟩,⟨Z3240,(R Z7122 u71 71),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3384,(R (R Z7283 u52 52) u116 116),(R Z163 u8 8)⟩,⟨Z1036,(R Z4741 u8 8),Z7786,Z1036⟩,⟨(R u27 Z1570 27),Z5735,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2746 101),Z6833,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z495,Z3614,(R (R Z7394 u52 52) u116 116),Z495⟩,⟨Z1142,(R Z4843 u8 8),Z1142,Z1142⟩,⟨Z1818,(R Z6074 u108 108),Z1818,Z1818⟩,⟨(R u57 Z2915 57),Z6956,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u78 Z705 78),Z3887,Z7509,(R u78 Z705 78)⟩,⟨Z1253,Z4962,Z1253,Z1253⟩,⟨(R Z2221 u108 108),Z6402,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7059 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z836 1),Z4350,Z7626,(R u1 Z836 1)⟩,⟨(R u91 Z1429 91),Z5443,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,Z6719,Z2431,Z2431⟩,⟨Z3267,(R Z7161 u71 71),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,(R Z7195 u108 108),(R u65 Z21 65)⟩,⟨Z918,Z4502,(R (R (R Z7669 u52 52) u108 108) u116 116),Z918⟩,⟨Z1499,Z5490,Z1499,Z1499⟩,⟨Z2465,Z6752,Z2465,Z2465⟩⟩,⟨⟨Z247,Z3446,Z7317,Z247⟩,⟨Z1092,(R Z4781 u8 8),(R (R (R Z7829 u52 52) u108 108) u116 116),Z1092⟩,⟨Z1626,Z5788,Z1626,Z1626⟩,⟨(R Z2803 u102 102),(R (R Z6874 u52 52) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z558 91),Z3745,Z7428,(R u91 Z558 91)⟩,⟨(R Z1197 u71 71),(R Z4866 u8 8),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u101 Z1996 101),(R Z6150 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2941 121),(R Z6985 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,Z4062,Z7555,Z726⟩,⟨Z1354,Z5039,Z1354,Z1354⟩,⟨Z2242,(R Z6506 u108 108),Z2242,Z2242⟩,⟨Z3180,(R Z7083 u71 71),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3309,Z7229,(R u65 Z62 65)⟩,⟨Z936,Z4582,Z7686,Z936⟩,⟨Z1527,Z5544,Z1527,Z1527⟩,⟨Z2541,Z6777,Z2541,Z2541⟩⟩,⟨⟨(R u104 Z397 104),Z3515,Z7342,(R u104 Z397 104)⟩,⟨Z1108,(R Z4801 u8 8),Z7846,Z1108⟩,⟨Z1652,Z5869,Z1652,Z1652⟩,⟨Z2843,(R Z6910 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z605,Z3811,(R Z7471 u108 108),Z605⟩,⟨Z1223,(R Z4892 u8 8),Z1223,Z1223⟩,⟨(R u57 Z2067 57),Z6238,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),(R Z7021 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4202,Z7575,Z777⟩,⟨(R u91 Z1384 91),Z5276,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,(R (R (R Z6640 u52 52) u108 108) u116 116),Z2356,Z2356⟩,⟨Z3207,(R Z7106 u71 71),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,Z7263,(R u1 Z100 1)⟩,⟨Z995,Z4714,(R (R Z7728 u52 52) u116 116),Z995⟩,⟨Z1544,Z5661,Z1544,Z1544⟩,⟨(R Z2642 u116 116),(R (R Z6814 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z459,Z3574,(R Z7382 u108 108),Z459⟩,⟨Z1130,(R Z4823 u8 8),Z1130,Z1130⟩,⟨Z1773,Z6024,Z1773,Z1773⟩,⟨Z2887,Z6934,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z647 78),Z3863,(R Z7494 u108 108),(R u78 Z647 78)⟩,⟨Z1241,Z4930,Z1241,Z1241⟩,⟨(R Z2166 u108 108),Z6348,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7038 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z811,Z4274,(R (R (R Z7614 u52 52) u108 108) u116 116),Z811⟩,⟨(R u27 Z1401 27),Z5394,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6684,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3247,(R (R (R Z7141 u52 52) u71 71) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z177,Z3390,(R (R Z7287 u52 52) u116 116),Z177⟩,⟨(R Z1040 u116 116),(R Z4745 u8 8),(R (R Z7791 u52 52) u116 116),(R Z1040 u116 116)⟩,⟨(R u91 Z1584 91),Z5748,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2766,Z6850,Z2766,Z2766⟩⟩,⟨⟨Z499,Z3619,Z7398,Z499⟩,⟨Z1146,(R Z4847 u8 8),Z1146,Z1146⟩,⟨(R u104 Z1851 104),(R (R Z6086 u52 52) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2924 57),Z6962,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u78 Z709 78),(R Z3990 u8 8),(R (R Z7518 u52 52) u116 116),(R u78 Z709 78)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4984,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2226,(R Z6423 u108 108),Z2226,Z2226⟩,⟨(R u57 Z3118 57),(R Z7065 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4366,Z7630,(R u65 Z866 65)⟩,⟨Z1450,Z5454,Z1450,Z1450⟩,⟨Z2435,Z6726,Z2435,Z2435⟩,⟨Z3271,(R Z7165 u71 71),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,Z7200,(R u65 Z26 65)⟩,⟨Z924,Z4522,Z7673,Z924⟩,⟨Z1504,Z5503,Z1504,Z1504⟩,⟨(R u104 Z2475 104),Z6758,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3470,(R Z7325 u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨Z1096,(R Z4787 u8 8),Z7834,Z1096⟩,⟨Z1630,Z5819,Z1630,Z1630⟩,⟨Z2811,(R (R Z6879 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨Z578,Z3752,Z7432,Z578⟩,⟨Z1201,(R Z4876 u8 8),Z1201,Z1201⟩,⟨(R u104 Z2044 104),(R Z6158 u71 71),(R u104 Z2044 104),(R u104 Z2044 104)⟩,⟨(R u121 Z2945 121),Z6990,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z738,Z4082,Z7559,Z738⟩,⟨Z1358,Z5204,Z1358,Z1358⟩,⟨(R u101 Z2307 101),Z6512,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,(R Z7090 u71 71),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3313,(R (R Z7234 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u27 Z947 27),Z4614,(R (R Z7701 u52 52) u116 116),(R u27 Z947 27)⟩,⟨(R u78 Z1532 78),Z5562,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u98 Z2577 98),Z6793,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z406,Z3522,Z7351,Z406⟩,⟨Z1112,(R Z4806 u8 8),(R (R Z7850 u52 52) u116 116),Z1112⟩,⟨Z1656,Z5954,Z1656,Z1656⟩,⟨Z2853,Z6915,Z2853,Z2853⟩⟩,⟨⟨(R Z614 u108 108),Z3824,(R (R Z7475 u52 52) u116 116),(R Z614 u108 108)⟩,⟨Z1228,(R Z4899 u8 8),Z1228,Z1228⟩,⟨(R u121 Z2102 121),Z6272,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2978 121),Z7025,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z796,Z4218,Z7582,Z796⟩,⟨(R u91 Z1389 91),Z5313,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u78 Z2362 78),(R Z6647 u108 108),(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z3211,(R Z7112 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R Z7275 u108 108),(R u65 Z118 65)⟩,⟨(R Z1014 u52 52),Z4730,(R (R (R Z7778 u52 52) u108 108) u116 116),(R Z1014 u52 52)⟩,⟨Z1553,Z5709,Z1553,Z1553⟩,⟨(R u101 Z2729 101),(R Z6822 u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z482 u14 14),Z3589,Z7386,(R Z482 u14 14)⟩,⟨Z1134,(R Z4827 u8 8),Z1134,Z1134⟩,⟨Z1800,Z6038,Z1800,Z1800⟩,⟨Z2894,Z6946,Z2894,Z2894⟩⟩,⟨⟨Z670,Z3874,Z7498,Z670⟩,⟨Z1245,Z4945,Z1245,Z1245⟩,⟨Z2195,(R Z6375 u108 108),Z2195,Z2195⟩,⟨(R Z3074 u52 52),(R (R Z7046 u71 71) u108 108),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u78 Z817 78),Z4306,Z7618,(R u78 Z817 78)⟩,⟨(R u91 Z1421 91),Z5421,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R (R Z6698 u52 52) u116 116),Z2411,Z2411⟩,⟨Z3258,(R (R Z7153 u71 71) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z185,Z3417,Z7291,Z185⟩,⟨Z1053,(R Z4750 u8 8),Z7795,Z1053⟩,⟨(R u91 Z1591 91),Z5752,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2780,Z6855,Z2780,Z2780⟩⟩,⟨⟨Z509,Z3647,Z7405,Z509⟩,⟨Z1152,(R Z4851 u8 8),Z1152,Z1152⟩,⟨(R u101 Z1897 101),(R Z6106 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),(R (R Z6967 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4006 u8 8),(R (R Z7535 u52 52) u116 116),(R u78 Z713 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5017,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2230,Z6440,Z2230,Z2230⟩,⟨(R u121 Z3138 121),(R Z7069 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z883,Z4382,(R (R Z7639 u52 52) u116 116),Z883⟩,⟨Z1469,Z5460,Z1469,Z1469⟩,⟨Z2441,Z6730,Z2441,Z2441⟩,⟨Z3275,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3280,Z7183,(R u1 Z6 1)⟩,⟨Z906,Z4410,Z7655,Z906⟩,⟨Z1482,Z5466,Z1482,Z1482⟩,⟨Z2451,(R Z6743 u71 71),Z2451,Z2451⟩⟩,⟨⟨Z190,Z3434,Z7301,Z190⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4772 u8 8),(R Z7821 u108 108),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1606,Z5770,Z1606,Z1606⟩,⟨Z2788,(R Z6867 u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R Z7416 u108 108),(R u91 Z544 91)⟩,⟨Z1167,(R Z4857 u8 8),Z1167,Z1167⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z6122 u71 71),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2934 121),(R Z6975 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4026 u8 8),(R (R (R Z7548 u52 52) u108 108) u116 116),(R u78 Z718 78)⟩,⟨Z1330,Z5022,Z1330,Z1330⟩,⟨Z2235,(R (R Z6478 u52 52) u116 116),Z2235,Z2235⟩,⟨(R u121 Z3150 121),(R Z7076 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z35,Z3302,Z7212,Z35⟩,⟨Z929,Z4542,(R (R Z7678 u52 52) u116 116),Z929⟩,⟨Z1513,Z5510,Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z6763,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z390,Z3491,Z7331,Z390⟩,⟨Z1101,(R Z4792 u8 8),(R (R Z7839 u52 52) u116 116),Z1101⟩,⟨Z1641,Z5837,Z1641,Z1641⟩,⟨Z2833,(R (R (R Z6897 u52 52) u71 71) u116 116),Z2833,Z2833⟩⟩,⟨⟨Z589,Z3758,(R (R Z7440 u52 52) u116 116),Z589⟩,⟨Z1208,(R Z4883 u8 8),Z1208,Z1208⟩,⟨(R u104 Z2056 104),Z6200,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u57 Z2950 57),Z7006,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z763,Z4106,Z7565,Z763⟩,⟨(R u27 Z1377 27),Z5227,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),(R (R Z6586 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3199,(R Z7096 u71 71),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3321,(R Z7241 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z971 91),Z4654,(R Z7715 u108 108),(R u91 Z971 91)⟩,⟨Z1537,Z5601,Z1537,Z1537⟩,⟨(R Z2589 u116 116),(R (R Z6802 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3547,Z7367,(R u65 Z434 65)⟩,⟨Z1123,(R Z4814 u8 8),Z1123,Z1123⟩,⟨(R u98 Z1754 98),(R Z6004 u108 108),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2858,(R Z6925 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z630,Z3835,Z7481,Z630⟩,⟨Z1233,Z4922,Z1233,Z1233⟩,⟨Z2130,(R Z6321 u108 108),Z2130,Z2130⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7030,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4242,Z7599,(R Z802 u8 8)⟩,⟨Z1394,Z5366,Z1394,Z1394⟩,⟨(R u78 Z2374 78),(R (R Z6660 u52 52) u116 116),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3236,(R Z7117 u71 71),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z149,Z3376,Z7280,Z149⟩,⟨Z1027,(R Z4738 u8 8),(R (R Z7783 u52 52) u116 116),Z1027⟩,⟨(R u27 Z1564 27),Z5729,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2740 101),Z6828,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z489,Z3602,Z7391,Z489⟩,⟨Z1139,(R Z4836 u8 8),Z1139,Z1139⟩,⟨(R Z1814 u97 97),Z6058,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u104 Z2905 104),Z6953,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u78 Z702 78),Z3883,Z7506,(R u78 Z702 78)⟩,⟨Z1250,Z4956,Z1250,Z1250⟩,⟨(R Z2217 u108 108),(R (R Z6388 u52 52) u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3100 u116 116),(R Z7051 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z823,Z4334,(R (R Z7623 u52 52) u116 116),Z823⟩,⟨(R u91 Z1426 91),Z5432,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,Z6716,Z2427,Z2427⟩,⟨Z3264,(R Z7158 u71 71),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3284,Z7187,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z913,Z4470,Z7659,Z913⟩,⟨Z1495,Z5474,Z1495,Z1495⟩,⟨(R Z2461 u40 40),Z6748,(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3441,(R Z7313 u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1075,(R Z4776 u8 8),(R Z7825 u108 108),Z1075⟩,⟨Z1621,Z5778,Z1621,Z1621⟩,⟨Z2797,Z6871,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z554 91),Z3729,Z7422,(R u91 Z554 91)⟩,⟨Z1183,(R Z4863 u8 8),Z1183,Z1183⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6143 u71 71) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2938 121),Z6979,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4046 u8 8),Z7552,(R u78 Z722 78)⟩,⟨Z1350,Z5033,Z1350,Z1350⟩,⟨Z2239,Z6491,Z2239,Z2239⟩,⟨Z3173,(R Z7080 u71 71),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3306,Z7224,(R u1 Z40 1)⟩,⟨Z933,Z4562,(R (R Z7682 u52 52) u116 116),Z933⟩,⟨(R Z1524 u14 14),Z5539,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u121 Z2525 121),Z6774,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u104 Z394 104),Z3509,Z7338,(R u104 Z394 104)⟩,⟨Z1105,(R Z4798 u8 8),(R (R Z7843 u52 52) u116 116),Z1105⟩,⟨Z1649,Z5850,Z1649,Z1649⟩,⟨Z2839,Z6903,Z2839,Z2839⟩⟩,⟨⟨Z593,Z3764,(R Z7468 u108 108),Z593⟩,⟨Z1216,(R Z4887 u8 8),Z1216,Z1216⟩,⟨(R u104 (R Z2060 u102 102) 104),(R (R Z6220 u52 52) u116 116),(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,⟨(R u57 Z2955 57),(R Z7017 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4190,Z7572,(R Z774 u71 71)⟩,⟨(R u91 Z1381 91),Z5261,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R Z6635 u108 108),Z2329,Z2329⟩,⟨Z3204,(R (R (R Z7103 u52 52) u71 71) u116 116),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3331,Z7260,(R u1 Z91 1)⟩,⟨(R u91 Z980 91),Z4670,Z7721,(R u91 Z980 91)⟩,⟨Z1541,Z5634,Z1541,Z1541⟩,⟨Z2632,(R Z6811 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z447 65),Z3566,(R (R (R Z7379 u52 52) u108 108) u116 116),(R u65 Z447 65)⟩,⟨Z1127,(R Z4819 u8 8),Z1127,Z1127⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6016 u52 52) u116 116),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2868,Z6929,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z3860,Z7487,(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1237,Z4927,Z1237,Z1237⟩,⟨(R u98 Z2160 98),(R (R Z6336 u52 52) u116 116),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7034,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z806 78),Z4258,Z7604,(R u78 Z806 78)⟩,⟨(R u27 Z1398 27),Z5383,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R Z6674 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3241,(R (R (R Z7124 u52 52) u71 71) u116 116),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3385,Z7284,(R Z164 u8 8)⟩,⟨(R Z1037 u116 116),(R Z4742 u8 8),(R (R Z7787 u52 52) u116 116),(R Z1037 u116 116)⟩,⟨(R u27 Z1571 27),Z5736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2748,(R (R Z6835 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z496 78),Z3615,Z7395,(R u78 Z496 78)⟩,⟨Z1143,(R Z4844 u8 8),Z1143,Z1143⟩,⟨Z1827,(R Z6076 u108 108),Z1827,Z1827⟩,⟨(R u57 Z2916 57),Z6957,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z706 78),(R Z3974 u8 8),Z7511,(R u78 Z706 78)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4963,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨Z3105,(R (R Z7061 u71 71) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z842 1),Z4354,(R (R Z7627 u52 52) u116 116),(R u1 Z842 1)⟩,⟨(R u91 Z1430 91),Z5447,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2432,Z6720,Z2432,Z2432⟩,⟨Z3268,(R Z7162 u71 71),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,Z7197,(R u65 Z22 65)⟩,⟨Z920,Z4506,(R Z7670 u108 108),Z920⟩,⟨Z1500,Z5491,Z1500,Z1500⟩,⟨(R u104 Z2469 104),Z6753,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),Z3447,Z7318,(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1093,(R Z4782 u8 8),(R Z7830 u108 108),Z1093⟩,⟨Z1627,Z5789,Z1627,Z1627⟩,⟨(R Z2804 u102 102),Z6875,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z560,Z3747,Z7429,Z560⟩,⟨(R Z1198 u71 71),(R Z4867 u8 8),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u101 Z1998 101),(R Z6152 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2942 121),Z6986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z4066,Z7556,Z728⟩,⟨Z1355,Z5053,Z1355,Z1355⟩,⟨Z2243,(R Z6507 u108 108),Z2243,Z2243⟩,⟨Z3181,(R Z7084 u71 71),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3310,(R Z7231 u108 108),(R u65 Z63 65)⟩,⟨(R u27 Z938 27),Z4586,Z7687,(R u27 Z938 27)⟩,⟨(R u78 Z1529 78),Z5548,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z6786 u108 108),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R u104 Z398 104),Z3517,(R Z7346 u108 108),(R u104 Z398 104)⟩,⟨Z1109,(R Z4802 u8 8),Z7847,Z1109⟩,⟨Z1653,Z5870,Z1653,Z1653⟩,⟨Z2845,Z6912,Z2845,Z2845⟩⟩,⟨⟨Z608,Z3816,(R Z7472 u108 108),Z608⟩,⟨(R Z1224 u8 8),(R Z4896 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2093 121),(R Z6265 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),Z7022,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z783,Z4206,Z7576,Z783⟩,⟨(R u91 Z1385 91),Z5285,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,(R Z6642 u108 108),Z2358,Z2358⟩,⟨Z3208,(R Z7107 u71 71),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,Z7264,(R u1 Z101 1)⟩,⟨Z1001,Z4718,(R (R Z7729 u52 52) u116 116),Z1001⟩,⟨(R u78 Z1545 78),Z5671,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2644 u116 116),Z6815,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z475,Z3575,Z7383,Z475⟩,⟨Z1131,(R Z4824 u8 8),Z1131,Z1131⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6030 u71 71),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u104 Z2888 104),(R Z6939 u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u78 Z648 78),Z3864,Z7495,(R u78 Z648 78)⟩,⟨Z1242,Z4933,Z1242,Z1242⟩,⟨Z2170,Z6350,Z2170,Z2170⟩,⟨Z3052,(R Z7039 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z814 78),Z4278,(R Z7615 u108 108),(R u78 Z814 78)⟩,⟨(R u27 Z1402 27),Z5399,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6690 u52 52) u116 116),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3251,(R Z7143 u71 71),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z178,Z3412,(R (R Z7288 u52 52) u116 116),Z178⟩,⟨(R Z1041 u116 116),(R Z4747 u8 8),(R (R Z7792 u52 52) u116 116),(R Z1041 u116 116)⟩,⟨(R u91 Z1585 91),Z5749,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u38 Z2767 38),(R (R Z6852 u52 52) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z500,Z3620,Z7399,Z500⟩,⟨Z1147,(R Z4848 u8 8),Z1147,Z1147⟩,⟨(R u104 (R u98 Z1857 98) 104),(R (R Z6088 u52 52) u116 116),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u57 Z2926 57),(R Z6964 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z710 78),(R Z3994 u8 8),Z7519,(R u78 Z710 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5005,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,(R (R Z6434 u52 52) u116 116),Z2227,Z2227⟩,⟨(R u121 Z3132 121),(R Z7066 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4370,Z7631,(R u65 Z868 65)⟩,⟨Z1455,Z5455,Z1455,Z1455⟩,⟨Z2436,(R (R Z6727 u52 52) u116 116),Z2436,Z2436⟩,⟨Z3272,(R Z7166 u71 71),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3297,Z7206,(R u65 Z28 65)⟩,⟨Z925,Z4526,(R (R Z7674 u52 52) u116 116),Z925⟩,⟨Z1505,Z5505,Z1505,Z1505⟩,⟨(R u104 Z2476 104),Z6759,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3471,Z7326,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1097,(R Z4788 u8 8),Z7835,Z1097⟩,⟨Z1631,Z5820,Z1631,Z1631⟩,⟨Z2813,(R (R Z6880 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨Z580,Z3753,Z7433,Z580⟩,⟨Z1202,(R Z4879 u8 8),Z1202,Z1202⟩,⟨(R u104 Z2045 104),(R Z6162 u71 71),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2946,(R Z7002 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z739,Z4086,(R (R Z7561 u52 52) u116 116),Z739⟩,⟨(R u27 Z1363 27),Z5208,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2310 101),(R (R Z6518 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3193,(R (R (R Z7091 u52 52) u71 71) u116 116),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3314,Z7235,(R u65 Z67 65)⟩,⟨(R u27 Z954 27),Z4622,Z7703,(R u27 Z954 27)⟩,⟨Z1533,Z5570,Z1533,Z1533⟩,⟨(R u98 Z2584 98),Z6795,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3524,(R Z7363 u108 108),(R u1 Z408 1)⟩,⟨Z1113,(R Z4810 u8 8),(R (R Z7851 u52 52) u116 116),Z1113⟩,⟨Z1657,Z5956,Z1657,Z1657⟩,⟨Z2854,Z6918,Z2854,Z2854⟩⟩,⟨⟨(R Z615 u108 108),Z3825,Z7476,(R Z615 u108 108)⟩,⟨Z1229,(R Z4900 u8 8),Z1229,Z1229⟩,⟨(R u121 Z2106 121),Z6294,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),Z7026,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4222,(R (R Z7584 u52 52) u116 116),(R (R Z798 u8 8) u14 14)⟩,⟨(R u91 Z1390 91),Z5320,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u78 Z2365 78),(R Z6649 u108 108),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨Z3219,(R Z7113 u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R Z7276 u108 108),(R u65 Z129 65)⟩,⟨(R Z1015 u52 52),(R Z4734 u8 8),(R Z7779 u108 108),(R Z1015 u52 52)⟩,⟨(R u27 Z1554 27),Z5710,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2732 101),Z6824,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z484 u14 14),Z3591,Z7387,(R Z484 u14 14)⟩,⟨Z1135,(R Z4832 u8 8),Z1135,Z1135⟩,⟨Z1801,Z6042,Z1801,Z1801⟩,⟨(R u104 Z2895 104),Z6947,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z698 78),Z3875,Z7499,(R u78 Z698 78)⟩,⟨Z1246,Z4952,Z1246,Z1246⟩,⟨Z2207,(R Z6376 u108 108),Z2207,Z2207⟩,⟨Z3075,(R Z7047 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R u78 Z818 78),Z4314,(R (R Z7619 u52 52) u116 116),(R u78 Z818 78)⟩,⟨(R u91 Z1422 91),Z5424,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2414,Z6702,Z2414,Z2414⟩,⟨Z3259,(R (R (R (R Z7154 u52 52) u71 71) u108 108) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z186,Z3418,Z7292,Z186⟩,⟨(R Z1063 u5 5),(R Z4768 u8 8),Z7796,(R Z1063 u5 5)⟩,⟨(R u91 Z1592 91),Z5760,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2781,(R Z6863 u108 108),Z2781,Z2781⟩⟩,⟨⟨Z512,Z3651,(R (R Z7407 u52 52) u116 116),Z512⟩,⟨Z1158,(R Z4852 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R Z6110 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2930 121),Z6968,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4010 u8 8),Z7536,(R u78 Z714 78)⟩,⟨Z1307,Z5018,Z1307,Z1307⟩,⟨Z2231,Z6442,Z2231,Z2231⟩,⟨(R u121 Z3142 121),(R Z7070 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z894,Z4386,Z7640,Z894⟩,⟨Z1470,Z5461,Z1470,Z1470⟩,⟨Z2442,(R Z6731 u71 71),Z2442,Z2442⟩,⟨Z3276,(R Z7171 u71 71),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3281,(R (R Z7184 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z908,Z4414,(R (R Z7656 u52 52) u116 116),Z908⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨Z2454,(R (R (R Z6744 u52 52) u71 71) u116 116),Z2454,Z2454⟩⟩,⟨⟨Z191,Z3436,(R (R Z7303 u52 52) u116 116),Z191⟩,⟨Z1069,(R Z4773 u8 8),(R Z7822 u108 108),Z1069⟩,⟨Z1608,Z5771,Z1608,Z1608⟩,⟨Z2790,(R Z6868 u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z546 91),Z3722,Z7417,(R u91 Z546 91)⟩,⟨Z1175,(R Z4858 u8 8),Z1175,Z1175⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6126 u71 71),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2935 121),Z6976,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4034 u8 8),(R Z7549 u108 108),(R u78 Z719 78)⟩,⟨Z1331,Z5026,Z1331,Z1331⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨Z3155,(R Z7077 u71 71),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3303,Z7213,(R u1 Z36 1)⟩,⟨Z930,Z4546,Z7679,Z930⟩,⟨Z1515,Z5521,Z1515,Z1515⟩,⟨(R u121 Z2516 121),Z6770,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z391,Z3493,Z7332,Z391⟩,⟨Z1102,(R Z4795 u8 8),Z7840,Z1102⟩,⟨Z1643,Z5847,Z1643,Z1643⟩,⟨Z2834,(R Z6898 u71 71),Z2834,Z2834⟩⟩,⟨⟨Z590,Z3760,Z7441,Z590⟩,⟨Z1210,(R Z4884 u8 8),Z1210,Z1210⟩,⟨(R u104 Z2057 104),(R Z6208 u108 108),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2951 57),Z7007,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,Z4110,Z7567,Z766⟩,⟨(R u91 Z1378 91),Z5230,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R (R Z6588 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3200,(R Z7098 u71 71),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R (R Z7244 u52 52) u116 116),Z88⟩,⟨(R u91 Z973 91),Z4658,(R Z7716 u108 108),(R u91 Z973 91)⟩,⟨(R u78 Z1538 78),Z5606,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2594,Z6804,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z437 65),Z3548,Z7368,(R u65 Z437 65)⟩,⟨Z1124,(R Z4815 u8 8),Z1124,Z1124⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6006,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2859,Z6926,Z2859,Z2859⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3854,(R (R Z7483 u52 52) u116 116),(R (R Z639 u5 5) u14 14)⟩,⟨Z1234,Z4923,Z1234,Z1234⟩,⟨Z2140,(R Z6323 u108 108),Z2140,Z2140⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7031 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4246,(R (R Z7601 u52 52) u116 116),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1395 27),Z5375,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),Z6662,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3237,(R Z7119 u71 71),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z161,Z3378,Z7281,Z161⟩,⟨Z1029,(R Z4739 u8 8),Z7784,Z1029⟩,⟨(R u27 Z1565 27),Z5731,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2742 101),Z6830,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u78 Z491 78),Z3603,(R (R Z7392 u52 52) u116 116),(R u78 Z491 78)⟩,⟨Z1140,(R Z4837 u8 8),Z1140,Z1140⟩,⟨(R Z1815 u97 97),Z6066,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2907 u116 116),Z6954,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u78 Z703 78),Z3884,Z7507,(R u78 Z703 78)⟩,⟨Z1251,Z4957,Z1251,Z1251⟩,⟨(R Z2219 u108 108),Z6390,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3101 u108 108),(R Z7052 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z828,Z4338,Z7624,Z828⟩,⟨(R u91 Z1427 91),Z5436,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,⟨Z3265,(R (R (R Z7159 u52 52) u71 71) u116 116),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3288,Z7190,(R u65 Z19 65)⟩,⟨Z914,Z4486,(R Z7667 u108 108),Z914⟩,⟨Z1496,Z5478,Z1496,Z1496⟩,⟨(R u104 Z2463 104),Z6750,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3443,Z7314,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1089,(R Z4777 u8 8),(R (R (R Z7827 u52 52) u108 108) u116 116),Z1089⟩,⟨Z1622,Z5785,Z1622,Z1622⟩,⟨(R Z2800 u102 102),Z6872,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u91 Z555 91),Z3742,Z7423,(R u91 Z555 91)⟩,⟨Z1187,(R Z4864 u8 8),Z1187,Z1187⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6144 u71 71) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2939 121),Z6981,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z723 78),Z4054,(R (R Z7553 u52 52) u116 116),(R u78 Z723 78)⟩,⟨Z1351,Z5036,Z1351,Z1351⟩,⟨Z2240,Z6492,Z2240,Z2240⟩,⟨Z3174,(R Z7081 u71 71),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3307,Z7225,(R u1 Z41 1)⟩,⟨Z934,Z4574,(R (R Z7683 u52 52) u116 116),Z934⟩,⟨(R Z1525 u14 14),Z5540,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u121 Z2529 121),(R (R Z6775 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u104 Z395 104),Z3510,(R (R Z7339 u52 52) u116 116),(R u104 Z395 104)⟩,⟨Z1106,(R Z4799 u8 8),(R (R Z7844 u52 52) u116 116),Z1106⟩,⟨Z1650,Z5851,Z1650,Z1650⟩,⟨Z2840,Z6905,Z2840,Z2840⟩⟩,⟨⟨Z596,Z3780,(R Z7469 u108 108),Z596⟩,⟨Z1219,(R Z4888 u8 8),Z1219,Z1219⟩,⟨(R u104 (R Z2061 u102 102) 104),Z6222,(R u104 (R Z2061 u102 102) 104),(R u104 (R Z2061 u102 102) 104)⟩,⟨(R u57 Z2956 57),(R (R (R Z7018 u52 52) u108 108) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4194,Z7573,(R Z775 u71 71)⟩,⟨(R u91 Z1382 91),Z5264,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,(R Z6636 u108 108),Z2341,Z2341⟩,⟨Z3205,(R Z7104 u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R (R Z7261 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),Z4694,(R (R Z7723 u52 52) u116 116),(R u91 Z982 91)⟩,⟨(R u78 Z1542 78),Z5636,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2639,Z6812,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z450 65),Z3568,(R Z7380 u108 108),(R u65 Z450 65)⟩,⟨Z1128,(R Z4821 u8 8),Z1128,Z1128⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6018,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2874,Z6930,Z2874,Z2874⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3861,Z7489,(R (R Z644 u5 5) u45 45)⟩,⟨Z1238,Z4928,Z1238,Z1238⟩,⟨(R u98 Z2161 98),Z6338,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7035,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z807 78),Z4266,(R Z7612 u108 108),(R u78 Z807 78)⟩,⟨(R u27 Z1399 27),Z5387,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R (R Z6676 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3245,(R Z7126 u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z172,Z3386,Z7285,Z172⟩,⟨(R Z1038 u116 116),(R Z4743 u8 8),Z7788,(R Z1038 u116 116)⟩,⟨(R u27 Z1572 27),Z5737,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z497 78),Z3616,Z7396,(R u78 Z497 78)⟩,⟨Z1144,(R Z4845 u8 8),Z1144,Z1144⟩,⟨(R u104 (R u98 Z1845 98) 104),Z6082,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R u57 Z2918 57),Z6959,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z707 78),(R Z3982 u8 8),Z7513,(R u78 Z707 78)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4969,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,(R Z6421 u108 108),Z2224,Z2224⟩,⟨(R u57 Z3106 57),(R Z7062 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4358,(R (R Z7628 u52 52) u116 116),(R u65 Z859 65)⟩,⟨Z1446,Z5450,Z1446,Z1446⟩,⟨Z2433,Z6722,Z2433,Z2433⟩,⟨Z3269,(R (R (R Z7163 u52 52) u71 71) u116 116),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3294,(R (R Z7198 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z921,Z4514,(R Z7671 u108 108),Z921⟩,⟨Z1501,Z5492,Z1501,Z1501⟩,⟨(R u104 Z2470 104),Z6755,(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨(R u78 Z287 78),Z3449,Z7319,(R u78 Z287 78)⟩,⟨Z1094,(R Z4783 u8 8),(R Z7831 u108 108),Z1094⟩,⟨Z1628,Z5793,Z1628,Z1628⟩,⟨(R Z2805 u102 102),Z6876,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z565,Z3749,(R (R Z7430 u52 52) u116 116),Z565⟩,⟨(R Z1199 u71 71),(R Z4872 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u104 Z2042 104),(R (R (R Z6154 u52 52) u71 71) u116 116),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2943 121),(R (R Z6988 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4074,(R (R Z7557 u52 52) u116 116),Z733⟩,⟨Z1356,Z5193,Z1356,Z1356⟩,⟨Z2245,(R Z6508 u108 108),Z2245,Z2245⟩,⟨Z3186,(R (R Z7088 u71 71) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3311,Z7232,(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4594,(R Z7698 u108 108),(R u27 Z941 27)⟩,⟨Z1530,Z5550,Z1530,Z1530⟩,⟨(R u98 Z2573 98),(R (R Z6789 u52 52) u116 116),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u104 Z399 104),Z3519,Z7347,(R u104 Z399 104)⟩,⟨Z1110,(R Z4803 u8 8),Z7848,Z1110⟩,⟨Z1654,Z5871,Z1654,Z1654⟩,⟨Z2847,(R (R Z6913 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z612,Z3820,(R Z7473 u108 108),Z612⟩,⟨(R Z1225 u8 8),(R Z4897 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2096 121),(R Z6267 u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),(R (R Z7023 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z784,Z4210,Z7577,Z784⟩,⟨(R u91 Z1387 91),Z5288,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u78 Z2359 78),(R Z6644 u108 108),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨Z3209,(R Z7109 u71 71),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R Z7272 u108 108),(R u65 Z116 65)⟩,⟨(R Z1011 u52 52),Z4722,(R Z7776 u108 108),(R Z1011 u52 52)⟩,⟨(R u78 Z1546 78),Z5689,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2645 u116 116),Z6816,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z480 u14 14),Z3578,(R (R Z7384 u52 52) u116 116),(R Z480 u14 14)⟩,⟨Z1132,(R Z4825 u8 8),Z1132,Z1132⟩,⟨(R (R Z1788 u33 33) u39 39),Z6034,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2889,(R (R Z6942 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z651 78),Z3866,Z7496,(R u78 Z651 78)⟩,⟨Z1243,Z4934,Z1243,Z1243⟩,⟨Z2175,Z6358,Z2175,Z2175⟩,⟨Z3064,(R Z7040 u71 71),Z3064,Z3064⟩⟩,⟨⟨(R u78 Z815 78),Z4286,(R Z7616 u108 108),(R u78 Z815 78)⟩,⟨(R u27 Z1403 27),Z5400,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6693 u52 52) u116 116),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3253,(R Z7144 u71 71),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z182,Z3413,(R (R Z7289 u52 52) u116 116),Z182⟩,⟨Z1042,(R Z4748 u8 8),(R (R Z7793 u52 52) u116 116),Z1042⟩,⟨(R u91 Z1586 91),Z5750,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2768,Z6853,Z2768,Z2768⟩⟩,⟨⟨Z501,Z3642,Z7400,Z501⟩,⟨Z1148,(R Z4849 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z6090,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2927 57),Z6965,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z711 78),(R Z3998 u8 8),Z7520,(R u78 Z711 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5013,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2228,(R (R Z6436 u52 52) u116 116),Z2228,Z2228⟩,⟨(R u121 Z3136 121),(R Z7067 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z875 65),Z4374,(R Z7636 u108 108),(R u65 Z875 65)⟩,⟨Z1461,Z5456,Z1461,Z1461⟩,⟨Z2438,Z6728,Z2438,Z2438⟩,⟨Z3273,(R (R (R Z7167 u52 52) u71 71) u116 116),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3298,(R Z7208 u108 108),(R u65 Z29 65)⟩,⟨Z926,Z4530,Z7675,Z926⟩,⟨Z1507,Z5506,Z1507,Z1507⟩,⟨Z2477,(R (R Z6760 u52 52) u116 116),Z2477,Z2477⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3472,Z7327,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1098,(R Z4789 u8 8),Z7836,Z1098⟩,⟨Z1632,Z5822,Z1632,Z1632⟩,⟨Z2815,Z6881,Z2815,Z2815⟩⟩,⟨⟨Z583,Z3754,(R Z7437 u108 108),Z583⟩,⟨Z1203,(R Z4880 u8 8),Z1203,Z1203⟩,⟨(R u104 Z2046 104),(R Z6164 u71 71),(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z754,Z4090,(R (R Z7562 u52 52) u116 116),Z754⟩,⟨(R u27 Z1365 27),Z5211,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),Z6580,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,(R Z7092 u71 71),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3315,Z7236,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z964 91),Z4634,(R Z7712 u108 108),(R u91 Z964 91)⟩,⟨(R u78 Z1534 78),Z5587,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2585,(R Z6799 u108 108),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z411 1),Z3525,Z7364,(R u1 Z411 1)⟩,⟨Z1114,(R Z4811 u8 8),Z1114,Z1114⟩,⟨Z1658,Z5964,Z1658,Z1658⟩,⟨Z2855,Z6919,Z2855,Z2855⟩⟩,⟨⟨(R Z616 u108 108),Z3828,Z7478,(R Z616 u108 108)⟩,⟨Z1230,(R Z4901 u8 8),Z1230,Z1230⟩,⟨(R u121 Z2109 121),Z6298,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2980 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4226,Z7585,(R (R Z799 u8 8) u14 14)⟩,⟨(R u91 Z1391 91),Z5333,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,(R Z6651 u108 108),Z2367,Z2367⟩,⟨Z3232,(R (R (R Z7114 u52 52) u71 71) u116 116),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R Z7277 u108 108),(R u65 Z130 65)⟩,⟨Z1016,(R Z4735 u8 8),(R Z7780 u108 108),Z1016⟩,⟨(R u27 Z1558 27),Z5714,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2734 101),(R (R Z6825 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z485 u14 14),Z3593,(R (R Z7388 u52 52) u116 116),(R Z485 u14 14)⟩,⟨Z1136,(R Z4833 u8 8),Z1136,Z1136⟩,⟨Z1811,Z6046,Z1811,Z1811⟩,⟨(R u104 Z2899 104),Z6948,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u78 Z699 78),Z3880,Z7501,(R u78 Z699 78)⟩,⟨Z1247,Z4953,Z1247,Z1247⟩,⟨Z2209,(R (R Z6385 u52 52) u116 116),Z2209,Z2209⟩,⟨(R Z3076 u52 52),(R Z7048 u71 71),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u78 Z819 78),Z4322,Z7620,(R u78 Z819 78)⟩,⟨(R u91 Z1423 91),Z5427,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2415,Z6706,Z2415,Z2415⟩,⟨Z3260,(R (R Z7155 u71 71) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z187,Z3420,Z7295,Z187⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4769 u8 8),(R Z7818 u108 108),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u91 Z1596 91),Z5761,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2783,(R Z6864 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u27 Z518 27),Z3708,Z7408,(R u27 Z518 27)⟩,⟨Z1160,(R Z4854 u8 8),Z1160,Z1160⟩,⟨(R u101 Z1902 101),(R Z6112 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2931 121),Z6969,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4014 u8 8),Z7537,(R u78 Z715 78)⟩,⟨Z1324,Z5019,Z1324,Z1324⟩,⟨Z2232,Z6445,Z2232,Z2232⟩,⟨(R u121 Z3143 121),(R Z7071 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z896,Z4390,Z7642,Z896⟩,⟨Z1475,Z5462,Z1475,Z1475⟩,⟨Z2445,(R Z6733 u71 71),Z2445,Z2445⟩,⟨Z3277,(R Z7172 u71 71),Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39401 ok39401)
