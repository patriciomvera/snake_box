import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s38763 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 13288276038) (lf 57349)) (node (lf 11745435815) (lf 1008913531397734458) (lf 11745435815) (lf 11745435815)) (node (lf 57729259970569) (lf 9298185939426093072448) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 738667310608580620) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40134926082057) (lf 3522869) (lf 1071965570348023878) (lf 40134926082057)) (node (lf 16040583343) (lf 7822194189957278826520) (lf 16040583343) (lf 16040583343)) (node (lf 15101190345) (lf 9372063008604333998182) (lf 15101190345) (lf 15101190345)) (node (lf 68726792429645) (lf 8781316789903305113614) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671562903) (lf 3391845) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 9150395800859894513704) (lf 12953526425) (lf 12953526425)) (node (lf 66526426865737) (lf 17181892736) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 7305649324896429572116) (lf 1728691) (lf 1728691))) (node (node (lf 10551960982613777399822) (lf 878300893987373086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325087) (lf 7822320301741961707564) (lf 12819325087) (lf 12819325087)) (node (lf 8265145767599913156766) (lf 120955406614536) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492573) (lf 8191246166121964421146) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597575) (lf 3293449) (lf 130856648556636) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 954873085252239432) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745551) (lf 9371909869724328706120) (lf 745551) (lf 745551)) (node (lf 66527500755045) (lf 140746884644876) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 221195) (lf 3440961) (lf 1062971565098647640) (lf 221195)) (node (lf 93091568007182266614972436) (lf 8265042148516679974936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1744981) (lf 98415686647820) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 107761669537806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028832560988168) (lf 3244399) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150620029082) (lf 9371810772940340330536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967087323) (lf 135805658841176) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 7231970434992514236436) (lf 16712114357) (lf 16712114357))) (node (node (lf 1843359) (lf 900827139132686376) (lf 1843359) (lf 1843359)) (node (lf 17248559293) (lf 8412724198492798189612) (lf 17248559293) (lf 17248559293)) (node (lf 15101321437) (lf 8191246156226359771144) (lf 15101321437) (lf 15101321437)) (node (lf 141304224522429) (lf 8781695098869074690074) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 9445615774628938547260) (lf 9463472261)) (node (lf 15772016813) (lf 1026938375871692886) (lf 15772016813) (lf 15772016813)) (node (lf 6241755205) (lf 8486466160781729382484) (lf 6241755205) (lf 6241755205)) (node (lf 128108608659625) (lf 8707754992490189996044) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 9371954879332323426328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364932) (lf 12013748250) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114718415) (lf 8560172033800502018062) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579283) (lf 3539321) (lf 10671579283) (lf 10671579283)) (node (lf 12685107381) (lf 8486466136592473571368) (lf 12685107381) (lf 12685107381)) (node (lf 12839492374438441861204) (lf 639585919782993928) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 1062930883168370708) (lf 2023639) (lf 2023639))) (node (node (lf 1368227) (lf 1026927928967725100) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139264581) (lf 8781695088973470040072) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358985951) (lf 882795692824231972) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 999906875724726340) (lf 9597689991)) (node (lf 15906218149) (lf 1144040762276560998) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 8486511197877514797142) (lf 6375989319) (lf 6375989319)) (node (lf 7449976939) (lf 8781650055176219508748) (lf 7449976939) (lf 7449976939))) (node (node (lf 14295408787) (lf 3178845) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 8486466131094915432478) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 1466456) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 811091) (lf 8707863079980758712334) (lf 811091) (lf 811091))) (node (node (lf 1810581) (lf 878297595049787416) (lf 1810581) (lf 1810581)) (node (lf 1564735) (lf 9372062974519473537064) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 693629115311538184) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 107762474844186) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 878304193998700596) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 9298167921729048674362) (lf 127008023060679) (lf 127008023060679)) (node (lf 125909316706469) (lf 8117234002149041668108) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590849) (lf 108864268189756) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 90119) (lf 9482770506747171569856) (lf 129755660517446) (lf 90119)) (node (lf 15503515811) (lf 1135014320964337722) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 9372081002112122585152) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214782563847118798886) (lf 8707601870102859120652) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 110512261111943) (lf 3473719) (lf 8707863110767084290118) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 9150359763266782461976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843401) (lf 9127223304) (lf 1843401) (lf 1843401)) (node (lf 13429720636300764741676) (lf 693632413846421518) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 8264979106917989695528) (lf 16711622809) (lf 16711622809)) (node (lf 53332287234073) (lf 107764152729668) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121131109) (lf 8707601874500905631764) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966579355) (lf 954870333990141982) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 8486403088396713525292) (lf 17114325151) (lf 17114325151)) (node (lf 9371950412022486253726) (lf 130851011411976) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658419772) (lf 1044919782925336602) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 873787397950718084) (lf 3244301) (lf 130856782774366) (lf 873787397950718084)) (node (lf 128104447402121) (lf 1035937878545055816) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695949) (lf 9298167929425630068808) (lf 1695949) (lf 1695949)) (node (lf 66527500754985) (lf 7305793435686459179020) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3178821) (lf 1071986461069115480) (lf 1171471)) (node (lf 134702859460773) (lf 9371846792941266337816) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133264076821) (lf 1062926485860220940) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826438291503) (lf 122055320911886) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893321) (lf 3482023) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 8412616109902717845544) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070931) (lf 5682227753418909384712) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 882786896731209748) (lf 16443547861) (lf 16443547861))) (node (node (lf 1581209) (lf 1026927928699289640) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 8486529189186280128556) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 990866690986934280) (lf 17248821469) (lf 17248821469)) (node (lf 139104127525053) (lf 108862657576996) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 1071960072789884988) (lf 10000375941)) (node (lf 102266259734690) (lf 1144031966183538774) (lf 102266259734690) (lf 102266259734690)) (node (lf 6241755149) (lf 8412724220483030745172) (lf 6241755149) (lf 6241755149)) (node (lf 136904835915945) (lf 999876089399148556) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3293515) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 9372080980121890029592) (lf 1515671) (lf 1515671)) (node (lf 9003002017000365523092) (lf 16577232932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372022478413690945710) (lf 8117459183229922230286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269909) (lf 3539325) (lf 1269909) (lf 1269909)) (node (lf 16980091067) (lf 8412724196293774934056) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 6051198663690790535176) (lf 123709890978005) (lf 123709890978005)) (node (lf 113643749955258445950812216) (lf 8707854076080038838292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 55528894275619) (lf 1144021519279570988) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 9371846808334429126708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 64328745951333) (lf 7305550241306580729868) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099734106302) (lf 891802892078989348) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3424553) (lf 1153029265337024580) (lf 10134610055)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 9371981935014948159574) (lf 6375989263) (lf 6375989263)) (node (lf 15906726115) (lf 9445777877827245113356) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516071190661) (lf 3293533) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 7895981175048344272936) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603593) (lf 14899634270) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007267) (lf 9445795893325266255886) (lf 2007267) (lf 2007267))) (node (node (lf 12684796045) (lf 900827138058944536) (lf 12684796045) (lf 12684796045)) (node (lf 8523358271) (lf 7822230229749414133804) (lf 8523358271) (lf 8523358271)) (node (lf 69825364418591) (lf 8707556831907562078216) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599003) (lf 122056126218266) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229436549) (lf 963877534721294388) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644037) (lf 8781316788803793485836) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304359002361) (lf 127555966140476) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 14898937944) (lf 548883)) (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 8486457146985404858440) (lf 15638012101) (lf 15638012101)) (node (lf 131407143526599) (lf 107761535320076) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 756688309476966532) (lf 3391803) (lf 8781713137456840015942) (lf 756688309476966532)) (node (lf 1482931) (lf 9150395792063801491480) (lf 1482931) (lf 1482931)) (node (lf 102157552558725185994768402) (lf 891787497708085256) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 15906726117) (lf 7231862345302922264590) (lf 15906726117) (lf 15906726117))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091634) (lf 9371783751342576058408) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103971162662587912732344344) (lf 1112518863621029958) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566549) (lf 108861583835156) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966579343) (lf 1035935127282958366) (lf 14966579343) (lf 14966579343)) (node (lf 11806492703664705601592) (lf 8265096202707324796972) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010329689) (lf 8117414143935113560072) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304224768189) (lf 8707854079378573721626) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 140753058660456) (lf 2483101701)) (node (lf 128105521160329) (lf 963886881576763476) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695939) (lf 9371972920119112007752) (lf 1695939) (lf 1695939)) (node (lf 57731139051561) (lf 8560172032700990390284) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 113260302033030) (lf 3293509) (lf 9445804943405474496604) (lf 113260302033030)) (node (lf 9002839869819446395028) (lf 8265105198911463276568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 12013649934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584176538449985582) (lf 140747018862606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 828746454143238280) (lf 3539315) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977645) (lf 9371846801737359360040) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846119067) (lf 630578720528236552) (lf 16846119067) (lf 16846119067)) (node (lf 2023543) (lf 9445615752638705991700) (lf 2023543) (lf 2023543))) (node (node (lf 123158188507288) (lf 1144021519011135528) (lf 123158188507288) (lf 123158188507288)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 7181492323) (lf 1071931485487562760) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513899808129212) (lf 127554355527716) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3162395) (lf 891820484265033796) (lf 13221666949)) (node (lf 128655344124066) (lf 1135030264486920288) (lf 128655344124066) (lf 128655344124066)) (node (lf 1941709) (lf 9371954912317672259668) (lf 1941709) (lf 1941709)) (node (lf 136904835899593) (lf 1152998479011446796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 1466519) (lf 7822320294045380313118) (lf 1466519) (lf 1466519)) (node (lf 52232775721031) (lf 12616958003) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941737) (lf 999877188910776334) (lf 1941737) (lf 1941737))) (node (node (lf 10403094669) (lf 3539327) (lf 10403094669) (lf 10403094669)) (node (lf 12953559213) (lf 9371954888128416448552) (lf 12953559213) (lf 12953559213)) (node (lf 139103322218709) (lf 666607517547266056) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 8781650059574266019860) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528894341157) (lf 900827139535339566) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 64328745918533) (lf 8707502790911056789516) (lf 64328745918533) (lf 64328745918533)) (node (lf 2105473) (lf 990882084149723172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 8560289157077627813956) (lf 13356032135)) (node (lf 1433647) (lf 6862945483724127797272) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 9371981940512506298464) (lf 1958095) (lf 1958095)) (node (lf 16846282987) (lf 81373390077966) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283269) (lf 3244383) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825541145) (lf 9150359772062875484200) (lf 3825541145) (lf 3825541145)) (node (lf 66526963769431) (lf 15839158380) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 990895282450497676) (lf 1026927927625547800) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424395685918) (lf 7305649318299359805448) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816699) (lf 140747824168986) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526037914533249156) (lf 1116999922052169780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 8412670166292385923136) (lf 48933166964805) (lf 48933166964805)) (node (lf 134706081079461) (lf 7305604284502109274124) (lf 134706081079461) (lf 134706081079461)) (node (lf 17249067257) (lf 108864805060676) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 17180917848) (lf 1335429)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 8265105225299742343240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076843046387410583718) (lf 122055186694156) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 900812294652502150) (lf 3309885) (lf 1044956066809086040) (lf 900812294652502150)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9395658764) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 8560027918612425900046) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846101) (lf 3309933) (lf 48932092846101) (lf 48932092846101)) (node (lf 16845873339) (lf 8412580081105698816040) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 135804584968280) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 127553281785876) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592719) (lf 878296496611885096) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575613) (lf 8265105209906579554348) (lf 12953575613) (lf 12953575613)) (node (lf 1585337444088922204) (lf 882780299661443080) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224719085) (lf 8707863086577828479002) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 7305793462074738245692) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1117009268907638868) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925315) (lf 9372062992111659581512) (lf 1925315) (lf 1925315)) (node (lf 13282196222757367775272) (lf 891789697939456012) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1006739465) (lf 3227975) (lf 9445804944504986124382) (lf 1006739465)) (node (lf 466967) (lf 8412724187497681911832) (lf 466967) (lf 466967)) (node (lf 117112149942421) (lf 12013699092) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718443) (lf 7305793436785970806798) (lf 17114718443) (lf 17114718443))) (node (node (lf 10404368998033136959498) (lf 3424633) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11658900734477227950124) (lf 9150539916047970631720) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 68725987057749) (lf 8781280757807751200776) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 8707754996888236507156) (lf 974935) (lf 974935))) (node (node (lf 10699552943005363372067) (lf 900827139401121836) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 55531042054213) (lf 8265096203806836424750) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8560289124092278980616) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 7231970443788607258660) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764803079) (lf 3326235) (lf 8707755023276515573828) (lf 4764803079)) (node (lf 59926403915789) (lf 1135032463510175844) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758931085) (lf 9371972926716181774420) (lf 13758931085) (lf 13758931085)) (node (lf 15638012073) (lf 8781641047976964751372) (lf 15638012073) (lf 15638012073))) (node (node (lf 10182981059645083369476) (lf 3490135) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1368215) (lf 9150485867354883948574) (lf 1368215) (lf 1368215)) (node (lf 122609976631495) (lf 13154803780) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007733) (lf 1152999578523074574) (lf 1007733) (lf 1007733))) (node (node (lf 14832328845) (lf 107215269134347) (lf 14832328845) (lf 14832328845)) (node (lf 139100905971885) (lf 9371972902526925963304) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344076) (lf 9445399573259522048008) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315186360) (lf 7231862351899992031258) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274414894044227608580) (lf 1026927929101942830) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848834) (lf 9298185932829023305780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307766132963) (lf 81373255860236) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 8781641061171104284708) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 22541666164743) (lf 3391797) (lf 8781695121958818873412) (lf 22541666164743)) (node (lf 11142328850567594819598) (lf 8264898033328603856920) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 9150621013826612281444) (lf 13893165199) (lf 13893165199)) (node (lf 1941613) (lf 8117234003248553295886) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3375457) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 7896017203845363302440) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882073) (lf 16577839214) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056403) (lf 8781343814799604269076) (lf 2056403) (lf 2056403))) (node (node (lf 34636696870927) (lf 1144021517937393688) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575599) (lf 8412580083304722071596) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 103363220307976) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 8560172040397571784730) (lf 2072701) (lf 2072701))) (node (node (lf 3154452519) (lf 878307492936286266) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964745) (lf 9150548936441364922432) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041039229092) (lf 8707556834106585333772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224751841) (lf 127556503011396) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 120959567364166) (lf 90117)) (node (lf 11342766215) (lf 1026927929907249210) (lf 11342766215) (lf 11342766215)) (node (lf 57730333745161) (lf 9371981922920320254016) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 8117306059743079727116) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 8560280150977884684358) (lf 79791760605869319544422404)) (node (lf 16040452239) (lf 7895981166252251250712) (lf 16040452239) (lf 16040452239)) (node (lf 1843407) (lf 9372081023002843512934) (lf 1843407) (lf 1843407)) (node (lf 68726792429613) (lf 84671925010446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893319) (lf 3457381) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 9297969753449839362088) (lf 16711688377) (lf 16711688377)) (node (lf 48933972287513) (lf 882808885621522483) (lf 48933972287513) (lf 48933972287513)) (node (lf 9224480056518695862450) (lf 738671708655091732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551960982613777367054) (lf 878304192522305566) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 7896107278036934131756) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161194654) (lf 122054918258696) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492541) (lf 8560181047596826542106) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335443) (lf 3326217) (lf 140752253354076) (lf 1335443)) (node (lf 10920940896786378440712) (lf 963880284506996808) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876623) (lf 8412724213885960978504) (lf 876623) (lf 876623)) (node (lf 57731273498697) (lf 7305757406889440149516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 3506497) (lf 1062977062656868440) (lf 1155085)) (node (lf 103916265447589) (lf 8412616101106624823320) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 135799081992204) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 108861181181966) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560971784) (lf 3260783) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 140754065293400) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 846758099712180244) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953313433) (lf 954870334661230632) (lf 12953313433) (lf 12953313433)) (node (lf 17248559289) (lf 9150593961442522431532) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 8560181037701221892104) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 9445804907121590779930) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3326231) (lf 891816086218522684) (lf 10000343173)) (node (lf 15772115117) (lf 1035945575126450262) (lf 15772115117) (lf 15772115117)) (node (lf 7315497029) (lf 9150548947436481200212) (lf 7315497029) (lf 7315497029)) (node (lf 16712016103) (lf 8781541968785162420236) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 1515699) (lf 8486529178191163850776) (lf 1515699) (lf 1515699)) (node (lf 990909030104334484) (lf 135800021516314) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114718383) (lf 8707745986390446866446) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550660251) (lf 3187075) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021045) (lf 9150548923247225389096) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492374438441861196) (lf 8117206978352254140424) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2039929) (lf 1071938082557329428) (lf 2039929) (lf 2039929))) (node (node (lf 1859747) (lf 1035935128222482476) (lf 1859747) (lf 1859747)) (node (lf 97926681115943859833552900) (lf 8412580087702768582708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930162520133) (lf 5682236762817187397644) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358756543) (lf 8117450188125295378468) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 1044942872669519940) (lf 10134560903)) (node (lf 12684992653) (lf 1135043458626453624) (lf 12684992653) (lf 12684992653)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 7315742819) (lf 9445732841830971326476) (lf 7315742819) (lf 7315742819))) (node (node (lf 117110136283283) (lf 3195229) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 6641602578033813061672) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553853078) (lf 2023512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395718072385586) (lf 8781650056275731136526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1548429) (lf 878300893584719896) (lf 1548429) (lf 1548429)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 8117261021547782684680) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 108861986488346) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 9298185936127558189114) (lf 127008023044231) (lf 127008023044231)) (node (lf 134706081112293) (lf 8191020978444014092300) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 12617187388) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 130855172161606) (lf 155655)) (node (lf 11745419399) (lf 1144021520219095098) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 7896161336625625464904) (lf 15638012103) (lf 15638012103)) (node (lf 108203214755541699262988326) (lf 8781388846397831544844) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 92919001325701) (lf 3506487) (lf 8707908146763358076998) (lf 92919001325701)) (node (lf 434227) (lf 9297933715856727310360) (lf 434227) (lf 434227)) (node (lf 123159128408264) (lf 12013600776) (lf 123159128408264) (lf 123159128408264)) (node (lf 13429788191944845393964) (lf 8191048001141289992206) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10671546503) (lf 3539303) (lf 10671546503) (lf 10671546503)) (node (lf 9150449853405299277976) (lf 8412553059507934543912) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66526963769369) (lf 135802840088644) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131093) (lf 8781388850795878055956) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546511) (lf 963877533244899358) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 9150485875051465343020) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 140746616209416) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 1062934181703254042) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3260685) (lf 140752387571806) (lf 1089541)) (node (lf 101716168319113) (lf 1117002671837872200) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679555) (lf 9371954905720602493000) (lf 1679555) (lf 1679555)) (node (lf 57731273269289) (lf 882782498684698636) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3154370575) (lf 3195205) (lf 8707863122861712195676) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 7896161310237346398232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1112518859728715788) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584176538450182222) (lf 127552879132686) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268876937) (lf 3359091) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504365) (lf 8486403086197690269736) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846151899) (lf 76974940848136) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 8191237155624174780436) (lf 16443547829) (lf 16443547829))) (node (node (lf 1843353) (lf 1035935127954047016) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 9150611975841031946284) (lf 581699) (lf 581699)) (node (lf 2105569) (lf 999873890375893000) (lf 2105569) (lf 2105569)) (node (lf 9445872513900345131228) (lf 11006574628) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3473689) (lf 8191345264005464424508) (lf 11074117765)) (node (lf 128654538801314) (lf 1026943873429831776) (lf 128654538801314) (lf 128654538801314)) (node (lf 7315496973) (lf 8486511196778003169364) (lf 7315496973) (lf 7315496973)) (node (lf 16712016101) (lf 1044912086343942156) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 2023609) (lf 7895981169550786134046) (lf 2023609) (lf 2023609)) (node (lf 1098999269653250196) (lf 882803944261713956) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1958125) (lf 8191246159524894654478) (lf 1958125) (lf 1958125))) (node (node (lf 1269901) (lf 3359103) (lf 1269901) (lf 1269901)) (node (lf 106115557138605) (lf 8486511172588747358248) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305051) (lf 81372987424776) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 8781641052375011262484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29140078370853) (lf 878300895061114926) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 7896161325630509187124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971973) (lf 639588118806249484) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099733975230) (lf 8191246171619522560036) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 8191345268403510935620) (lf 11208351879)) (node (lf 130304812884133) (lf 9297870665461944008728) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 9372081014206750490710) (lf 7449731087) (lf 7449731087)) (node (lf 16846266603) (lf 8781713105571002810380) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136316053) (lf 3342685) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 8264916056523206393896) (lf 4362543145) (lf 4362543145)) (node (lf 66526426882133) (lf 16577708126) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007251) (lf 9445804900524521013262) (lf 2007251) (lf 2007251))) (node (node (lf 14832279693) (lf 954870333587488792) (lf 14832279693) (lf 14832279693)) (node (lf 4228341807) (lf 7896017206044386557996) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664186958) (lf 8781343808202534502408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 127553684439066) (lf 16980598971) (lf 16980598971))) (node (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 9150485886046581620800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 9445399575458545303564) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249067261) (lf 129754989428796) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 15570108504) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 9150539933640156676168) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 108861046964236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803497552822404) (lf 3440955) (lf 9445795924111591833670) (lf 900803497552822404)) (node (lf 1532083) (lf 7822257240352062128152) (lf 1532083) (lf 1532083)) (node (lf 14430150867) (lf 1112497968739041288) (lf 14430150867) (lf 14430150867)) (node (lf 16980484331) (lf 7305649321597894688782) (lf 16980484331) (lf 16980484331))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 7822284270745919422504) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103972048106303450790821912) (lf 120952453791795) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389566517) (lf 9932832788) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966841503) (lf 1116999920575774750) (lf 14966841503) (lf 14966841503)) (node (lf 1441222253865320508) (lf 8412670155297269645356) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 70925010313305) (lf 8191201120230085984264) (lf 70925010313305) (lf 70925010313305)) (node (lf 139105067180253) (lf 8781641055673546145818) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 130857722298476) (lf 4630585349)) (node (lf 828755251310133384) (lf 1008922877850550356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794255) (lf 9150620998433449492552) (lf 1794255) (lf 1794255)) (node (lf 66527500509225) (lf 8707745985290935238668) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113261375774854) (lf 3342661) (lf 8707908159957497610334) (lf 113261375774854)) (node (lf 9002857884217955877012) (lf 8412679151501408124952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1044913185855266830) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503584176538181550126) (lf 7231970431693979353102) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 7896161319033439420456) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675162) (lf 8190984947447971807240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 891794095985967124) (lf 991351) (lf 991351))) (node (node (lf 1335331) (lf 878300894926897196) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 9372062976718496792620) (lf 1728707) (lf 1728707)) (node (lf 15504023779) (lf 8191345235418162102280) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 129753378816036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3195163) (lf 8117459212916736180292) (lf 13221798021)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 1679501) (lf 8486529211176512684116) (lf 1679501) (lf 1679501)) (node (lf 136904835899561) (lf 8191345237617185357836) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46732801155093) (lf 3473749) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 7896107270340352737310) (lf 1564839) (lf 1564839)) (node (lf 103367511432038939215151126) (lf 12617932860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 1044913185855569934) (lf 2105581) (lf 2105581))) (node (node (lf 12684845205) (lf 3277185) (lf 12684845205) (lf 12684845205)) (node (lf 139101174472877) (lf 8486529186987256873000) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305045) (lf 8191020976244990836744) (lf 15101305045) (lf 15101305045)) (node (lf 9445854497302812360888) (lf 8707908119275567382548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528894275589) (lf 954870335063883822) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630151028807) (lf 9298122882434240004148) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162274341) (lf 9445372553860781031436) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841401) (lf 999889283538681892) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 8707863109667572662340) (lf 7305658333200028598407)) (node (lf 1360121175480778766) (lf 7084306412609045069848) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1695887) (lf 9298276029010826690656) (lf 1695887) (lf 1695887)) (node (lf 1958123) (lf 7231790287708884205582) (lf 1958123) (lf 1958123))) (node (node (lf 7822230218758660702340) (lf 3277151) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 9371720700947792756776) (lf 8120639529) (lf 8120639529)) (node (lf 53332287348761) (lf 16577822828) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 693635712381304852) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 1035935126880305176) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 7084387488397454164012) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195735) (lf 738665111585325064) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 882790195266093082) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412526040113556504708) (lf 1135006070465912884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 9150539929242110165056) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497435301) (lf 693631314334793740) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249067233) (lf 13154058308) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 122060555403356) (lf 1597573)) (node (lf 10920724715757726105608) (lf 1135014321366990912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 647245) (lf 8412679177889687191624) (lf 647245) (lf 647245)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294652502148) (lf 3350935) (lf 1062970465587003480) (lf 900812294652502148)) (node (lf 33538661720085) (lf 9298023787849274884120) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 12013633548) (lf 14430134419) (lf 14430134419)) (node (lf 16980484301) (lf 8707601871202370748430) (lf 16980484301) (lf 16980484301))) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325083) (lf 8486367057400671240232) (lf 12819325083) (lf 12819325083)) (node (lf 6376104027) (lf 127555362160728) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 129752305074196) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140077751713934) (lf 878297596123529256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 8412679162496524402732) (lf 17248559295) (lf 17248559295)) (node (lf 1585337444088922200) (lf 8117450172732132589576) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 141304224719069) (lf 8781650062872800903194) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3195157) (lf 882808886963765308) (lf 2483200005)) (node (lf 1044936279962452104) (lf 1135023667417153620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925339) (lf 9372081006510169096264) (lf 1925339) (lf 1925339)) (node (lf 13282196222757233557544) (lf 8117459182130410602508) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 18253725708) (lf 3260743) (lf 18253725708) (lf 18253725708)) (node (lf 516135) (lf 8486511163792654336024) (lf 516135) (lf 516135)) (node (lf 134705007206597) (lf 16577101844) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040943791) (lf 882783598196326414) (lf 16040943791) (lf 16040943791))) (node (node (lf 10404369013426501148682) (lf 3449251) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11658900736126696718380) (lf 9371900844932887904296) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 68725987057741) (lf 9445363544462503018504) (lf 68725987057741) (lf 68725987057741)) (node (lf 2040055) (lf 8781541973183208931348) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 954870334929666092) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904130) (lf 9150539919346505515054) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8634112179769926238370) (lf 8707863076682223829000) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634747966) (lf 7305757420083579682852) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 59927477723149) (lf 1144039662764933220) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906611405) (lf 9150621005030519259220) (lf 15906611405) (lf 15906611405)) (node (lf 136904835670185) (lf 9445723834631716569100) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182981059645284720644) (lf 3211609) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 2023591) (lf 9371846796239801221150) (lf 2023591) (lf 2023591)) (node (lf 122609976533143) (lf 16577495108) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 8560280120191559106574) (lf 958563) (lf 958563))) (node (node (lf 14832607387) (lf 878288798956634136) (lf 14832607387) (lf 14832607387)) (node (lf 16980091061) (lf 9150620980841263448104) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 84671522357256) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 738675007189975066) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436579) (lf 1116999921649516590) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 8265006138411358617658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474425541) (lf 7231790286609372577804) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808577) (lf 8781650068370359042084) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2751668233) (lf 3424565) (lf 990900775847395398) (lf 2751668233)) (node (lf 11745419407) (lf 8412471985918548705304) (lf 11745419407) (lf 11745419407)) (node (lf 16040845519) (lf 9298276031209849946212) (lf 16040845519) (lf 16040845519)) (node (lf 68726792478821) (lf 8191020979543525720078) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838725143) (lf 3473761) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 8264952085320225423400) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 17180917811) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 9445426601454356086804) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915343) (lf 878294296917508126) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 9150449846254446313516) (lf 12953575583) (lf 12953575583)) (node (lf 122610245099679) (lf 107761266884616) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889607277) (lf 8707745992987516633114) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6912548903) (lf 900827140340645946) (lf 6912548903) (lf 6912548903)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 8707908163813707907236) (lf 8781343810401557757964) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224751809) (lf 129755526299716) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 122059079008326) (lf 155653)) (node (lf 15503532199) (lf 1035935129162006586) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 9298276011418640646208) (lf 13490512069) (lf 13490512069)) (node (lf 57731273482311) (lf 8191093036038052151308) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 92919001325703) (lf 3408183) (lf 8781641079862801956934) (lf 92919001325703)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679561) (lf 9372081032898448162936) (lf 1679561) (lf 1679561)) (node (lf 13429788191944845590604) (lf 7231817309306648477710) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14429659287) (lf 3539301) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 7822257249148155150376) (lf 12416524441) (lf 12416524441)) (node (lf 66526426865689) (lf 882808889044140092) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007157) (lf 8117306064141126238228) (lf 2007157) (lf 2007157))) (node (node (lf 10671579279) (lf 878307491057238046) (lf 10671579279) (lf 10671579279)) (node (lf 12819226783) (lf 8265042159511796252716) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161129118) (lf 127552476479496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889361469) (lf 8707755000186771390490) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1597587) (lf 3178765) (lf 127558247841886) (lf 1597587)) (node (lf 10920940896786378424328) (lf 1008916280780783688) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 876635) (lf 8486511190180933402696) (lf 876635) (lf 876635)) (node (lf 57731273498665) (lf 8560136003903971360780) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 1071984262045827160) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 9150485864056349065240) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 990890333708189708) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438324327) (lf 9530179598) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893333) (lf 3285391) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 7896107275837910876200) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846135515) (lf 1112518865231642718) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 8781496937186935144468) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100797081) (lf 963877533915988008) (lf 15100797081) (lf 15100797081)) (node (lf 1153027620231151800) (lf 9298167914032467279916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 8707754990291166740488) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527037) (lf 103365099356196) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 8781541995173441486908) (lf 11074084997)) (node (lf 15772016803) (lf 1117010368419266646) (lf 15772016803) (lf 15772016803)) (node (lf 5167947789) (lf 9298122900026426048596) (lf 5167947789) (lf 5167947789)) (node (lf 15638257865) (lf 9445624755439914237964) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812111379) (lf 3244363) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 9298185917435860516888) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364884) (lf 1112518860668239898) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 131407411994799) (lf 9445615749340171108366) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 9298122875837170237480) (lf 12685107373) (lf 12685107373)) (node (lf 12839492372788973043788) (lf 8707502788712033533960) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 70926621024345) (lf 1153002877057957908) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1351717) (lf 1116999921515298860) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 7822320306140008218676) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520101) (lf 78074720927756) (lf 59930162520101) (lf 59930162520101)) (node (lf 140203773386943) (lf 8191237164420267802660) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208302727) (lf 3375401) (lf 1062957271447437380) (lf 11208302727)) (node (lf 15906349229) (lf 1144050657881211000) (lf 15906349229) (lf 15906349229)) (node (lf 5302181903) (lf 9371954913417183887446) (lf 5302181903) (lf 5302181903)) (node (lf 8255283307) (lf 8707908114877520871436) (lf 8255283307) (lf 8255283307))) (node (node (lf 12147957909) (lf 3244381) (lf 12147957909) (lf 12147957909)) (node (lf 3825639465) (lf 7084324435803647606824) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 14765416540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 8707908115977032499214) (lf 2023669) (lf 2023669))) (node (node (lf 1810573) (lf 878304192119652376) (lf 1810573) (lf 1810573)) (node (lf 4362592303) (lf 6862999537914772619308) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701903) (lf 8191047997842755108872) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114833147) (lf 10335485978) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413499013) (lf 900827139937992756) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093634) (lf 7822320312737077985344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307766132933) (lf 8559955859918876213260) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926620958785) (lf 120958896275516) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 3195139) (lf 140750776959046) (lf 286727)) (node (lf 15503581351) (lf 900827140743299136) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 8265096218100487585864) (lf 13490512009) (lf 13490512009)) (node (lf 108203214782563847118569510) (lf 9445471633052583362572) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 110511187370117) (lf 3522871) (lf 8781695123058330501190) (lf 110511187370117)) (node (lf 483379) (lf 7084360455804573614104) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 9127780360) (lf 5839167571) (lf 5839167571)) (node (lf 110016824868412175078228012) (lf 8707556835206096961550) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429708439) (lf 3178857) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 1044942877702815812) (lf 66526426767385) (lf 66526426767385)) (node (lf 8121131061) (lf 103364025614356) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966579351) (lf 1008913529518686238) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702584) (lf 9371846803936382615596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332690051161) (lf 7231970428395444469768) (lf 53332690051161) (lf 53332690051161)) (node (lf 114852675792886373586534460) (lf 1071941381092212762) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3293453) (lf 129757942218856) (lf 872488965)) (node (lf 128105521160357) (lf 1135017070347386952) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794253) (lf 8486529204579442917448) (lf 1794253) (lf 1794253)) (node (lf 66527500738633) (lf 8117450174931155845132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044522893318) (lf 3227973) (lf 8781650099156684619868) (lf 81605370723245044522893318)) (node (lf 9002857885867424759972) (lf 8265096191712208519192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 738668407637180430) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503584176538450182190) (lf 129751902421006) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12416393365) (lf 3391859) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 9150485872852442087464) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070875) (lf 7231754255613330292744) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 8560172037099036901396) (lf 16443416757) (lf 16443416757))) (node (node (lf 1843393) (lf 1116999921246863400) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 9298185928430976794668) (lf 680003) (lf 680003)) (node (lf 6913040483) (lf 1044909887320686600) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513900345131196) (lf 120957285662756) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3490073) (lf 8781641074365243818044) (lf 13221601413)) (node (lf 128655344124076) (lf 1035951072684589152) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679557) (lf 9150593983432754987092) (lf 1679557) (lf 1679557)) (node (lf 15638241481) (lf 1062926485121859596) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161240211) (lf 3162451) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 1112496871106445348) (lf 1761367) (lf 1761367)) (node (lf 1958121) (lf 8560181040999756775438) (lf 1958121) (lf 1958121))) (node (node (lf 1548443) (lf 3383707) (lf 1548443) (lf 1548443)) (node (lf 12953559221) (lf 9150593959243499175976) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 6936642379230459625480) (lf 14832853205) (lf 14832853205)) (node (lf 113643749955258445145505848) (lf 8560289130689348747284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 55528357437477) (lf 878304193596047406) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 8265096207105371308084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971941) (lf 8117206980551277395980) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881518900173848766) (lf 8707755005684329529380) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 8560280149878373056580) (lf 13355835527)) (node (lf 130303739076749) (lf 6346436649659320827928) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 9150612004428334268512) (lf 1695943) (lf 1695943)) (node (lf 1941739) (lf 9445795892225754628108) (lf 1941739) (lf 1941739))) (node (node (lf 12147925125) (lf 3162463) (lf 12147925125) (lf 12147925125)) (node (lf 4362543129) (lf 8412490009113151242280) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603545) (lf 15570722920) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007219) (lf 6051225691885624573972) (lf 2007219) (lf 2007219))) (node (node (lf 14832607381) (lf 963877532842246168) (lf 14832607381) (lf 14832607381)) (node (lf 4228341791) (lf 8264952087519248678956) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 9445426594857286320136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 129752707727386) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412526040113757855906) (lf 1026927929504596020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 9371846814931498893376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 6051225687487578062860) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304359002337) (lf 130854501072956) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 15838576728) (lf 1106053)) (node (lf 57727112241161) (lf 1026927930309902400) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9298113886230101524552) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394310) (lf 9395961868) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 900812293645844612) (lf 3506491) (lf 9445804931310846591046) (lf 900812293645844612)) (node (lf 1466531) (lf 7896044216647034552344) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 1112511162878771208) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639781) (lf 738668410120208398) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 48929945346069) (lf 3244397) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819341499) (lf 7896071247040891846696) (lf 12819341499) (lf 12819341499)) (node (lf 103972048137830297584074776) (lf 120958292295768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564565) (lf 120956211920916) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218076303) (lf 1135014319085289502) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441222253865320504) (lf 9150539918246993887276) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12987084341976450695256) (lf 8560136001704948105224) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067180221) (lf 9445723842328297963546) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 140753327095916) (lf 1409392645)) (node (lf 1044936279962468516) (lf 1026937276360065108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925327) (lf 9371981927318366765128) (lf 1925327) (lf 1925327)) (node (lf 13282196222757368004680) (lf 8781532961585907662860) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 113261375897743) (lf 3162439) (lf 8781695136252470034526) (lf 113261375897743)) (node (lf 516153) (lf 8486466127796380549144) (lf 516153) (lf 516153)) (node (lf 102762974726248130400518164) (lf 1044913186862333966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 110621361574202983892762670) (lf 846754801177296910) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 32437673615379) (lf 3375481) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723839311917) (lf 8265096200508301541416) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 8191246162823429537812) (lf 1040503) (lf 1040503))) (node (node (lf 2617548835) (lf 878304193461829676) (lf 2617548835) (lf 2617548835)) (node (lf 1859779) (lf 9372080991117006307372) (lf 1859779) (lf 1859779)) (node (lf 15369789603) (lf 8781641045777941495816) (lf 15369789603) (lf 15369789603)) (node (lf 9445872510601273245884) (lf 130852890460196) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1105927) (lf 3244315) (lf 8191246189211708604484) (lf 1105927)) (node (lf 33538124849165) (lf 1035953271707844708) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738501) (lf 9150611997831264501844) (lf 14832738501) (lf 14832738501)) (node (lf 16712016073) (lf 8560280119092047478796) (lf 16712016073) (lf 16712016073))) (node (node (lf 10182836929063844724740) (lf 3539285) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564823) (lf 8265042151815214858270) (lf 1564823) (lf 1564823)) (node (lf 103367511405016791359471638) (lf 12617441340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105577) (lf 1062927584633487374) (lf 2105577) (lf 2105577))) (node (node (lf 14832328853) (lf 3309953) (lf 14832328853) (lf 14832328853)) (node (lf 16980123837) (lf 9150611973642008690728) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 8707529810309797806088) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284664) (lf 8781695095570539806740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274378863047984037892) (lf 963877534318641198) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9298167918430513791028) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 5682263784414951669772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841377) (lf 1062939679261392932) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122313) (lf 3506479) (lf 8781650085962545086532) (lf 1122313)) (node (lf 1360147564766552102) (lf 7822176175558769311768) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 1925347) (lf 7305577264003856629774) (lf 1925347) (lf 1925347))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 8264925063722461151272) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882121) (lf 15972810803) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023603) (lf 8559982885914686996500) (lf 2023603) (lf 2023603))) (node (node (lf 17044242358287) (lf 1116999920173121560) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 9297996777246626889772) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862871) (lf 8117306057544056471560) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846119099) (lf 8117450182627737239578) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526040113757855876) (lf 1135014320561684532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 134705543946405) (lf 8191048000041778364428) (lf 134705543946405) (lf 134705543946405)) (node (lf 17249067201) (lf 120959433146436) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 127558113624156) (lf 1204359)) (node (lf 10920940896786378440740) (lf 1144021520621748288) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 745549) (lf 8486466154184659615816) (lf 745549) (lf 745549)) (node (lf 9076870067985174806694) (lf 129751768203276) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3375425) (lf 1071977664975962200) (lf 106507)) (node (lf 93091568025198314593337380) (lf 9371810764144247308312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 9396215820) (lf 14698569875) (lf 14698569875)) (node (lf 16980484269) (lf 8781388847497343172622) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330573011789929414664) (lf 3162479) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16845889723) (lf 9150449844055423057960) (lf 16845889723) (lf 16845889723)) (node (lf 6241869851) (lf 135805256138840) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 130851816718356) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302681) (lf 878300894658461736) (lf 1302681) (lf 1302681)) (node (lf 12953559225) (lf 9150548925446248644652) (lf 12953559225) (lf 12953559225)) (node (lf 1585337444088905816) (lf 891787498916200456) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 141304224719037) (lf 9445732849527552720922) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 8117450201319434911804) (lf 4630683653)) (node (lf 11745468579) (lf 1144030866671910996) (lf 11745468579) (lf 11745468579)) (node (lf 1053962173398220994) (lf 8265105231896812109908) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 15638257893) (lf 8191246158425383026700) (lf 15638257893) (lf 15638257893))) (node (node (lf 18253725704) (lf 3293511) (lf 18253725704) (lf 18253725704)) (node (lf 516119) (lf 9150593950447406153752) (lf 516119) (lf 516119)) (node (lf 121510330671253) (lf 98416223518740) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718439) (lf 8117450176030667472910) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404369013426299748362) (lf 3473785) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115557187765) (lf 8265105207707556298792) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121531399715726983244) (lf 78074452492296) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2089207) (lf 990873288056700948) (lf 2089207) (lf 2089207))) (node (node (lf 1351843) (lf 963877534184423468) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 8264979113515059462196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 8781650052977196253192) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634616894) (lf 8781496945983028166692) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 9445624786226239815748) (lf 4764917767)) (node (lf 12684992677) (lf 1117019164512288870) (lf 12684992677) (lf 12684992677)) (node (lf 15906480269) (lf 9372062998708729348180) (lf 15906480269) (lf 15906480269)) (node (lf 9150634525732254580904) (lf 8560289126291302236172) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516071190675) (lf 3227993) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023575) (lf 7896161313535881281566) (lf 2023575) (lf 2023575)) (node (lf 1108007568553951430) (lf 13289021510) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958547) (lf 8781641049076476379150) (lf 958547) (lf 958547))) (node (node (lf 1220749) (lf 878294296514854936) (lf 1220749) (lf 1220749)) (node (lf 16980091053) (lf 9371981909726180720680) (lf 16980091053) (lf 16980091053)) (node (lf 69825498701915) (lf 6936669400828223897608) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849851) (lf 8707601877799440515098) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 7822320309438543102010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681093) (lf 7305577262904345001996) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023611969) (lf 9445732855025110859812) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4899151881) (lf 3473717) (lf 1044943972181147718) (lf 4899151881)) (node (lf 16040452263) (lf 9297915701458217795608) (lf 16040452263) (lf 16040452263)) (node (lf 14966972559) (lf 9372063007504822370404) (lf 14966972559) (lf 14966972559)) (node (lf 59930565189677) (lf 8559955861018387841038) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 84023517438318590189256710) (lf 3490145) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622837) (lf 8412526037910170271784) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 17181335680) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431771) (lf 878296495940796446) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 140202699579551) (lf 108860778528776) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 8781532969282489057306) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6912598055) (lf 954870335869190202) (lf 6912598055) (lf 6912598055)) (node (lf 57730333745221) (lf 9298167925027583557696) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003056068993060733092) (lf 90169349013516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249050849) (lf 130855037943876) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 548869) (lf 17248821441) (lf 127556637229126) (lf 548869)) (node (lf 11745419427) (lf 1116999922454822970) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147973) (lf 9372062987713613070400) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 8560027917512914272268) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 110511187370119) (lf 3424567) (lf 8560289158177139441734) (lf 110511187370119)) (node (lf 131404458745999) (lf 8412490000317058220056) (lf 131404458745999) (lf 131404458745999)) (node (lf 1843405) (lf 135805524607027) (lf 1843405) (lf 1843405)) (node (lf 13429788191944845590572) (lf 7305604285601620901902) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546515) (lf 3359079) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 7896044225443127574568) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 135802303217724) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 8191093040436098662420) (lf 8389599349) (lf 8389599349))) (node (node (lf 12819095707) (lf 900827138461597726) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 8412616112101741101100) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918370892693662) (lf 129751499767816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68726792364093) (lf 999883785980543002) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597603) (lf 3195149) (lf 129757271130206) (lf 1597603)) (node (lf 92919941079177) (lf 1026930679290298440) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855844362) (lf 9150593976835685220424) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66527500755017) (lf 8781496932788888633356) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112161729912964) (lf 3547567) (lf 1153049056546455640) (lf 112161729912964)) (node (lf 103915996881045) (lf 9298059816646293913624) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 1062926485121556492) (lf 51133264076869) (lf 51133264076869)) (node (lf 61030076833839) (lf 120955809267726) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84122774184073) (lf 3309935) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026797) (lf 8265042157312772997160) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853147) (lf 5460866824533992112136) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 7305793440084505690132) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075615) (lf 1008913530189774888) (lf 15101075615) (lf 15101075615)) (node (lf 1597507) (lf 9371954890327439704108) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 9445624753240890982408) (lf 1843421) (lf 1843421)) (node (lf 139104664395965) (lf 107763145932836) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221568645) (lf 3408153) (lf 990895278289256508) (lf 13221568645)) (node (lf 15772115119) (lf 1135024766928781398) (lf 15772115119) (lf 15772115119)) (node (lf 7315628109) (lf 9371909876321398472788) (lf 7315628109) (lf 7315628109)) (node (lf 15638257833) (lf 990868890010189836) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 9150620972045170425880) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 12013830180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203773452463) (lf 891790797451083790) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021037) (lf 9371909852132142661672) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441812044) (lf 9445372551661757775880) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 113643749955258445950943288) (lf 8560280123490093989908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139809902627) (lf 1135014320024813612) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412670172896167502018) (lf 7896107282434980642868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531981545509) (lf 7231763265011608305676) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881521099734106334) (lf 8707745998485074772004) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3408169) (lf 1071964470836396100) (lf 13355786375)) (node (lf 15906218125) (lf 1144052852273938499) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 9150621006130030886998) (lf 7449862223) (lf 7449862223)) (node (lf 16040960235) (lf 8781695091172493295628) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 3277149) (lf 14295441557) (lf 14295441557)) (node (lf 3825639449) (lf 7822194198753371848744) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 16577691740) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 8781713106670514438158) (lf 2056437) (lf 2056437))) (node (node (lf 1810621) (lf 878307490654584856) (lf 1810621) (lf 1810621)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 8559982879317617229832) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599019) (lf 120956614574106) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 7896107289032050409536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132901) (lf 8707529812508821061644) (lf 130307766132901) (lf 130307766132901)) (node (lf 14167680482238421467232) (lf 122058407919676) (lf 14167680482238421467232) (lf 14167680482238421467232))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 14764703832) (lf 286739)) (node (lf 15503515783) (lf 954870336271843392) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 8412670170690432434248) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777095) (lf 103363488743436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 110512261243017) (lf 3359035) (lf 9445777909713082318918) (lf 110512261243017)) (node (lf 417827) (lf 8264952076524132401176) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 16577003528) (lf 6107619411) (lf 6107619411)) (node (lf 13429788191944442740780) (lf 90169483231246) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14429642887) (lf 3309929) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232283) (lf 9297996775047603634216) (lf 67624059232283) (lf 67624059232283)) (node (lf 103972048137830297584173128) (lf 108863664357446) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8389566565) (lf 107762072190996) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095695) (lf 1026927928028200990) (lf 12819095695) (lf 12819095695)) (node (lf 11806492703664705601592) (lf 7896161321232462676012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 70925010329693) (lf 7305757404690416893960) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 1153006175592841242) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 130857453863016) (lf 1409359877)) (node (lf 128104447385737) (lf 1144024269602144328) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925325) (lf 9150611991234194735176) (lf 1925325) (lf 1925325)) (node (lf 66527500738601) (lf 8191237151226128269324) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938911367) (lf 3260741) (lf 8781695135152958406748) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 9150539907251877609496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 738668412200583182) (lf 51132995510293) (lf 51132995510293)) (node (lf 13503516619794991923246) (lf 130851414065166) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416393353) (lf 3424627) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 9298059825442386935848) (lf 68723570860077) (lf 68723570860077)) (node (lf 14698569883) (lf 7305541231908302716936) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 8707745989688981749780) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075609) (lf 1135014319756378152) (lf 15101075609) (lf 15101075609)) (node (lf 1614019) (lf 9371972904725949218860) (lf 1614019) (lf 1614019)) (node (lf 6778806307) (lf 1062924286098604040) (lf 6778806307) (lf 6778806307)) (node (lf 9445872513900345000124) (lf 122056797306916) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3522841) (lf 8781695117560772362300) (lf 11074183301)) (node (lf 128655344107682) (lf 1117015865977405536) (lf 128655344107682) (lf 128655344107682)) (node (lf 1810637) (lf 9298167936022699835476) (lf 1810637) (lf 1810637)) (node (lf 15638241449) (lf 1071933684510818316) (lf 15638241449) (lf 15638241449))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466535) (lf 9371720695450234617886) (lf 1466535) (lf 1466535)) (node (lf 48934106587207) (lf 1112497970618089508) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105583) (lf 8707754993589701623822) (lf 2105583) (lf 2105583))) (node (node (lf 1810587) (lf 3441023) (lf 1810587) (lf 1810587)) (node (lf 139101174472885) (lf 9298167911833444024360) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980353243) (lf 7305577260705321746440) (lf 16980353243) (lf 16980353243)) (node (lf 141303956283577) (lf 8707863083279293595668) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 55528894308389) (lf 878307492130979886) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172895966150788) (lf 9298113875234985246772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 8190993956846249820172) (lf 57731139018789) (lf 57731139018789)) (node (lf 9408965512754617893054) (lf 8781541981979301953572) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355901063) (lf 3359023) (lf 8707854102468317904964) (lf 13355901063)) (node (lf 1062952877763625100) (lf 6641584554839210524696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827023) (lf 9298185957018279116896) (lf 1827023) (lf 1827023)) (node (lf 16040943843) (lf 9445804899425009385484) (lf 16040943843) (lf 16040943843))) (node (node (lf 14295670933) (lf 3211615) (lf 14295670933) (lf 14295670933)) (node (lf 8120705081) (lf 8486276985408123666472) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348809) (lf 16577790056) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 84672327663636) (lf 2056439) (lf 2056439))) (node (node (lf 14832607373) (lf 1008913529116033048) (lf 14832607373) (lf 14832607373)) (node (lf 8523341883) (lf 8412526040109193527340) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664121374) (lf 90169080578056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 130852219371546) (lf 17114816731) (lf 17114816731))) (node (node (lf 8412490009117514285188) (lf 1035935128759353396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 134706081079493) (lf 84671790792716) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002305) (lf 140750105870396) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 15972810840) (lf 1204357)) (node (lf 57727112224777) (lf 1035935129564659776) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 9371900862525073948744) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266394278) (lf 120955675049996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793297612932) (lf 3522875) (lf 999920069864292440) (lf 7379454317793297612932)) (node (lf 1466515) (lf 7822284261949826400280) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 1071955126732570632) (lf 14295916691) (lf 14295916691)) (node (lf 16980484325) (lf 8191093037137563779086) (lf 16980484325) (lf 16980484325))) (node (node (lf 48929945329673) (lf 3260781) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107355) (lf 8265006128515753967656) (lf 12685107355) (lf 12685107355)) (node (lf 103972048137830297449857048) (lf 135804450734168) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564533) (lf 122055723565076) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 1144021518340046878) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441222253865304120) (lf 9298113870836938735660) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1585320401457348696) (lf 8781496930589865377800) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067049149) (lf 8560289133987883630618) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 140753461313646) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1035944475614822484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1794243) (lf 9298276015816687157320) (lf 1794243) (lf 1794243)) (node (lf 13282128667113555558440) (lf 9445615748240659480588) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927837191354310790) (lf 3211591) (lf 8781713150650979549278) (lf 927837191354310790)) (node (lf 466983) (lf 9150548914451132366872) (lf 466983) (lf 466983)) (node (lf 121510330785989) (lf 1062947927880466446) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040943847) (lf 8781496933888400261134) (lf 16040943847) (lf 16040943847))) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 8412670153098246389800) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605909) (lf 8707493781512778776584) (lf 68725718605909) (lf 68725718605909)) (node (lf 974951) (lf 8560181044298291658772) (lf 974951) (lf 974951))) (node (node (lf 6644080675) (lf 878307491996762156) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 9445723832432693313544) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 140748495257636) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3277083) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 59927477723173) (lf 1117018065000661092) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480325) (lf 9298185950421209350228) (lf 15906480325) (lf 15906480325)) (node (lf 16712016041) (lf 8707854071681992327180) (lf 16712016041) (lf 16712016041))) (node (node (lf 10182981044251920580612) (lf 3359063) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2023615) (lf 8486403080700132130846) (lf 2023615) (lf 2023615)) (node (lf 103367511432038939215052822) (lf 16577429564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753462198504) (lf 1071934784022446094) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12684845197) (lf 107214463729675) (lf 12684845197) (lf 12684845197)) (node (lf 12685058221) (lf 9298185926231953539112) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 8781316786604770230280) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933496) (lf 90170288537626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56629748359175) (lf 8486529193584326639668) (lf 56629748359175) (lf 56629748359175)) (node (lf 107598678058756990325784612) (lf 6051198665889813790732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841345) (lf 8707854084876131860516) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2751537159) (lf 3375413) (lf 8707908145663846449220) (lf 2751537159)) (node (lf 1360147564766552078) (lf 7895963151853741735960) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 16040714439) (lf 9372081019704308629600) (lf 16040714439) (lf 16040714439)) (node (lf 2056427) (lf 666610816082149390) (lf 2056427) (lf 2056427))) (node (node (lf 2080579607) (lf 3342687) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 7084360464600666636328) (lf 12953526453) (lf 12953526453)) (node (lf 48934106505241) (lf 15973376110) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056419) (lf 8707556838504631844884) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915351) (lf 1135014318682636312) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575611) (lf 8265006130714777223212) (lf 12953575611) (lf 12953575611)) (node (lf 123710025162911) (lf 8191093033839028895752) (lf 123710025162911) (lf 123710025162911)) (node (lf 9372081034554964132026) (lf 8191237158922709663770) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8486466149786613104704) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041039229124) (lf 8559982881516640485388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249050873) (lf 122058944790596) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 129757136912476) (lf 1335431)) (node (lf 10920940888539839889416) (lf 954873077803057163) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 876621) (lf 9150548940839411433544) (lf 876621) (lf 876621)) (node (lf 1908841) (lf 130851279847436) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3408193) (lf 1153042459476590680) (lf 122891)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 16577036300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127590573) (lf 103363622961166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 3211631) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845856923) (lf 9298023796645367906344) (lf 16845856923) (lf 16845856923)) (node (lf 6376087579) (lf 135805524607064) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 140747421515796) (lf 16712114389) (lf 16712114389))) (node (node (lf 1581215) (lf 878307491728326696) (lf 1581215) (lf 1581215)) (node (lf 141300197728441) (lf 9371909854331165917228) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321437) (lf 8117459179931387346952) (lf 15101321437) (lf 15101321437)) (node (lf 141304224653533) (lf 8707908122574102265882) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 8560172059089269456956) (lf 4630814725)) (node (lf 12550791341) (lf 1008923977362178134) (lf 12550791341) (lf 12550791341)) (node (lf 1679437) (lf 8412679184486756958292) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 8560181039900245147660) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 18253709320) (lf 3342663) (lf 18253709320) (lf 18253709320)) (node (lf 319511) (lf 9298167903037351002136) (lf 319511) (lf 319511)) (node (lf 134704470204565) (lf 135799618863124) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911023) (lf 8191237152325639897102) (lf 16040911023) (lf 16040911023))) (node (node (lf 85232590957989897410068490) (lf 3506553) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 8412679160297501147176) (lf 12953559227) (lf 12953559227)) (node (lf 12839366271999406669900) (lf 6936615357632695353352) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2023655) (lf 1044916484390453268) (lf 2023655) (lf 2023655))) (node (node (lf 15235063971) (lf 1008913530458210348) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430972003) (lf 8707908112678497615880) (lf 59930430972003) (lf 59930430972003)) (node (lf 115457138711701987074490430) (lf 7305793448880598712356) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4765048839) (lf 3457315) (lf 990899676335767620) (lf 4765048839)) (node (lf 11611185293) (lf 1135033563021803622) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 8412724221582542372950) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 8707863078881247084556) (lf 1925227) (lf 1925227))) (node (node (lf 12147925139) (lf 3277145) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361316282518) (lf 8265096195010743402526) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553951382) (lf 16577511494) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958515) (lf 8560289127390813863950) (lf 958515) (lf 958515))) (node (node (lf 1548437) (lf 878296495538143256) (lf 1548437) (lf 1548437)) (node (lf 9298023808194401697964) (lf 9298275998224501112872) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690034719) (lf 7305604282303086018568) (lf 53332690034719) (lf 53332690034719)) (node (lf 8389615707) (lf 103364428267546) (lf 8389615707) (lf 8389615707))) (node (node (lf 95119098552453) (lf 1144021519413788718) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 9371846811632964010042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681061) (lf 666609716570521612) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 107764756545596) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4899282953) (lf 3506485) (lf 1062958370959065158) (lf 4899282953)) (node (lf 12819226767) (lf 9371702677753190219800) (lf 12819226767) (lf 12819226767)) (node (lf 16040714383) (lf 9372081021903331885156) (lf 16040714383) (lf 16040714383)) (node (lf 68726792478765) (lf 8707529813608332689422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893331) (lf 3514795) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8486313014205142695976) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332377) (lf 17180917879) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859763) (lf 7231862348601457147924) (lf 1859763) (lf 1859763))) (node (node (lf 10551960982613777399830) (lf 878297595452440606) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325103) (lf 9371810775139363586092) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194702) (lf 9127526408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889558125) (lf 891797394520850458) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11342766243) (lf 963877535123947578) (lf 11342766243) (lf 11342766243)) (node (lf 48933166948361) (lf 9371954901322555981888) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074083391570215076) (lf 7231862344203410636812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050817) (lf 140750642741316) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p38763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c424991faa45706f40f85229876a19d421e52278cee19d43815225a44610f28d1c7412345488e338866f0e054886128801f016d487e2c98c4ea43b164c29e521b889e169c2455219838609423e2c7c50b09485e022812f0456026a90ac6bb0879484e1da8702a42319cc21e520f84be450a906c1bd03d5482e2c78542a4130a0c903c06121a548160958092a4070ebc20991c8a403097c894482f913620ba8ffc2830165238e4a288e2a3fb19cc1288027087947ee03484e0a3f3005405851f7922e43f42a151f584be07aa8f9c28323e319cc8a151ef8e4a1eb28f6c061016147ae33982508b131d0439e8588a3d310b421491e78e821cf42bf51e5859e1bfc30b51e38066173c10b890f921e0efa8f0c8111161215e4928856a3bf06f413751dd837a09423c8c7910f3a1c0a8edc5cd1f81476612e81bd03dd475e48c88e8a3ab0e6c1d182dea3a710ac8e8c297052a00a28e7d0d70d1547360c88580a3970ec486582df07d20fac0ff84750052126c26f51c980a2115425e83c8a1ef116c87b51c78316063c16f51c583f642ea8e1c44b006a029486b8688923323d448c458780a60f322c1c5870866160a360c4350876160235cc6c10d7210f28e0c10909bd457e39e838322bd1f2e39e87caa37f0d1c3b587aca37b0a4407282fb055d46ee0b3815f098946e616482c50335232e46584268eab1cec3aa511b8e76446a8c1c73b230546de05c8d80a36b02e46c351838caa448a3acc73b0eb1252e8c1894a9227251448950ed8e7643b28d9d161053d46c618490eca35b195c8d651af929a252a8d6c73b060e1d4a8d5c51f02f604e2455c945115546a645a8910a34f04e48d2d0d91049446e32d911aa347124c27051a18172362a8cfc82f113622ca452c8a5114e252243dc93b10f54676069829e911f2534447516d8c9e45b28cdc6472333081430c51578e760c1c8ab51978e7a15d43e582d509c9465639d86530ea5464e39186970f5545c639982e922e1464639d83070e36195c3a9518f8cae24aa8b9c72322e5463632781f2a3170bfc1be83a491af08d41198659012522068c188d6902f205c440429f85160a7a8c4c73d0eca1f1a468c94711a1461e03f9178a30b0a441a782f70e4e0aba8c1c94d126945e6179873322f121ae494886aa3031a743d8517f914224e649d8938a2fb048440a893e85670a44159517b8eca1eb28bcc2230e9645de4358929127945d614882f7055d45ce34b87aca2e31d2c14e916f90f224da8b6c7230d2e17dc37b87aaa2d71c9c3d75169902e2292424c93b1091459e03d812092571cec39082fd0ea5206640c892b0dc5459643c88469a93034c0e78d48a2c716cc30c5161913e21e64a38878a2bf1dc43e548839032220c160515d914221a649d8868920f2534483515b841a1afc30d5159909224ec45051578e361d4a8aac6fb05bd454e1788223024221ac494884a909b1cac1584815902a21328a8c76b0f55453e149873d0ee21c0a156c29105590ac614882b0a29b3fec3c08ff4a2971d84188c28d062145264a688d6a28f1d943e451458cda450e0de824aa28344f406b513f860a44fa544ca8909fa2a0289fc105026144f6457883f924a20fa3dac493098d0aae14882aa8f631ed437387b095ef0bbc1748af6a2771d04082849309bd44e639d871d155d44de39187b3226b1bdc2fc512f8e7644ba899c7250f6544c61b2839521c30b04870889ca2231cec88845b98e7e08242dc86168c031b9c37c84c48bf717ec37486009cf3129c2558e78a1bf109c05290df118144be183871f0ead44b65cd84f1174144ae39485f6a253012c86a490f916218dc408c811121d09b6136845d0096029a893c915115b24cc456512585a60e9226bc73909ad448e1818758a24322ac4a288daa18f01348634871858221c449d888687d30ec41f4511f8e76446a88ec04d08b2029a88dc3070eb1445e88b82d50f99132e17f83050361130e26186eb0995446637386f9098121ce4948872a22f1cf426f86f90f8d08ee102861a846f08dc163823a955f0c1c3ab4aad955a2abc55b84e71579445607584c6a2270c243ac511186121d5a59cd11116862d342738b38a223444459e84eb1669444627884fd16652ab65558ab109d62ab2555c4f109fa2aaa887c5a30b0d443610685b30c2d442e38e8750a21304342be838909be1be43e55107816202cc04a8093021a0e1418290caa20b0efc407c8ad101e245434451038752110c2e58033077d440622185cb0d1143fe41590fd924a239a87dc3a90886174c01f83bea1f3125438150f78cda10f287ac8b110c723d443150f38c7a17e43658616a1e314b421e50ef8f0e1a32876c71b0ea943ae00c90e984ce4352873c185016143964a3892c916b250c45a50e3803e006404a4877858221dc870c94d1105437e4a18824a1bb08bc04a47ed87121d943f64831928620c286dc12905bd43664a18850a1af246447a882ca1ab114c0534861905224cc43050d388e602ca868c42f086a122a867c2b9057a0e4247ec8ff11f943361b1828d064e0c42269c48d09a51fb639e85790fda1f2a865c73f040a0b7a864c3830ee20c82863c459079543161b383948d8f1cf436390c3841a1872860c2050c2d42fe171828b03a20cc414e50bd820a137a633c7370e72319a85dc5ad0c112a4617182ed1521) (ReplayFast.packedGroup 6 0x17cc1e752db87061dc43e752d98b66185a96bc0b100d20b7a96ac3ed25a7124c26f52d18082029a967c857084d4b3628e813ca1b704bc86d52998a364a62965c3db25934b1c1de52c58b9e0fcc96252c7916a22a2962c3bf0c0e22a445a83dca587164c3a28c4ca58309c48a252bf86fe492295ec56d11e622ea95dc639039a18d295cc8b510354ade1f783e8a5474a8c955527d807a49f295ac497019d4ace20492b180ce024a957c77506414ab616f8107021600a2955c0c502714aa63bc868ca54f111c3c0868ea54b12bc01e84470cfe19f42a288e723bd4a8e42891dea5430074049529f8c1e0f9294ec8a92537147442f52998b1a14fa878c47b21e14a5e1e492958e5217e2949c03b03b203642de84a1079d4a460338028a51f0c34127528d9026232a945c8c711c94a261fa83bca4fb1a2489391de91371ef444d894ea4a30e44448c891113d493628d88caa497129c1de413b8a3a04ea4a8c4b90e05225e44b8950a44300d4052521580a20f3a8fac4250a85478e2f085f50e05477e25783c2a38b249c35751c38a3a46ae062813ca34f181c1ee51718d5e445e49388bca22b04ac928510f88aa014425e83ce825b147c4974125824a04b416f51078ce647ac8ef824ca1e7183c1f450bb88f201b40584aab80ce0ec493e4955861a254e23f9220929b012c8fa494788fe492a2c4c47d0b11243e1d4890e928b018488349438dde493249dc40123c524ce04e91c2926316cc879492f806a469a496c47f242924a638691708f8b11ec3e24925814246aa48ec7372389240e3969114920311bc88748ff8e7a445a460c50b1555229e39b90ba8c171cdc305460d8e6e1832304c7370c110ef61d483bc87830ea41e043c387520f0a1ddc3a907750efe1d483be86270a3418944d38e72134a3a4c7330e911d36399874c8e8f1ccc3a3474b8e661d2a26ac73909a91ef639a87bc8f7f1cd43df47bb8e6a1eea1efc3ab07bd04fe050813e827b028409e413b814204ea1ecc3ab07b10f761d583dc8273028409c429d85160a72150c28b054102b604f80ac87b70eac1ed40a5813a029244bc8a7112d21b6453886c909f229c427489b92762302406c93b101903f644d80fc9027226c409485991362162420c89b108122264a288888027251400948d991fe236241bc8ff106d06e649481b891eb24a44814835925220d2476c9471259237e4a389009123251c448486f929a21ba46ec8f512a9226647a8898919b24944a948c9924a237a463c93311b922e649988b88923250c248485f9286217a405c943101523164a1891c9187250c47646e392621b8a460c92f0dc512464668490884f231c213488b918a109a444c8c3084d221e464842690bf230421342c191160b02421c8890581203644382c08373217c0dc40fd908603f2009c80d0025204e40980129017202c0095287875210042e58033220b110c882527f808e0f2a8d8c73b2361460e4029182a3331cfc8cc519b8e7e466a8e0c49b2381451e39e9146a32b0c1c8ca4587875e161a8adc73f22b5458e39f9162a3171fd48c54af785e62bda884c73d2211442e39d910aa2471cec8914aaf8e762aba886c73f221908ee39f823aa207100488143ed87620fb21f2c3b107c91f1e39e87c695230bbc54847cf8e7a1f3a3e4c73d0f91127e1d9849e8eaf1cec3ab47538e761d4a3a8c73b0ea10f261d783c88f9b1cf43e640cf852e033a157c291055d186639f8618a1871cfc861461d8e7e187230ac73f0c2942fe38b90bea1831cfc86046178e7e185a30dc73f0c350fae1d883ea87cf0ec41f345bb876a16ea1e3c3af078d0f3e1d783ce879b0ebc1e643cb875e0f2a85ec741217913763a084dc89cb1d0427244df8e82137a271c74109c547961d7927e850b11fc14246f58dea47928e4c3af23914a1623991eca3231fdc8c8514584c2451289cc6532271319e3998c66a18f0ebc8635283924623ce49288f2a34f027406291a701494a06455881ca4ff014c22a84bb0bea0f3a935c52524d549f6022927b837a00a293cc4d1084e0f6c4618945116d249e47a8926a39b176c2f487028d631ee435845a188fa14842d091cca4ef071c06a5275809e07ba939c06300ca0b7a938c6610d61439630386349047226c411409b8e8a309a04cc099002a026a442c7870a8507d616086e321ca22120f6c1f5003207b2142c06b050a02ca937c7230f6549b624a8532a4d7148c381526984620b7a446c2c1114e2232429c94510a5486633a9218a4cf0ebc22683c8904f2514413526583c208da931c3b3087949861d780530795410681e87812081497e293843ca1930a4c864525d942628743ec8a1891cf239c49288aea4b71dbc3e552598f0e1a2a92bcb5f169e1f645b1525584fe0b7a929c06124a3010c048432185260e04190524f848e10f2889c73b2225493637b86710c321b22925c0b50d86161290ac0b1016a008490a524985260c82923c2830ce6092a922c6770e05490e12f9241837a093a91fc583247b14a4270c74109c148ee2498702925b24b43715239803e07ba91bc147003a02c2910c2830ce6488242ec8ff10b948a69148702a46711549195235903a20ee4a2883aa4670ebc2ac84bb096e4892918c57f245f1d0408684e0a45b0e940d8483d926620f28fdc035007a38a2428c851128622a22c4c5890b02)) (q (ReplayFast.packedGroup 6 0x874a2ad1770e95514e0de81f2a8a348ac137544fa7160a82a26c62f22f1512e2d681f4a89301b423c83e6a53f11dc94f5447820a1382999c0152665511622a83cea8874ccc04854418cb208daa1fc455008e0f3a9f9c46527e550f68e39284a8770164405543988aa0f1aa1bc4d107e2302aa1ac473016150ce79485cf1e7d50c6282870b0e9150be2bc8e9987121f32748d42f1d223a642e58e9aa85f50bc2e785d31dc950be76185cd1d814dc6270937109bd501e26f8aaca34b10dc03291a50052011c2fd51a5837610dc022806500512e5e8f18b7580a60f3a5b9c0c5006a04f48d280a496e32a9470e4b6996e22e5c3898b6896e31c643888b7096cf501c7094b6596ca2df45b8832516e92d965b28b73065a2d9a5b2c32906662d92703c1010335332610b8cc895b303ac7034ad59d9a05ec7c14ad395aa2b642788ad28d1f0f5483e4103a1921b2207fc10301fe00a2343c687083e1a3aa16c6bf07d150ae07d9130a85309f414082dea84f17dc13085fca84b174c2e68e30a84712ac7a950f5a33e02920ecd0f503b150860848028a82730b49db81b0983713442e68c1a92770ea449d4e078e5a0ac255ed4131c1d2ade12d82591f492a967f582551f652a8670385d31cc92a7e55b8a9f157a2a842788aa4957b13e42798c26953f2adc60c8a9f0a16307a55bcabd28422ac42838ab6a84314342848c62957b13bc27a84f71579507e40b86e2a83b1584269541b83f244c2a0cc05b08ca02b29aec70d26b9252640b8948a82f016c02b8d7ca82b0064127541384ae37f2a08c06f07d1503e6708ced07ee3372a06c29b178d502e2e585cd19952ab655688c12813502427984ed1899502662184ff18c5230628288c109f230f2a03ce1909a23852a02c51d0271500e87f853ea803016c1ee53ff870a0e1c2c2410b8216040404953fd8ed630b29fdc47309154fe63dc856ea7ef230c45451cf8896473c05253f589a24fce02d83daa7e314b40c48580a7df470c06c832d0a894fb63c38544a7d7147495553e98cda093a9f3c26722394f962549298a7c7239c2a253e1881a122a475c85911d54f7e41280a4a7bb0ef4473853ea7b706148f653d988e6439a9ebc2c702614f560c29284a7a719fc42f53d180b20f6a9e7c03307fe4ba28aec2eb22b94f3628e9386a79707ec3128220a79307ac0f7864b12554f1e32d8aaea78b1afc9e1c20d0c2d081e01491d1040e0b7a8aec22322ba0e523b4c0f702411d9e3b3876908794f061b987baa77f188445353bd802a007c0f94287850e063c05a50f3881e019c87953bb875e115421e43cda27244bc1e653b98e1a1d2a9dbc37724914bae03692eaa76b1c44176833323394ece3f583870d86451a9d8c7270ed64924162837f228a0ab29d7c7d7275b0da41c853ab89d6134a9d4c44d24fd46f61ad91bca74f13f43a453a581a6047a616c14306412cae6168b2d165618845944c2da74a18bc3148c2ca74b30cc3128c2ea7470d9c9d0c7e105de1d249cfd17f07214e76236840b078e0f2431e801507d1482e28d920aa737148423d843ca6ef0eac9bb53998c0e4e5e31b881111794e563b5824ea7270e243e753918ef215629c7c85f12221a2a9c6c4350d8215fc1c487c8a71721ac43e4867843a219c2ea53758a424dd2433c8df10cd254625f8950a713147429f5387884e4e1687e853ca7070f6c9a884f301ad4e0623e819101614dfe94c851b26a54df602985ed079d4dee13880b4a6f3045c06b5377a34e19849b1537588fa16029b9c51d111148961d89224a6e311d41f45105875244129b0c67321e14bfe3959360a38b19cc97f4887a38a221a9b7c76b24914db687a81d4832f065c058536b803e092a9b4c52b0cee10f29b3c919110d4d9601f85d307854d8e45c888aa6c3079c1565319882a4c629afc4cd07cd489623b9224928b11e40338944a6bb0ba43a351058b9644129adc44307794d6646188e0a6af1dc41c187c8a5c300f49705355919222ea9a9d0fd084d4bb642992eca6a313ec27383daa69f22e442a534d905e02929a5c10d09c544861de91210a2149a61149268a6931c8c2fc534788ce217a4a2c3e7128a0fa29a2c2fb055d4c3698680a4a68721044755341837a09840f7525584f6495299fc19703320b7a99ec49b09c14cee2908558a673136424f533783b600a299ac51f027149de93b880a8a5f014c21685310a5e478c1e751a788c6469a469c8f511a54cce00f81f0a663220c4328222a65f01c416f532d8cc21a22995c66721e14ca60e185baa64f092c1278201264b0dfc14450f388ee43ca991c58f0a794c862f290c6a63f20fc415531d907a215297cc72125f14c6e0bd892ea633115c2f2927ea62f134498753158c0e3072989c19108fa47b2988c4d125324c14987c4630c0e0f62986d19f077d4c2e39582b2a6130314492530783d607bc2f882aea60b22e4472530389a20f6a980d26b0e0619ac21e52ff8506094297ec88911dd4bee37e84dea58b118c96252f788ae4bda97cc2fd0ea94bde2f99260a4eb49d415752f5899a0f6a979c5250a4e4922978c52f0e05498e3d1879324d6498c38152ef88ba010413380a6a5c3110497052ed91de15b2975c47901654ba625583bca5cf0fcc97152e588fe47fa959c04725654b8e2e783bea5c312bc1de52df85f21cb415752dd80a6) (q (ReplayFast.packedGroup 6 0x5272ad7c8b5234d56b601480c724a9049e09380c70221527612e949cab5709748f955a98cc2203aad3c02303d5514e12e9452ab4b0e1c1bc8808ab1b11e4ac6523788fa065491b55a3a38200a29c7c661271d568600780d8ab3f1edc2c2559d92321a32ac0c0a12b01566e14192eaab3301840368418a66f07a499b559785220a540f95595a186102c30b5593888a00e4ac79591a1fe02920cbc069032d563e28e8542ab1b1cfc3a0806d07d9562e2559589814a467c1de4d658a3a146c6b25587a5c221449f552538256494aac2d2e1233e5592ac1c73f07d94c0622d9300a7a3118c9e855818a3e217aabfc0592abd31a63dc84d118d155f60de92bea5e308ac04845318a624bc2abdc06124094afe12792bf049555e60f993b10d41514e02782a728a555de87e920aaaeb1d1428b557388fa064405a51718c0e45c2ab8c01b004e07aaab7c7b9186955b639582acaad71b9c37b85fca5af471c96b55698e82043416f556782860d7a358c4670d61551e1f983beaa7b0a9c0f6536d807e4db2a92c4632a4922963eb88a4a923096ca48541b85d6506a951c03d254549f6223927c8b1342ec2c455078fc2541aa41c46129054c6e28f931aa7471c1c9d152c5807e4b12952c425254924c639f8930a9a7110caa35487888254f28b7c2e922dd50762d294d2a7eb11949fa53a78066521a9cec4e72839230608988c0a5cf11349ce44918e164e9a147c03f25cd06e614781b8875b0eb424851df807a477a494c28b125155161309544aa030ba4a8041bb808a06eaa77c36929dd50062329400a9d30dbca7453e188da4f82a45c625291552563869494a8f30974a3c536588864d929d8c34327614ee617493b8850f11fc14355658892488248ec6251239203e221880f077d45d61a69174a9ff0d3ca7f54858cda52123fcc7f92361518e0269462a8b31164a2c53298cea4ca256cc2fb15b146f639391bcaac704148d151c18e8247028cac71d23290aa638182a903e549d693a81ecaac30ec421e555f87e6469aa94c527076254a2aaec3790511556e1178098aab3146c2b655578b1e4fe2aaac4a707e251f2aa9c72b0bed55461fb8745183d553e236840d243555362d9864121815276027949caa97102493f53a988264ea2aa4d2ab09562154456947ca40b010c902554789564d9286ec04521b95516022822f037a179c0f7554386121d52487c607121d550623683e6aa7f119c443553d894e4a6206ec0dd005154ee21e92138766484aa9cc71f0ea154de20885ed24c154d61d5851b08c2217aa99c5790f9554c61fd9376aa5f16f41e3552d88ae10442f283caaa5719b4125552988da43da96ec45725b9549e023840907914abe0a292aea6db4db41df5525813e016c1fb9376aa4713441fb8c1d2a43124c26e551f889a0184942804708264feca8ec1a501254d1e28d9346aa370fec8d3551988de52fa8b7d50122de4d72981c46126054ebe2fe84570bf122963ae88a5275d545e39680eb26895456384862f2a270bcc3a3543185ea50c208ec07b023953961b794e4aa2301f4090550f8e0e1d22a86c0f9023d542e0408222a78f1c7c9e3550983f20872a83c2ef0e0e0ca43b08391114b22943c455058dce1d5aa81c657223d5406386829ca9ff0bdca7ec727055953ee3fd830321d953e63a28e64a9ef147449754f58a164cbe386932ea9e71c6c3a854f1870e1f32a77c7d729db1d743de54eba5f207ca8acc369274121868ac811c83af21840eb53a18e0e4e82a74c7630f79539e17c872b03c60ac2a72c7630ace1ef2a70c72129c1538e17e82aea9c30bf43ab54df85fa1c8415651758e5a03bc8ba54dd88960292a6dc8ad111553661d883b3288d535e38f9110a9ab083414454d38f86064c2c254d18d664a0c2b554cfa226447c04c54cd808a0a8c11581eaa63f4c7c06b47a78f4e1c0aa64c52108de5322a65c06d005108b6151822d03d553262cf8584a94b52948f54269809609a405354c788721b22a62c25f014d530e0b980b4a98311e403690bb07ce05cc266856ca97f168c24554bd85f60aaaa5dc4250d5552e60338094a0cb12a483254b780b6469aa5ac4a90a2152ce32685faa963095405254af8fba2faa91cc015247152b600f85b907d151de2319476a2e3118c8b89476a95711b4206806707d152a62d98614a94f1d146095235810648d406a52b9a572020aa52d15f0d91528e089858b0361528602090d4a93f0be4155549d854e07aaa4dc25d228506ee11381bb03d552662f885df0e05525e0d090baa92b0ba4150549388da1062a48c7870cc2473aa47c28d06da2232a46c2fb01d604c2a45c1fb0c1716b43055489862e0932a43c3ff249552161309240a4c31134930548387f2016426892bd07b55206020947f84c64352a3ec44500720ef2a3dc44d080a0f1aa3cc1bd062e093aa3bc05907b951d62cf848aa8e70ef4a38c8e70a7951be05881b100d201ac8ea546d916251ae48c8684a8d3124ca33c10d09bd519631e910ca807113420283c8a7c3114c9f053a5885a122a36ed4030149134e0c890ba896b22b41dd44b3896a1b7425942b985ce4e92091c0fb09a5047609182b902394cbe174874880df01bc997546388b20f22a30c9410e955176a2e850109f62feaa2fc4fd17d151765f7850717e5516e3a283fd1825516602683cea8af) (ReplayFast.packedGroup 6 0x10c405956db80da11e41f456d38a5a0a4c14b96d2adb3085c64554cb852a0a5c1d894ca8ccf199c22d939aadaf173c66356d584a64fa2b69c189028d596e336965aa38b0a5414991c4ada30a5414b96cf8116021401456cd8c321b22b65c26527d30a5414993e8ad93097c12456c784c64472124c2cf059a0a541498249049e19cc14456c58cda0a541498267049d5b0e1d7804d23a15b060209291852a0a5c1d89290ad7f0ec414a829700864a4291bc52d246d568e03096a2a6030a4c14893012b462f841928bd4ab470a4c148832906662ef2980c29305222f045ed832d17f9178e2f193009b5301b423c83b11b51364e6c98d909b5336a4a5695a2ad1b5a3470252a98b7a4aa42ac56bd8896096c48e56bb8b6e185aad7d10522020004ad78910847708eca5485b903dd5a1eb4388bcad7322d441c568fad1e20a29c8c05308aa0f2a8f2c45523ca014ca2285bd0bc21a149359390aa370164a8d56b788c61344aec87b92aff22ec479856aaa630fd42e78607042e4e5cabf534d80b2118ca98491ba69a246ab5ac3ab0a364d8caec5649888e5922b59d103258e55fab58d2c722055abe12c919ead5b181c1fd82170b9a51de9cb9476a5730fec02c82172572469a8d4d1a723521a22b55c2f304395aa63a284d118c55a9e4088638a5db147c97692aaad4b559487f93e4ad470ebc02391d0ad43118c3dc859109a215c2a58c03729615a7e2b086aaad3b04b47ad54f7a6c64c5a47bc7451865216642c88f6a62f0fdc98b4f799c623cb48368f79089653dab4ccf2d2d323c9a4e0c9b3039e2702b4dc6f90f591e9e2e687a6ad330fdc5954105820a138ab4bcc2b11fe3062b4ad6931bb600ec6ff5693806e00d477f41d78536075c05245378a6e0eea490c91f124222ac45c83bf0002469a0cbc47d032d5a46b488e3f07fa38e2b48c3f307e2392a487c5cf121d5a3e45683c2ad1b1ee4706568b97522bb43148baa83b34b8c2e781d8ad133d6cac38fd0909b21341af5687924e1aaab42d0a307e2422a3d3c2590cc224ca3cbc7970f4d5a0e39d873f0dca1bc4b225681839e24a28aac6ef22a959fe0a38170acfb146c497567b8e52130437e85fcacf344ac37e84c6acef0d5c07956758956129c7a456738f0a487aabac5932ae959c625784ab213559be02d92c4a9474b8445790fd107e12bcac380c52bee05cca5180d6acdb4b1c974554180ce1034aa04207840e082c16f563782e658daab0c067081a48129cad395257d524ea499561083159ae28284ff17455646ac896698f0a482ab33c4d12ccb16443dc8c64acc7070412856618f52116c35053f988d6147c0bd93f8acbf4be43aa871d03e152e620694b8acbb22d4412565b85260a5412851058cc24412b2cd5bd2b5124763c1891ca8af0bcca2b56578f723142aeec5d32bb9367e6cf83ff07ea41eab2ac2d30c39467e2229565233e477a841d08307fa0fcc83d5083a1320fc48415653aca659541fe83f31b395956b298dad07e2368ab29c40107fe0fd483e565198de31ec3f28c00ac9f35cc1f88d70a8e351c49b2564d8ba649f2abbd5771055592e234885eac7b119cb1e56498f022472b23c92b03e159162ff865cac87007c00c8092ac83109cb1fd0fd0a894b3e04e851f259e4c221f5c06707d558f63c08661088a02741d4858f0a364d1c9c38911077258b2b1dc6f90f5558e6ae483beac6f09c4a0c5635a53a4b82b19c5050e9558c6330962f8f021a12b16c6610d0958ae212853c9b27146c6c9558b80721114ac55629808a4762b13c6612c41589697c81f0ac47174cae490faac431e0c8e7561f8cc24a1ab0ec4d12ab114c62988146881f103ca5c561b8072111487a9554ac334b1c9ad56178ba61a326d4c06d07cd367e6d483f11b3d585601c855909425622922c2512432491299dc44f0b3e4ceab09c01f25c947fe8ff9302a7bf57fc9ef5611a146583e2e78fd4a2031984880560d8b965832aa3c4450072172caa3560d888a00e41f9890ea7db12bc28d93ecac171e048e7560988c25602b03c06121b9507ea0f829cac0b083430d56038e4617fab00c55d0d554db62e7936ca5471474951553f8142147ca9f55ff88ce5602afed3a70a3a57f2974c03d25d157f6aea88a8abdf1984af748878cc2221a475d5f711d64faaafdd1d70d0d57e697088e72bed57ae87d85d304ae57aaafbc51d0a7f12bc29f55f5802a4b92af9c2832ae557c680e90030c0e4082af7d581115157b63a0873d0b0557ae3c395c8abd349a486d809882070a0c0de810323e5579e128824b068a09ba3f7c7ef228d579621984292a2e46f42ac52f1808a04bc97855e3840208d2af0c3790749577e37980ceabbb110c1df95dba24e1a32aecc0592605575e3309346abab1984231885eaba719842318888a74f11049d355d186fa1f32081c25d020647aa8ffc47f00aa47fa0dfc1bf0b752476330868a921323b4484891c854706f412e82a303e5573e14186730d9156e600095b8ab9b0d5c0f855cb898203caae4c8b112321a1aae3c363064a4e82ae2c5d3101d570e199916eab83174cad440cb819600a28bbd1770e8d56fe148829503e156f62e985cb1f6156ee0ee82f906ae0aaaadcc8b5260556de01e84ab22414b8e01f92e2ab6b0a4414a86ed0dfe56ce2fb81f0ab6308ac11382de8203040416f549d837a)))) (q (q (ReplayFast.packedGroup 6 0x114c21f8271093e2b0c164822b05fe0be426584e309c205cc98981890dd61be43d58b6f17e6003c0068ffb1ef25c5c0ea400d801a10fc210970b2e1e37b4b48936c88432f5c02d842097e710fcb888b7908420fc45f982592e26316e2e7902c97e73d5c77e95871f592de6b8a8ffa8843401c7b18f111fe2400c1fe9586801f10fc0078b7900720294412883108422f5e7488e7917511086056941908423d8c4978f1096f33fec7bc971716f1003e0078bc3977e38b42548dda977f12ac2538de096df05c404c950322b6590c1388b6f0bf6130c80a8e251fe656f45c98c551786303a5b7c42f04a638945b74ac38e820264af180450126018c93987918e02138224fc485013200ac36795030d862eb4b218af708a2113c2268453085a10a42bf8a9f093e16ec02292170126018c3c8825304922a8e67192728f231e44a148d0f1a36345465e8d0919420fccac24791997e342c68f8d17194634742e5919e8b772eb42428453085e578c16484cb0336050c0a69709049d127e141802a83b356f4b08402b95ee456c5d6848501320804108964308a2113c2268453085e10b421f86d705124c4c9ea928500c248140c584e302e6024c26180170056011424f95e30bf60b2c16182ff060e0be42dd8a9f02e21e4440492db049e094c5df8aa317ae076456190832d2212bc5d4862318b52a8e129843f1f625c2c8518dc317e507665eb96890b9e076460780d315452f5e7998f431bbe58347a04bbf9c563ca482f90612cfa3dca561c2530bf62efc5e18dc30c4e0fcc3168ac317ae034c7944dc3a0ee426462ec4af1e7d2f0e12985fb098610fc5e18fb120ee5c2c8518bf38ba62ea25e1c6270c5a314a5dfd07d20f63ccc8288e390c5a467a5d6c379070a06c257bc42900ce52ac20683e7041a2eb424386bf15ee191c1448bc306f22efa57bd4ab081a1afc57b8253175a0834033842f012a00641448bf186fe093a5e1c6bf041a1cfc2168429278a1bd437e90db27fe42f25dfc067081a024c0228af704a60b54162838506fe374257bd4ab0e7e1034214806707ce2bdc86e8045242e024c04a91d30252472c1c28387090e10b42148585278a2cee37e90bc95ef2eb4a55820d081a2bdc04c848717861afc1c2828895ef370c5d694ab081a10a403383e72ac21334226844f098608342288453085a10fc214819d035606a45e186bf051209bc1b0838706460d740a683570b0a42f437586fd0bfe4f1430f86430daa2cec5f88bbf1c4a2f4457b87d70fba31ca5dfcbbf0fb61f746264bf19c423dc478f8eb1263640aa5dfcb1317de2fc45f98be522b22efa62cc7d30fb22ff25e8d45d28be2faa57bcaf70e161f6c9cf87469677130c62e8ebd1676305c62c8c5117a2456628396809d7b389427e85012d2d38967f9900f095e3c4a62ecc5d1872321463a8c070fc613ec80c4dc3881a019ca55842f1b860b541628379070a0dfc6e881ab1786505404a4dd1881a10a403383e72ac211442278453085a024c0d880170b56168c0a384df02e21bac37c82b12dc1370e5d694ab041a1afc1444bc38996191caf14baf85fe57825d6d4ab041a1cfc206842900ce0f9c98992852dce062c26f86fd0e02436c04c92690506185a0eac001001a2eb4052882d1232218c34481d5084a3bfc4978f58975b38a402d8dc6975300e4b074b79ad2a02944168825123220c486c8689084602b47398ebd27d63a12007c5fb087e5c2cb87800f1ff638b4b288e36801f37b401f83c3116222a448c8863106243640ea800f16f21a2472094191ba12de62118425015a04e46e14b6f8bf6093c5d787b122b238445508b6f1c1e2de4600833117b12de619a833717852a86b868aa096df2ea45b78b79175a0ccc71251598bf645647fd8ff927ae5c628acc43f0072456455b95bd2c1f5a3c052515980722a940528825105220c445683c31d2250648044baf8bf610fc191815f06925c44b078fb11ff240b4ade825916f22ebc5d591591759583e2fd960f1ff65c54b8ccba92e2f17347d3571584b23e9ab07d60f0b962ea412c8fb71f5a59463c09650ac1f583cb89cf1b1eda4a8c80f5711887e5c2cb878e112e2237b66f68dd72546380ab88c03f1c2e384c6ec8def07e6528ab87d70d1ff617346ff570d8b96173c7044ba997522e1c3138baaae1710fc7188e651caa37dc6f295bd25455c26100823504de0b1422886cb27f60a2283bc20104a60974132823520ee132c0b98167029a3de2b5dc44107e21634afc52fba89201b423983e92176434c08692fb27891b16362820d2d754fde268858d2aaa4fdcaac56fb808e49fc1e487292df55c1e23a970580ce0fa4aa68094ae07104ca8c5701802a01c496c83caadff104ca3a56fd8cda5bee33a85f8a8eb11bca3a56f98e3e1d5ab7bc0a700324afab7ad0bb27f615dca24558f8892563a8fad1f50d1956b60de95aca57b11a426892bd27e5518607b850d291e5182b79c4930989570e3f095c2ade30a749c58220addf0b9c06982a0addb190c3a887590dd20b1c30b56eb8c96442a484c7370b5a24229ebcfdf04aa3e9a95ac5f3275140f625584a9207905062c785911c8d041e16c93d681c3041c0a080e125695ba61d7845527355b9e059838501615b963b18310a0cb4194797449b8936042406756e38e3e1d52b70c7ab06bd5b7e1499484adbb) (q (ReplayFast.packedGroup 6 0x198423186ae893f14742c6833f82f64af20eac8a9116a4fca0a0c351067e093a006caf708a21134229842b001a04a4097849f03aa5b440a08ff30422338c80990151c2a4004b069429202d086e76383f31da505060ea800d010a127c0a08045089a113c09584c30252044c2428af708a2114c216843f0852086c1bc8385070e0dfc2c284e30de2008c060886900562b44a8191392322538436781f304a6097456e8b6f2106305c6068be517ba30542b3832920952dbe5b78b8100720294414882b115a43f4aaa94871e692e06b488de91bba3794ad78de696df00f406b883f105622bc052969125c12b767fb8f0f1fea5a947084aa387ee4c42434cc5315b91bc6215927a86c33d847fb817b1d41086e226800d0256075421596d10402436c242844f09861cec3a0802b19b612ac65d41d595ee127c8ad8141008a0714226844f001a04ac261812f025212142288453085e10b403a95b521c630f404a806100ca075436794cf1546086c93988690dca1bc49a295b284370d841bc838517021f1419184e304352a8e02295b516de2a8c5c0c38506fe59fa5b7c28110d30114ada92730dca1bc42fb91d88b7757340f7421b80562ce45e882eb071a2284434821b03f616ec6198c1d156f13c461245bb89f613a42808c62893f0504006812b090a113c229842f085a08bc86e96070d9a438c61e806503ab0a241c2837f049e051c12e817082830034097848515ee1144226842d085207540a0849f0daa1b3455b87550b76430cb2245bb8dfa1bdc2dd4ab78dd61b9c2ddd447164615fa24fc14103aa0034094812b090a2bdc228844f089a114c216842922b62dbc55b849f222644443f886eb288e15fa24fc5fb22b6130c2dd849e956f17ec2618c53156e13843759111170256f45e28b2b20592e0662a8c0f0a0e31225b7c44d15ee456c0a081d5001a04a4095844f17022b74226844f09861214228845316de38ac82f86cf299e2f5a5c0c451089a3fec2fd915b089e130c2428b8120c6306c7e04b81889a113c24284c322b611442fd8ffb17e6114c5e5969502262adc27086eb22225a645c08b79171e05341374bf39f86306c8364bcb9c6237fca128bf2971f5594414883d01ae03147b04b819c222de45c88b810a0e2e52591c6c3070e1f2255bc42d085215fc01587f1222505060ea844d089e003409584c30252121457b845108a610fc271814116463fec55b915b0bf62f2c5c784a90056444c3fb8c1320e23f1460dc5cd17e5304e254858d18ba3124a128dfe971f414c7e1906d171e41aa5e5cf2d1e563c9c77f8b8f87ee306a55bcab7001a04ac2268b230282113c56ecff509523c3a55bc6d50d9a53c424281d508a21134b418b23028200340948af709c6113c09584c3025e114c01586430c964be48d8875515ba1bb45688e11156e053492a8ca096470504006812915ee138c0ea844d089e04ac261848508a2114c5918bbf00562f2c36a86cd0c86192c97c91b129e22e3a608c3f11c252f2e2fd8aa12d22303a5e2c3fd2d092c8e0a0800d0256113c629844d08a22f2c2fd8af722b60504006812909c60754227812b098604bc242845300ea00ac39d94e122221bb43828ab70646053492a8ca115a22b545918c1103f62f1256ac3f107fa2b548434bc59646303c6088bc50c4a073c605c2e52de12ade1378aa5156e2e425e5c141001a04a457b84e303aa1134227812b0986121436a86cd18a653c401586430c964be48d88bca805700ac6098c0b0a0e310a609c4ef09e2304a61ec017003a02525e5c12909c62e3e56e819d15a12ade5c784ef17012a9655b8aa495bb2b746258c4918a22cd45e68c3d181a0f540e785691f952b765e584ef0ac62c8c6078bc5182e2b7460a4bcb987e2ccc6238bcb188a159c56ec1cf0faa3f72568cad115be13bc56e4ca1870a381a62ec58d2d4a31243418c4e98a712ac2538f149587129c2c98b9082830754006812b15ee1144227844d08a610fc0a0844d089e130c242845108a61b54367915b0bf62dbc0ec900f1586377c72584af17e52b0e2fd84c3158638945f9cc0f166e18ac6294b6f9ff638ac7948fc120c61e9c83345bb8bf6456c0ec8b6f2d2216ea5b7d15b0bf62dba5ebc5fb1fe62dbe0ec85bb15860fcc83f8f332d5e3f22561cfb11e7e5abc85145bb96563174607449fa0be42648418b2a8283050480785bb2142418424f8fd28b773eac80a8259093e3ca483495650f0255da24fc2590ba6467c78941419c9238ac7288e471bbe3934700851b02821e04257947083ab003409781290256121457b8451089e1134229842d087e10a410095e30daa195c366800f05120e141c3858509c6075426190191c4a403c80890170b1e595a0eac4c303aa3fecb4a8ff5093e38d47178dc71c5238dc6ed84630cc2163428d809f07561e042549386893f2de4052882b21fa3fdc210d3e51e1d07560ea901b1e2a408c255859100550756253802b0b261634815402b987a303427a8c4c801f0674942400d890a2bdc04c8201175a003411886570d9a0a2498992850316138c54f8ce319c20b7a006cbad090a0264b218af7085a10a401586cf0d8600349028043003a0184031800f242e2b0c2bf81490336057c916400f885a10a4af185bb05f215fc8d180f2801b121404c802b0d9e540c3618af7175a0844228844f089a) (ReplayFast.packedGroup 6 0x22e42078e21088a0294aa7900d0b86059c7f745c3a9622e3c7db86cb206e551481893172031103e0568165204502b601e8441095e2eec81585c3081e3884056814b02c63dc47f780c50ba2215486c883d11c203649f6829b206a09b47db45d1818a4fac1eec92502e64a1475840ad977640ac2e1840f1c42114c6c5851b095e110401e83a90ba24b8445493dd116a20c42c593fb09163ac422f847108da027ca0b885f206e40341ed83dd0d4e158c0564bbb9776114ca8c942521c250dc45492e107de51c2a1bd0e1286e51c62299518a86f22d49898eb121c20fbc97088af107e00f4206814b286d5176062938325714386257803d1c42103c98983ef1d624b8445488af116a20fc870840d286f3dc48069019018a4ae402d8465270550966c5942507de4b84457883f095e00f40a58f71018a4de480c54258b862eec81545c387de4b8445790fd095e110494c9018881f028c20785c32a312eee71084af0a6a111401e83b701a2507c75880b91b16170c2d1846f21c254647b883ef03aa528c95c95872032130c26684f1230605cc05594251775507e269927b88fa06440cb95730b4651742709424881f103c80c4ba984b22ea2207d02b0a3638842578445007a16349ee83fd07fe40c46c584af0a6a40ac1db80d124f63edc11780450132103c082900d2032130ca1b527b9c42406499e82590da240d2912c03d0ab249ec0b2814f02ce3884912958b07fe507c6c552259fde094c12a9224a83f16f43bc83fd07e240c480683b108da52ac21e86d10cbe191c81a91cf0ba6096c7db96291fdd49ee2ac927b088a4a4e0b28e20a4f7059c01e84ab078622cc4178fef02ca053c7108ba92962094c912cb8f1f6e1e4c5b9c66d2af91df601181468b8711342288fff095e170c7b890e117ca362cac285d187fe40622e1c44d1ffe12bc22890350b4600d42178cff19f6147406285c304a62e3c12c8fef1f6e2f148a1830d15ee46ac6c58855107a22b406b807d25c1170e062851d095e00d42168429089255945d48b73125e2094414882b0ba2174c2e18173107a43f42c080d701b21514266832d05ce1df41d6941ea1c34c4c75885a308de33f468081890a5a16142c084cd03aa5464228903517ca2ea42e585d320623edc86e9217003a49cc1c1814697cb2e3c0a68fee83ab0fbc206947d03aa4032431d0192046129c0ae8e21088a00e404e83a92ac240341f89555115222bc45988b521fa20bc4318417206224c4815814926263dc4758851d08ca52dc2a2885f014a40dc33f86cb206924c6aaa8899915e43f4a434863aac24034a8c957b20564fd4758433b889214d4a8f8eb120324f9447090d926123dc40a68fef0676095495a8fb68677408c7f78b8f267a406219cc29b018a00ec05088e911c22394431889921b2202c41e833906764fac0da929306da0bac1ca817521c115ce2b985a317ca11b460692d305b248943948930a44b431c9d48e211b1602e485d8eb08ae7124c236844d19fa340497b92612a6e17d493d8573244a1b5a93dc053075e30348e083e324f5254e4a99036a8cb02e4758545f842e48047db545d8df214a45918584a84b16042c1852b1645505639484c90dfa44aaa04c62f039e570a8d9c1f900fe088a3c6c2f929f91e2e3c586d90f190e5e40196ec87270a4417c82de856b0e5c15a8392978f1fc45914b9f85c646cc9d64acf959e3fac3c09046959f1e0c3c2909a959b0fe42688bc695972b2c5cc8acd0ad22e9a565cb9f159615845674b9f8ac6159c5cf53ff954a383a959c0670812011c9598095227655341f553f784ce5bda9cad6a711794dde023840900ce025a475c44111d534760238d1c988b11346224c598fb631625d4c44517514db622a96fea693111cb18534587e656ba99ec4492d494c461d59608a57b1104afb52b9888257e2951c20d2b294a861b1950691832304a044945a996251294dc4412545381e2388e06a4ef1c64b77524186de5b9291ac44f28e948b601c9692a3bf105cb03412780c6049a8e9c44123bd2f960868be48213042499e51cb807649da037c06f2395456623394d0a22f00bc91a509988c64dda83dc76d087941de4088820a0e34bac60d96daa0d70fe4aec50699bda3f9a833d4ab0082191ca5c504b88c24fda7eec3b10d761afc21e83ed0a46137a7e5c8b711564e9a7e4c03125713f162688f7987ee4c527b9d5272a961ca42624f358b22147cb5b4f2b8b1a52d275ec47f050a0a1c96b4e9187f25ad2728c3ab2ba9381e1d7844d242137b622697028bc708bc20745d98bb2178a6edd3950d413746223866126ce4cb26e3c15d29424ea43948413008e02540f08d1b098a193c6e1c6fd0bf1347620993a908da1b3cb824d1b8d32431a68bc04d2a593456330929a9a1f1bf437484c49a13442ca9c9214997b22a445a955e99771d1430383f718653286186948498bb11b4202921a98ab113c629c47325ca19cc141801f004210f405a92af23d5314625e8c4780a2500a622c4130915310e2a9946298371afca324c15802a434a609c697269130361f28bf3a8224b4a5f2c57725a514de2e5866108860ea448988ab111214dcb164bdd8f022f5e3c38fee97a300f4a514bcb802e4a825e2c25d24812e3e12d903497030a4417c91c696df4a14030951c95ef121c0064adda96e2b4688b86f18c0e))) (q (ReplayFast.packedGroup 6 0x3f7c8ed8e0f228222dc45595470d963faa8edc16502ba052c7f28f0d2d763d7a8d0c44117a145062098fdf1fc6170c74f83ef23fd44d67f18fe11fd24c5c7f6510f83ba1e32880c4f92a1943860ff8028a0e3494486650638c9a0f14b3c503784be490c21780a6955f533ca5594b9155e1ba436790c0a06b1db43e35031894e164c9ee502b89a216442874ba98ba62ea2811c0392619403610082889b3b10146ce487190e209ca7ffc0390896246c8804fb78f860e142c24f71a17602c403484e29e3f15541aa87b0849b19b41264eb18eea4afa6e3cfad1b17407410b8d809a37174c2e6906c9a2f4fd496390fa9a03039ca314cff8822431a67ec3b1075e106267dd1db20c52f96373913497772f541928bfc8aef15dc9a54b8f8dfa1bdc2994aa791c6244c8fa4a6b807e57724a9c4611d21218e37386f70bfd206e37e86e909811ebe1d8846d08790f8e8e0802907c6043c27147938c621a560e78fb0881f206c05640db8f261a4c3d1953a815b02b406d9022815b4064431900d0f5e3ffc0568f1f081e3ac434a8829115a4e9cab08d8a881f218c806840f09a640aa431c8631d620f44207927b2055218e3d78fff1c421a5441488ad2aaa406234ace210a6a1ebc7ff80ad1e3e02e46c58695206a11444314695815a3c7c71087af1ffe1a5401c80a504b6057c7f747af9c42103c8158ded1b161ebc207902b1bda362c93d94648f5f134ca324695881e40ac0568f1f088a112c2248fff206a408c25e910f0a4211bc99d86952775103e0568f1f0f5e4034207881b1c4211142248fff18a2408a2b9c4572a4d103e80c80db204616343d7900d08da146c0568f1f2ac205746c58e21081e254c7ff8051089a499c05c848b1d6215cca244953815a3c7cab08d8b02ba388401684a707fe4f72207c0ad1e3e55846c5815d1c4200b41f78405081e3ffa498c46d0816486a3d7c0ad1e3e1ebc0ae8e20903702b40ae8f1e8f5f02b478f87af1b1602e47588473203241ac45b88e31156206c90d902308924e9c7ff8051089a0f24250929890371ebc6c580b91d6202b478f8485103640dc0af8c5290371ebc6c5881b203241ac45b809d075624c481a844b2ba5206e0568f1f0a3e206a498c4890f5e362c80c906b117623cc05c8eb108e602b478f86d12062181c4988161204524c6268846107a2156c2c6955902e602c405a806922b6138c63047afa03202b478f812b0f5e3ffc20993a9013224c41fb864f206124c60568f1f0f5e3ffca8f8eb101b6408c24f881b82923dc23d7c0db1262408a207c4a727b90cee963947c81b702b40b08f1e815b02b47ff80db0826036c0568fff0676408c80c84550f5e3884023927f079212dc40d902b2a9e486c80684dd08e213444a99319206a112c2074953a06e403481894a91ef1103e06d881b015a3ffc19d90232a9e486c2389037201a0eac22f951f1d6240ac3d78e21206a1984967840e928f05ec976481b815a3ffc6f680da867740643d78e2101b602b47ff8ded20560cec99e47af81b602b47ff814b1ee2059481180471bda547c209926720563ac46e3846902f64064033858d201a0ce6268852e81b70ce481192930672408c0568fff01b611542d393fb23423ac219cd01901b6362c0568fff089a206c80683391c421124a8c902b20d61a9e98293e48673362c40d900d00b240641fc83ab022e14d406d80ad1ffe0344a3190c70d4e0ce430087292062058c0d587af1a2e3fbc55387872069206e0568fff089a362c80c81170a6a036c068846d103638840269463218e029c0a586010e5241c424595190d32058c0d581a11ee21ebc758902b206a3fbc0bd878714d5206e0568fff089a036ca8c846d015a3ffc22680db1b1602e42458eb128924bec2b992e6867302b47ff844d27f63ac467f8cfb009a518c053814b0942122c68d825302c63dc423890350dae3fbc28e84472a6e1e1c7db83390a8914be9f588592ab1036e6c583ef005e02b47ff844d080a104480c900d2062045c1d580590d4e388404e80b91d6211cc06d90230b4e053c7b880c50a5e22dc45f88271076004c41180d701aa06cc04184a10532084410b8fb700a607ac96e825329ba40d2297d06b2a3640ac81b85210322251a06dd00d00b2406408b903107de00bc0568fff075e112425489531ee2061405a80b1003a007c5dd80db053214bc041881d1036209c47188b52aca4f94a8d8b8e8a5f40c41d78cfd1a02084410b8fb700a607c41e285f50bc214bc9278530977702b47ff83af107220fc45a882b20d6546cab28b8fa05640dc9958be492a712a4017851d018a4de441c90d9116a4aac8e1951b02e60c344a946a7822e00bc0b2814b20463dc425480c526f220fc40f945f0105174691196e883ab031406b40ad83aa362c80c83ff022e12ac0569023029e3dc494983dd818a00f48a0947c83ab02b4811803d076e113c2e8900d07ba40ac290859f08de4c4c0b2921b1d6238841f7841700b61194222901920624ba42559225115222bc0ea88b5107e13348d393f10afe40dc7b886b90d9603141da903522564e0c2e58a4a8ba302b4aa7902287bb0f7445a90d9015a408c8068461203213441f885c307b63ac4005928502e64cd420745c387e24fd21eec0ad20460f74207c14f1ee10f76062851f081e0f7409c440f904a02b4811803d10aa) (q (ReplayFast.packedGroup 6 0x4a041e0418789a63f8c255800f1af2045c74f8057011200bc9ad88b3104602e40418e0f28e2102c7f4821723e902260078d79010b0ffc7f1400f87d6003c7f18ded0b463f7c04283ef07e20ff491a95191fc23fa47f2845100ce558436a90dd09863fbc13793ff1585021604291db001e11bc042921b082e3fa4aa78fe10a42113c1f58e0f1bda3f7c22285a31fc64c4c74f92e9115222d49f994b7099a3fb49f8857f0d8643248fe408587d6383c0078ded1fbe00e422285a308de3f8c9898e9f1fca129c1de88a9115e22cc45688b521fa20bc0428f0d2b0a094c0448f5f27e213349f98fe1081a4344a8c947515ee450c9ff4089826605c2042cfe3001e37b47ef84a707d6383c01c844507524c4c74f809d029255847af8fe10a3a1194a16888b0a8a029433f8fea801f02140448e9f2282003c04c4089a28202142978fdf1fc6061c78680891fde3f9c2c8804707d6383c04c80950252019c2718fe109a2194c2f7858704de4ffc5cc933d0b4e3f92297cfe301123fbc0428fe70b22061c78691410132044c29783f107fa3f844a28fe88a5f0fac707844525d222a445a93f51fc2019c236935f2b6d061e042812b22820262044c18701123f820c3cfe708c20eac1e8808507d6383c04e91410daa16ac04c8fe90da61b3c0828feb1fda3f8c89a844b0c0e198426883f7116e22f460c95d3124e5802042cfe707d6383c66b8cd3010a0114117822b044e3fa48a0855f02e6042c8e395b11d3e061c7af851f0a5e022436986cf1fc23fac7f6844b2a4a3f8a297c4691fde194c7f0954f00ce55842368fe51e1a0f9c2c784cd0a5d157e8a08085045e3fa402292851d3e157c7f786531fc2553c033956108da2abc7f280931e1a0f9c7f184a92276500ca2d8fde8ca73fbc7f485ef1fd6194c7f6847124363f943d887811fc6533c1fb8a838e8a30da329c5ef0d461b5a2afd2851d3e4504042822f1fd2089c7f383eb1c1e16ac36986cf1fd63fb422580891fc2186c7f1860707ee5494612855f15ad02263698feb07d6383c68e92251fbd02160428cd719a645049028f0d011208c411486531fbe2514541943d1d3d2a0e7f083eb1c1e11147d28fe70bde3fac9ff85d32636467c7af814f1fc925161f58e0f244a4bb2329c0890c9e4ea2044d14107d6194c100820503fe481ca558e9f1fc217bc044826f089a5bec12546539fd2450404292051e1a3e9411a82c5025e024cb2180471fbe173c3298e9f27aa4a142398f5f02e6486c94d8fe48ca73e947f48fdf0b9e45041f58e0f015202247f0954f244a3f947f5919f0d96094c144952a81133e947f48fdf0b9e0fac2f783f304de4ffc2fd8b86810b018474f80671fc2022404280631fce0fac7f184e309a217bc13793ff17062a0c1fb83f10a1a3fa47ef8b9d0ca64ea21f5c9451fbe057422c804102ca3f8c5e88fe100ce3dcc20495272a96025424983e707d611dcaa64bd197a23a7c0b28fe5128a3f7c0a58f5f02ba3c34834833988ca05ec2c6833897a32514a8f8fde928b05947f2804117a23a7c989814b1fce3d7c7f1858d02ba3c3495c96bb07de25125e8cfe317a20ff41f88fe920ce3f825e8c14b1ebe057478680c5007a05947f284af08824b845e892b9115222bc0d688b5107e4f8406b8fe109e64fca959d707256551d62378451297d519622394a104a657ec2a35293aba63fb22f7c5ef252525164a28fe08b0f43742f6822f0b0e007ca8b81f0a8bf05247af54378b261e04ac7520b8f02482aa16c6cb1fda17bc74f957b26264502a12c7811fdd490e05c8e0e91ef01b4236942d25d512067f087d10ab60fbc228807508223fa47f1906b09a216443a288bb11921454287811709423c3496e815d1a123e9411b8e0f042e2d345a180b909024d2c7b88e9e8bdf1b442f792ef1c1d17be7f485ef24863f7a2f7cfe90c0e1a8c1e893a9082617bca5486d31fde3fa47f1875107ee23da921c05b07e6469c45b88ab28fa551c7f592431fca129c7f1538398a63fb2995c6cf1fda426498ac6d31fd516262cf8521032255cca64858927664cea986cd7901724b9e0b28e0ea487490c74f84450da23f8c7f494b7116e22ac97491daa4870f449899242a3ff11442d380b91d3e053c9fd8f5f07de3cd47f084052176134c7ef81731fc63f9c28f954923b53cd62d384510da63fbc9fd83ef029e3d7c3658fed07a23f8c93d8f351fcd40f66bc83f502ba3c3481e930d116e22ac8ff503d82ba3c341db8d791fd64b9c7f385a3262a3fa436a8fef1fc6059481e8fe50f62130c5ee921ea62b0fd40ae8f0d1fd647fc45488b511622464221951b0b963fb436781651fca2f7434392a50d094b9e6bc83f502ba3c348ff92e7115147fe97091fea61b1b2c3688fed2a363fa2976c6d11fd54b9e45a906b1fc54a4e3658feca49f11141df52439fce3f847f184d122821b4494292072a3e3fa49a58fdf22b60ff498a52259fce4894aa78fe4a44b146c222809d0752019c20695611e1a12bc5d48fa521ba01147f489450b96489474f919f115211a4952885ea28310348a052258b96551c8e98fe12ac23c328fad2011f4945067f38fe1082e47d445b9141226947d67f38fe308263f7c47188ab23ea383ca4391ff82ca3f928facfe31fc2104c7ef83ef088a55549748fe523b7058478651419fce105c7f48fe30826) (ReplayFast.packedGroup 6 0x2f8e05690310c9e1b543688be3045e32c464580b92402326a5f1c2cf058608cca5582cf058608cc9d48be3198e33dc64d8cd919ba33c401c85d32b5240f61f88ce097c7331c16782c3046652849d4840f19b233c42e98be2a063191c37a4fed998e3364b268ce49fd30114adf4fe5998e174c66c4f7385362c0a686c405218d34063a28ce09803528437f86ed0e024ea42099463188617e40f080991a02131240fc0532b7d02b63658cf10d9630047b986cd103e33b437686cf08e21bfc3808fe9198e011412e80ad0bee078422684131c0e0f2424580990a9204ac26240ada75202b466c8fe50025207e36682c30dda1b3c3a986cb18023dcc37f82cf052a0a4c0e282350bf24ea468691eb0d7e1b0c67693a91072207c24480ad19b23384b1187450ef2198a7f4d1c504913436ade940b1a1930063658c009fcb172c5ec4c43988a104c6214f5f8c4e295a600c6cf1ee61b3437f86ed081e33b4678847129423f9466c85f70b962f8e7af8bd98df61bb416682c305260a441918783074a1eb46008bd9064a2f8a7f2c45319e21bfc3768c452752104c2c585bd0bf2518c13484a10aa6334c672878328c93f866318fdd8912307a7b9c6cd0dfe1bb416782c30e020b4464591c519da08e465886cb017233c464d815d19723dcc2fb96c3009a059403984c528053dce7d28cc70b9a3dca7d2c04b2b7d3dce14896d915fa2bb414d8f5f84c6003a79ac3ab0d162444a9a885f19d21474b698cc08afb15f41c4810d0f961be42724f0d86e203dc4414ef380ca025274fc4131fe538b6327864d21c53886b488e309c1f0bcc28086330e9535e63199186982330447084d1d9c421e0470e4cd78de6131266ac44d078d1b8649e893711ea23442eb86e1096133467d995bd1f4d31fe2e68ff89823304470a4c7d8a4e148c0674c7988d24b3a636c04524720252612cd2b1c36085c6fe4bd1894e12bc7794b9d8b2616347314b8780d602c25a9c15d1c2d167649f88fd0b392cae21894c684eb21cc13a4ad785e61242561c61f0c3220e2557c4fd0fbe427a214c429085a1612541c1f928ad15a60fc96ab05e61c2ca2a41238ad2048a4a2c94520823faa4a2c7850f0641ba46dc3af0d2e17da444c7d90fbe31fa421c7d316a120e6595881f903e188c318862d16b5207e40f86270c562d5240fcb530c6631e2331cc7d18f61f5463646538872009c12845ef87f2127a2c3c0b91b0508660359434842b00d4a484203888e112c71641b9889642620c3c5cb1e3103a699b956c81bb03a406e417d840643820bbc36520e102261f89487260a4c0a042c02f09524de2007c00f1af202247f3801302ca05747f2814b1e1a3d7c01780c51fc6045c25480d71072436445a93eb124a41ac0b98e9f21763f82009c0851fbe061c7f28455001e169c7f1930d00263a7c7f4841127f5004e0c38fe5010a3f7c62e8fe1001e35e41fd805901123f9c23083ab0b0e3c34707802d013a3354668811720d647fc45b88bf1fd6053c429882308963d7c041851f2556031410a8219042e22240bb817d0026210c33181b88b0f061c0b08fe489034f0c1f641879c1e11240078d79005a02247f38fe3030e3c3408b84a927ca02e447088e51d3e22d441e847320d6035c7f080c500da439c7af418781123f9c7f1800f1af2061c23684731fc23a7c1fc849f28bd061e0428fdf089a01447f18e0f089202247f3851b013a003c6bc84812a5a3fa4201818709164bdc2d58fa5046e3fbc68482170e8a2cb2240ce0f013a11240a48f5f010a3f7c2268fe301123f9c28d800f1af23fac2c38fe9080612042028fe1093e4d349c18e9e8b0f3fac0428fdf089a003c6bc8e0f005a1044366953709163fb49ff85ab0cc250948e744819fd6113429a848b0b563fbc3d88d090f022a0a0c3c0851fbe02247f3800f1af210147f0848100b24cac7f74085801e35e404281871fc514be33f9534830f061c7f2844101123f9c28d800f1af200cc253858d27b9061e973800f1af214bc22785a7088a02247f3800f1af2053c23993fb1ebe061c03690bb25d6102c0c58fe91fba3fb42c391ff1fd5161e23383a92bde440a0c3c0891fce053c7af851f0b4e113c9fd800f1af23f8479a8feb1fc2111404e83b7075202247f3800f1af23f8c20c906b0d9a4a4c45b4089830e003c6bc815d1c1e02e474f80890b123f92044cfe3030e05247af815d1c1e14742698fe10b0e3f7c2228089001e35e401993a7206222a47f788b50d9e3fb4a8d86d51fd1161e0c381491ebe02840078d7902c23f9428e815d1c1e112405c8e9f08de168c22684d3270249ec2458fe100aa1b541f7932b1fd1061e0c38f0c8abf4bd49f84187801e35e423785a3030e3f7c226848b07de10442028fe91fc2157c74f957324f609c436786d31fda3fac33091708abf061c7ef846f0b46113424584051fc210447f48fe307de161c7f284a90abd161e007930c8abf003c6bc8059022e00bc05c8e0f02963d7c06280d7107220fc41d88b5103e236ca00951b010618a47f685170d9e164c7f7452f81723a7a0c3cfe3001e061c7f0903d1c1e11146bc80890b4611bc08b84ab25d20f7445480b91ebe22d474f93f12ae613349e882831fd9061e044800f1af200bc2698e9f00ae3f8c08b84ab030e3fac3688fe90a5e3e9413692428a5f085c1f5c5cf0106))))) (q (q (q (ReplayFast.packedGroup 6 0x476e1b293a0a393146c233938699c3146c6704085818a02128e2c4470f0257ec90551c397ba315a8c3c44d230d46a62268c52a30f101466e5165894254ba8a0c047256508ce1008232a26b1804a2c4fe984023fa411c42a980a6478c1544851a38621448e940c7a93a031cad850e78cee0c645e2506988de14a421e504187fa4ba281ec66d08ae52140de85f300a655e281bc40525ed40c62c896a89fdb41ac98292989fd30b14144461380e2184c1f44fe588fe33da2f1c0450bc53e9624a84c49e6b09c41284d018a36111c95387810b1e4e1448b4cff8f0e588a67bc5530a9a155c9194cf18cc20fdc8d44ced888a4b12674c44d08220f2a672c0390a3a4f72670c09f2c953376b7a92fa9103013cad641238e1613ac09188810e911d4e181875299b31c2c24688ec99a70e149564101870a0402663c71306660a72660c71f2a8532e693b9165057132c60218092993713dc645c0f90241046e040811a98871c84a714c018e420bf41584be38e1214343a5410f821e50825ecc65b29c12d6e38b81cf289e08824a6c34926dd232e212841f0b1a129c29e48899112019403195e89113024c04a822921b50a562c882948aa31544260481f8cc211ac465480f888a59ba376d2c70b850a561fc96b683db1d142688217168502b61448250809702b45ad8cf10096331c12c888880971bb467686d516b633c40568253052a0a4c148880f03da07cc9de86590095203e3768ced0daa2d6c67880ad04a60a5414982910c9e19340f580150097012c64d825b001e09241278473085e203c9fd81a7834e02c237fc3bf186230bc45887d328d51bb6056825327d2253430f80ad04a61bfc37682cf058633c412c8cc7103e08e402295970492568c2fb494d929a0a4c64d8cc7009640da5add6d501592536056825327d233c4056888984ae003c0b18c9a903f1bfc3768295052207ac0f680530bed203e37d86ed05260a441af81670f551a56a8d860707f64e5a331c6250d2917e601c9104859b244446286f0815b17e405686ff0dda0b344a68c9b08a6198cad192d12d823364b62825f04c633c48208cc70bfe334c36a85d317b2103a331c5f9015a0b344a68c9b2d8a02b42fc82cd129a326c3318c8b19e248046638031103e3364621880e903f02b42fc82cd129a326c9008cc719e2114c67b84730dfe0b3cb61806d0c3a32c467686d50822103ca31848b0942162c2a98ce5088e1e04b2491d70a8d198e2de866319e2207c8638cd90ba64804663481f903e16f432c84111f4a3f92331c6ed059e0b0c36886d304da1bd46768239081e1d4c5ad8cc6859b33dc37d86ed059e0b3416182930cc233c436886d3290a4fa4b6586f519da1f242078753046a331c34c869d19a60e9441c84892602198c5f18b5a8cc72224331494d8bf202b437f86fb0dda0b3c16682c30526253460095a319b2111465c868919e21b44369948527d21bd467687c9081e1d4c11a85fd0d3a20e42448d010cc532e6ad18cd90072111448d4c01929a02740568cf70bf211cc37d86ed059a322c0168c010daa1b443e4840f19e2112c34489111972336422684112a32486c67487ab19ca1ee43c08a67268d32e6ad48c4387fe3382600cc8b129a02b467b85f90dfe1bb416782c30dea33b411c8c01198e5b646588cf10da6103c3a98cb9188633842fe874516a932e667b8cdd20d20feca3b4cb1a50e5ab466c8cdd18871014b6d4c0199ee5b7c678844b250e1a2466c891100a622d4a65951b19b925362fc80ad0dda0b3c1618293129a33c436886d30dea33b4207875317c608e45ad9485198d2d6e2de88390b9e5b6466c840520d233843a28b5a97c7568cb6f96d719b125362fc881f129a568c8ef8fe4929b207c36a840f089616f4645802d129a2f8c66385d319b2113420883c7079612840288cb92c165884672800f02b633846608117018a4c7c0524be3852207b4b10825d001d253636a840f089602740568cf70bf211cc81886592db63374231921b1e6a339240fc5bd059e0b0c67685cd0b96331c66c93a90472207a2fcc0ad17c633dc65890e719e219844a68c8b180217e405c8c9a8bf316f46788fa5198e17e42e98cff19b1300665890e719e202b467b8661129a322c05c8c9b059e0b3414486ff0dda0a5416882930492094421a842f2d92098c66985f90daa103c5ec863d0bfe1934b61804d079201cca8c8c0c8bf3322c67886ff0dda0b3c1688ced250e3364b6180730bf234324a6c0ad19ee439c678866119620b3c1668289052a0a4c1288435129a1b5437a8ced2956337482093a9180216f464d844b0d12244445a940f296d25361498295059e0b34056828904a210d41248cf721ce33c43308cb1013e11ac5f1840f0dae105c7f68cdd129a33646218ce5088e3cd63c08f3498874ea42de8cf12392310c65c8933193525366788fe919e233dc3308fed19ba105c21a8295052240f4663894d04ba326c66980392922486c672503d99e2110c3448915115a40f487d4fed852e019c55596bf2d4632e4aa78fec9fd316f42e98fe9198d439e05682cf059a0a24b2d50e183f65bc2838c86d1282544a834ccf70c0e33725f1c2c3059e2f8c11a8293290a41a2820d04119d941a65f182c3059e08d483481e1049141a60568be305860b3c11c9031295633b49d4904199ee3364678934519b9) (ReplayFast.packedGroup 6 0x30c40f38ad8811713c40988c21012a019cab1406f80962fb40378b8d079a30e40458c2b053e16a45e4429f8fca0bbc3868331056a228443d8939217e0a7c24894f50e9230c40688c17155213c43948c210e82124c89f913b2ac61ed426285d1228116a61e68c3917da022c61587e500de2e342d491bd01ca30ec40494e7066a30c47f7868306824a845ef45a9879a30e45f6808b18561f94177806f171a2aa40d8850b175a07fc15a8fef11420d6c49c950f187507fe19a81ff1875022e1e68c3900de2e345f6808b186206ac0d08aa915b616a41918331064e0cd45e48bdf18760be43b585550e4e1ecc1578149276116a607b836705de0e34450887b109242fc5e482f9023e16a49d18c3b06b648122d4c505182e1cb42a993a4823f0344077811f0a0a305a045cbed079a30e4177806f171a022c2d488a110f61da48a88bc90e1a0a7c068864f035606845548adb233a305c39485531a1e4e949d18c1318750c1618280ff2d9e04c28a8c3cd18722fb40378b8d011616a4450887b0ed20be4ab6815f29cd1da60e281e32a022f222d4c2b50fa21f8461d87230b4e0bbc15a838d0fc20d8c61d8bdf0d2e4542045c335011630ea1e6c3cd1006540a1c0c76b17bd07fe1938bdf0287050c1c0894c81170c8c1988bc903c61e32037c04b17da16a4615876918720bbc3f2840f10120d645e49175114221ec49c93d1265e12442788c1718421c9424994f5155201bc0e281e1292a03442639391098901be18287e505de28bcaf18235046e2edc16c82db05a607fc045917d2d9e01bc450810912723084887c4f1265d1da62d483cd9856012c5f6873b060e464432b8c3b0fc6103c9cb93bd17921c4c199800f056a228443d8cc7053e07140688235046e0b6416987690116444489783cd00de1bac60b81671c4a511c2738c208b532fb42d482e305de2f248878c388b532fb42d48bc905f207741ac8c3b221e30e48c78c1727de1f84a18894122d245d68be91752709463e39683570559443e401918e8b5316a4389870d1876464461c45a997da443c61d833327861f4440185a90b4a0ad461c88a110f624e4663829f27a24cbc0e280d1046e4ff460b84c3008e4bd4554809309f2018c9698c20a5eb443c61d833327861f444018c39056a228443d893927fa305c39985a505160c140d2913b276a4bd456d8c2103ee50ac5db53fda8624fbe0d58aa8a787103c3f095031871443e3fe869d06ba15543d8435986b2443a97ad3d1040208d40ee8bc927864bd29e8c61f0cae193c61c8c310e121d1a9e1c325276a30e48c88657187608d40e28cc6a76b4d74a80861f038a08d297ac23f17bd45d61b1839106460c941948bc9221e30ea5d6cc2b18722fb43f2850b05ea20245d68bc929ea25048b49175056945f61b28394975b1f941ad872727fa2f7c1b183951142227449c888f09221d2460b86d90e1203bc8668c310566079c5c6476998561f44554807505ce2eb461c850b29ea24fc4a0881522d21da40908adb033e2fb4867917586464f0a5d6d175175a0264100873b060e20140d8804b0cae4bd416f517598561f445548099176e45d40cf8bed05da0d941ca88a110f624e48be8bc929ea30e48c88bed18764ed432b912f182d45f65f6917d10124ef632b94e0a2fb0d6c88793fd001e2e341938bdea2eb30ac3e88aa900ea2b6c0d893bd01ee2f248ba8805182e30e4a1884fd05ea45f29e1c19f17da0c941998bdf27fa30ea9decc2b0fa22aa4173807515b606c407b88051872142c8be932ea7770774a4f53a589f2227e262849318410e3e1b2838e85772f2461c82bb274a003a15dc323187218bc5e481cf05e61c2414e887d10d621e444f82bb2d554e96a048c3b039e18bc179832506622f7c5c6823f176e542443689412a2a1f443f28c2b0aaa460215dc1f9176e0adc15d838d064a0cc45ef823f17194e8615b82bb072a45fca8a539785c653845e4538597be4e0e11f8bb6844307ec315822091b31ce416088d909ad43860e7808121c14dbe38b81cf2de14d7e39b81fd1e194cde07b948ea4f717ac93d53318a161d2a995c2f706960e92914d36924514c8e1b281f905d64cc268dd06f1a363f0a98fc0a108860ea4afe530d80b2045c041530183c2450a62dcc5b1f654bd616c92f502154bee129824aa5ef011c93352f5808a08d25bfc0d3173d2dee5bd8b7e886710cc9d252ed8a3a095cafd8542a5cf172c1fe9638a5a31f3c40452cfa21654e4a2252b384ca54aa956c4d107ee307a006d3fb001a481a949c3f727e94a1e1f892e8a50313442c887b92d2d488ea548c1c95a32b4498b433b89560cea63bc7452055186e30d915b041e434a5ffc6072d0e546a5dac25d23e12ece3a0873f07c92ec63a285910a291ea63d487a10dad1766132866d21ee1764b304b7d98ea31dc3f08bfe96cb49ac25b92232775004e1af8b6500252dee5d88b7d0fa62dea5d8c7db0fae2ec25bfcbb516fe1f845d945d98a4610cc2ec527b85ee0bfc0f852438856006c05347958f2a1e949095239915e43f445889190f0e15142128684a467146c3c09322a44b070413d952aa40b1c9c15751ff818a147425792e1115222bc86c883f21fa4fba81ec66d28f240f28f7c76723dd47f616982c5047115ee2bd9466a3eb07f435488a6a3d71c24a2651df81ca52f244ac85d1129)) (q (ReplayFast.packedGroup 6 0x294c3e98a50a7af1f643ef8a68a7a3298c53287d5149d069e0108431034d430e19e824e856f26142be8a10844b0ed41d886bf2185087e11282b7043d27064e081cb039a27b29e1c64d0c9644fa9ded3bd14d21f7452853bd8fc61f5c52953b18fc61f94531516ba2d6298c3f28a50a75f13ac51f4f2181a63c822a8c7250aa14e9653287d714c51cfe368873ea747103c50d8a190fa61f7c50e942f14254e5e0558ea0a31f02e46bd473f8e7e0ebc7fc516b8fc21f8c52749c392ea1f844b347958872009caf08795074925ce01096dc8f2b0ddc128473f876a0ec430f918f12e64e5c34e86970f2a4e9439f862f0c5a28a48cc89a08f2b0ed41d7802700360ec452e8a57138a46644d681ef039a3e9a39fd3970d2e1a74025918f0c3e10e421583b5004e006c21883b1274a18bc39f873d0eca498c3ca916b03e6270c937c6bd0c29270e21583af003649bc4e1473f8096103c9d887db0fb24ebc39f93a2a76b07ccaf1473f876a0ec439f86190f2a44961639124a7630ed41d88a61233226c29d7c3b50762285c8cc899ea74b1a5c025840f076a0ec452a873f0c2a186435e8795058e0b4c52d83a50fb628529cbc973231e187c1da83b1272e4e943658614a74b103c52e8a5f0c661f7c51493a3891229329cbc973231e187c207939714ba451c52f87df035a29329cbc3b507624e5c30a539d876a0ec452a919913514e5e1da83b123321af44d689af0fa626c24b9c61f076a0ec44b98619058e1d629c5c9af0fae26c24b9d18f0c3e24ac4f783af00360094889953912e603cc51b80d31e1d4e162ba84dca7071cf43b29212a5ff28643108a14998f0b8c6635167975e462c595462394b2188c5164f5fa2ce3d7c51351678c46459a97aca210c4628d2950c0d31dfd4a7e314862b1455463e365918ea4df029c9eb8e10a3ff0a7c4e7518f875e0ec47fe86071fe145de8a889aea2eb0ed41d7802700364f2438e85fca2cf18845155147a28e297a8a8c99f0fc226b28a3ca5d0fc2285a89fca0d14561f8451650cf886e00940ce967ea19b27ac3ee89f698770d7451647e9886e1fa261ac72703e12fb62448a12865f0cbc1938329138d0cbe4db832f14350cae4d989b70656278a4d9c327064a26ca5efc967064e257a5e4c55b09c92ede97c80f2975b10ac2188b9599fa122a5c5ca3316b628e25c1c441007a47fa5adc3b30762142c278896b288e28c256dd309269e4fd2557c4452c292aa623f8287050a02d4ab9818524b62e3cb664a89a6aa144244fc42f2df521fe5c28b8309e22e2a430c521075e12ec25b92288ff71bacb4d477d8cda0c5c132877d049d1fa60128345028d0a5e0778558819b0a5c06694988f6b110428d858f28e51e2e22094728ed311049f191d28dbf1fec3a946d981723a9a34fc2ed10c20e5231fc0f32cee537a2e8d4e1225e03ca2d4c44728c6431c25085bd2bf6151225ac2810ce60944125831504dd0e3e203929e87031a743fb87b086f721ec49c87470b9a0a7215fc7650e361fa43d642bd8ac246bc8a494ed057a4e7215dc34f0ffe0bdcaf042b9837a0974a6642b58ed61eca156c71d0bed0a8654484ff0a162e5214fc9dd0fc2276a14cc7eb228d032e8bb822480c7018c0654233896a222a0ffc63f2951046e1738717039e18c41508b5b10fe0afc40a811a83d30dec1bc80b483b71c2cb19417d85e21c24317933082ef1c4c0e5829d27165422098c78b12920a7208fc657222503c627680f9057103ae03d93ca81cb343c94a408b8d3e49ba037cc3917da0bbc14c8bc900de24f4435808b05f603ac5c680f106464bfc61891bd18760ca45ef80e52b76477c59881c50c5e54249c140f185322f2404591bd01d62e3461c829917922fb461587e510120d5c7f740eb811630e414c8bc900de25048b48bed18561f9415a8335237a30ea045c08b166230ac5f68aa91872142c14c8bc900de25048b4893f102a1f941778395057a459a045cc2b17da2aa461c8299179201bc4a09169127e20543f282f9011607745c682b505de0c8c19a81ff18762b6c39380f7023e0aba045c29917920be46158bed155230e4285806f128245a449f88150fca0bbc045832305560ab4a7e872d1876202460b853902c22aba045c391219e0d940908bb700ea08ca037cbed18561f941778a2f0922305c0378aa90a161d243a687090c3e30c40458b3129ce0be40f180e301e205f411a408b85de1d243848c310e0e30ec3a6861f0dbe1b6439682910e6618a461a873f183616cc5db8c1306ca506c0f3839501f22e3444e8c21111e124c86683810e0501be5f682ef18561f942488c17145e0bec56c951701d601bc5989515026230c45c681db03d203fc045951518620c8c17787490e9a1b643838629187630d41a18c1b17be05dc5db429998722fb461587e505de174414c8491182d0a6661c8c2b17da1f942e8932f09e230843a085a915520a7c249913b2ac611d414c806f16610a6661c935d0c3e1c3414c82ef145e0aec3148c31186a1ca42d9804b18361c0c5db852b071e228443d829d038a5bf49d7843c8ba32fb4615894122d230e414f87e5056916a614f87e529ea25048b482b4853f1f94177833106660c945c68c3b17be08fc5db829f128245a48be43cd8aae44ca14fd4f509224cbc5548c1709e2039c2ab8725113d04c62489515182e) (q (ReplayFast.packedGroup 6 0x1c7c97c91ad03e10f4e1d7840f015a074c50d873f1ff61e0c09a811f003600942a98a0f07a624ac88989e312ce03cc79043d3804e006c32b962483a704d408f8535015a15542ab8a13141e02b450a81c5004e006c0e983d31432455cb2343d38e2a02b439f840f0fb213f450e8765172a1eb450b87270c42278c156c6e12771074e0568a150e2a071439f840f0c3e074c50c87d909fa2874370876527721eb439389e283a7187c50a8715038a009c00d91910c8619540f88a17141a310c2d684fb01a2175c46984b2826b047c056873f081e0ed41d7813503a6155439187ad142617dc3b28a1d0fb2192c50c41d3815a286c39f840f076a0ebc1d983b11ff61e0c3bf90391a0a074c30f85eb2786193c325863d133e286450b87d30fbe0bcc0fd83d5143a284c508914f0aea15f485e914d13f1074e50d83af1ff61e0c1da903f0bee1c7450c8745207504d60e2811f015a1cfc207843708560ed41d78323026a0d741ab81e11436278c4cf871305ca0a7443c893703a617dc895871d141e15642448a191c1e28320e9ca1b27863f1c50c87df1c1e284c2a98a0e826b02b421c813503a60d045e241d39436103c21c8027003607ac8ca8a190fa628747939300826b10e41a48bc4823f047c21c80ad026a49bc50d41c9804e363209ac0ad0e7e103c1d782ad026a17ec50a8d1b0f023fea09ac3af081e1cfc1568fc3128a02b409a9243142a195c4cf81cf039a41b209bd2a1142104d61d7840f0e7e0ab47e19053128a02b44ac83b5074e0ec450c87d31ff628743c0905f233619643278a17141a28541ea83d307ae1a0c33d8681142226dc2be8357068a1fa44c289e313f23dd40e981c9026a04dc946505f815a103c50c87df14261f4c50e873f075e1de47fd9151232e28549e1863d20be285a8cbc683039e41b64db835713c5417e1f780ad0e7e0ebc1d983b10c060f5432e8a1110c6465a156c40f0e7e414c1d789450ef202b41da802700360ecc1d882ad14321ccc3e987070fbe3fec50e8a130f0241b430f905f0b7645449e185eb0c7a0bcc8a78a1713f207ec1ea8a110aea15f485e914d930a51844b3505f875e19641178a0d1b360fe482f506d881e1cfc1d780ad1ff61e0450c87df14261f4c50e906d172a285c313848914190ab61d7840f0e7e25141da8fc7055a103c39f83af128a009c00d95030b753f1e013801b0c96195c2dd411fa29a047a7e1cfc70f023f0a829c3af076241643c09052a5430ecc1d89384a29b0ebc207873f2299047e21c811f24df1cfc3d8835d004e2f1e1a4824e823f047c5e3518d881e298c3ed8a690872009c7e0cf2704953cb61da83af039607344fa8a591e531cac2ff4f278872009c5918771049d2f1e2078a630fb629a49d88a51004210c432d8bc7070e1b0c100942f01620a225e3c40f276229441d7802108620a7c0d080b3272e265232dc40f2762294432d81ab12ed069e1d782250d862c8c0d386d68eab008421880b101661b0ca17465b822626bc1d7801b0042196a31fc3af003600841ab91df12ee18fc4d7865b812201ec6bd463f86ae4eec0ae826e823f46345e3811f0c7e0d5ca6f463f823e27d47e083070c7e1d52324c0d307aa3c9a31fc73f248629641d7801b004a1c7c51d864912ee49bc31f80d31e5e1734796865b1e52140c51646498e3e28ec18383af07660ec43ac9447223619245238a2d14be13a41ea90509f8327d439f924314b20ebc1d983b1135e073c9508309198228ec3ac94471f82291c274865514594a861d783b324de49ee38f84c0a4df25dc1d7801b004a28ec31f92a0a4870ed41d79242823f1cfc1da83af023e46fe38e864b0bed047e1d780270036009497c89f503e20c1cb71911b147628b408f897701e6034c2818f28978f009c00d8bc729d6009c00d919527912f1e39f83b5075e46fc5e392438e3a17fa8dfc439004e537c85fc341049d2f1e8c68a59138e02b42078439075e009c4fa8717066242fc0e8887d1f7223d41af824b063208945e38a5f0b5a175c311862522364e2a8c6c73f0872009c3d8871b0f561dac6c6c35d049d30d60258797057d26fe05c8d5a92e701ec6c64619804e006c3918c34834f1224431865c815b069c056830306a21e520d3c73f0c3202b439d86550cae069c01383030872578412541a7a486012c1cc81a7133226e41d7801b11120de603f8d7a815b050405641a7875e10e4013801b16f22f1419e918d03d502b605692430e7e103c1d791bf12e6069c1bc8baf2bc20bdcab88b79138a26fc3ec926f0d862722937c7d90fbe272414c89c6a37f186489291bf0d9a55728dfc0ad0872009c12540ad8c321cfc1a89125015a1ec42d386cd24de55740b28439004e006c137825106ee46fc93d83a4a4df1ec4215801b12e605949fd8baf05761934a2840ad86a218640d686cd224a103c21c802700424f441be87c92ba21dc49c080aca2cf432412846198c32050621c8027028115e62bc915e96f32de47084b95876a0ec493746198e7e1864af09167003600841808091085610c40d68b948c330ed41d891250c321cfc36b9167075e3fec20784390036008421880b30d920df41d2830101224fbc7ef8ea10f0602e49eb53ef875e35ea9ebce1102ca067c3d88995015627728b3c3b5076246648b386d68f2726bc5168a590f2627d29e8d3d127ae) (ReplayFast.packedGroup 6 0x14049dc437986f21f8451d8a590b5a1c2c2eb437994ae298c38783d6853f0f4c16181a7038a04d4056873f081e10e41da83af06f217dc373872322d612cc4f88a63274a0b8c6638b95164621f48a3829f10d616bc98091768b5f5424244929e89671cfc1d7840f058602b41bc83b50bee1c8c7fd813522d61b9c382912b0b7a069c0e283b10fc21f6c8c68a3b14d2094c0f08b9516461a1c8bb8755228e0a7c4888629150622d482b8ec10a0213ac9f9437987a60b0c0d38135023e02b420783b5075e009c00d83b103e2466425987e106f2451c2d78a5886f31f941da83b123320ebc2aa8379149a16be3108ff889670f4c0d38027003607cc1618135023e103c21c84b30aaa0d7410e8765164613ee0a7916689670ed41d881a700360f4c01381f123320b0c52e8a570b5a27c438b81c5026a103c8b58a63198e21f424488f51ebe175a258c3b5075e554a1e9c73f081e0b0c08f8135055a169c8b542c3834e1cfc013801b2a0658940e9c3b5075e46fa0d3c11f034e074ca6f816d1801074e0d38135023e1cfc2078439004e074c3f087db055a18fc7e08a68855b103c2aa835b0585074e0d38135023e1cfc20782ad03a61554161c72722f60872156c439004e0d5c85f41d3881e1cfc1d780ad1ff6298c3c181a7023e477c4e181d322a20ebc00d8021012225ca0e9c161293d069e09a811f015a1cfc20783b5075e0ecc0e985bd034e0ab48b58ffb0aa61cbc1e98a6313e24e943c1914f0eaa059c7dc81cf22ee10e401382c287a7069c0e985bd055a047c207813522d6154c3978439076a009c1d987e10fb629a48a787e90cb50b0e3bf8250855b103c09a81a7023e155410e873d0aae074c39f83b50766012c3cb82ad0fca27c416181d1138a059413742c3843a0ebc7dc8325140e053c86442ad8096103c10e873d0eca484c38293b313d628cc52789d7055a269c0e7862f15061414275896f29b228fa156c3af076a0ec48cd8a4d0c420ab43668ff8855b4ecc21c802705320e0c128421d843a294c3ed8a4e843b1f943ee8a64834f04d408f873f081e069c2aa871b043a0ab415f91ad134e1f744d842ad8e76047c1da83b30f2e0b0c876421d834e1c6c08f855503a616f409a873f081e0ebc10e86fb19961eb41ae89c0843b1c6c39d83b5075e0ecc3cb9213057e1dac86681cf1f720c9450087dd1415069e0e985bd026a069c4fa82e30e2e0ab45169503135e1e4c0e786310c86297c0fd85ad0bae2414436821c855b0ab488d89ae855b047c0e782ad0caa3ec2156c4370856187ca9c84890ab1069e0e98135023e1cfc207843708560ebc3f182ad1ff61a0c3408783034e15644f583d30c3e54e20d3c40f0e7e0ebc7fd878303a6047c24481a713ca073c0b38fb8834f0ebc108801b0042069a1e9c70f075e0e9c1d881cf1f7e3ee4663816d02b605bc43e8eff1eb25a546ff88f510d6028406280a50bae087c41285af28750ab60e9870f026a103c3f1811f0a6a1cfc1d78ffb0ef6540c4ce89a727160a2c2a984892542268c4d089a509d21ce424684b1119e235440c88170b8a331a0e9c135023e02b439f840f076a0ebc00d802507620ab40e983d3248629644f689a90fc61f5c5258a5b2336195c2a98489254229548898a35144e29044b880f30c910f4e1d7917707a629643f08a5687a7193c2fd42ad876a0ebc2aa82ad2c060de652587e514ad0ab61da83b30e76490c52587dd186a296a0e9c135023e103c0e98a590fc61f5c5258a5b0aa64a842448a27148228d410883af003600841f784e900fe02546cc41d3842202b439f840f075e006c01085fb278652cc0d3c09506f104d6056873f081e0ed41d78135034e17fc43185fb24861c8c39587290c3e4f0c50c8a1b13c6283c28087d30c9e0ba49dc8a1d133e24f4591886b2366273a0d3c135023e14d4056840f076a0ebc1d983b1142a012c0d38a1b0aaa155c5098a0f0e2a0ab44cf919b2322285c50c92ff0fb213f450e873d0f2e074c4f193b9126e1b8446884b3053640ea156c0ad142a069c50d873f075e3fec0258135023e0ed41d982ad06ba0f4c3cb89c119990ab6056811f034e286c2ab8a0f0e2a155450981350a6a074c4f181cf09f6286427e862f055913ee09a80ad034e286c08f85551426074c4f181cf0e7e10e4215802708621c6c3d6876b04a2089450b86251f620ade32a848a83a702b439f840f0e4e537c3d68a190eca1f6450e41a78e7e0ebc7fd8135023e02b420783b10e1e1e0c3bd8683136e13ec50c87330fa61f7c50e8a130aa6283c33d899f034e18bc17989cf03f2074c7dc8d030b8a073c4f191df12ce58cc49a89371e1a336415b467b8872009c33d83450fd309443aa877f870e1b0c806467b875e3f7a27dc0ad0e7e0ebc7fd840f0f0604d427d9503133d13ee0e983af1f72537c0e789e283a70ebc7fd91971f4d04d601381350036074c2dd8323015a285439f83af1ff60f4c4f1871709f628647e3911e87a70d6c1ab8a1b0d0626da0e9c0ad026a28540e2811f0a6a1cfc20783af03a6286c3878ffb0f061a0c4db83d314321f7c5098553141e13ec0ee899f0c5e40fc33d8a170c8a283428086e11c1d19ee30184890cb913ee50a81c5076a009c00d83b113c607c4a80919b10fa285c47a862107af16b42eb43d383a604d408f84370856009c00d83d30ab2)))) (q (q (ReplayFast.packedGroup 6 0x2b4207838b016e1edc3eb83d3053e12241b28383145a28ec1dc8a58816f05dc534840f030245ac1c58a6305de02dc52c82c314c602b420783b3076218b41dc8a3b04ee24d44a0890722920d9ca17899526ae28241c69385148d0e3639984f501f6523c20783b5076207dc30e914703fa0f548ff84d70ab653c21b3c6a30d861af48ff914703fa229a13bc62d0e120ec45f1874b12ee13d4ab18a46816f02dc207838b030205dc5348555228e45ac53182ef071a12cc8bb8501227e0e1c3618b230f9a50bc3b8855b0aea26545048a4706ce0a3427a83d501f6236205bc40f071606040bb8a690aaa451c8b58a6305de0e3425991770a0244fc31980ad004210c48ff807f0446175c351942f132a02dc13b45d790da250443289070c12183436d83f10e9517164bb94d9148d09de00d8021012a01fc13b45558c7a2e52280c1fb03f2451c11291fe8967103c1da83b10c9e466c8a384b303fa47fc3618f270d321b5a259ca63081e44fc1da83b12336451c313864f0aaa140451d9563096613d452345018c4e14041d894d90b891556531840f227e0ed41d8919b228e189c327873312ee14342598a3b03b625042aa85c58d1e291a2aac3b10aea15f48af8995266e2822259c64f076a0ebc1d987292256453c2fe8699141207140f1832f125227d21c6c181081e12248b54181870605dc53482fd14be296405683b507660e3432b8655135e28b41dc8a3b0e3e453c0c08a08871b05dc53482fd14be24ac1c68a2d223627d452c8027003626bc0f88662871b24ac52c80ad004e006c1f783b914761c7c8d681f10f250bf63218b9483971954a9c4181998225dc176808103024be44fa41818c4a07ec192936e82ff1c7c17e892a82ef103c1da83b10fc605fc0bb81cb277a1b1c5918383149a1b9c3b88a4b235a28044d3818106520bac0fd86250caa28942598cc112de02049b789eb05fb0bf407782af1f8e0ac20e5c17702fe02b41b28383091208942d792a1070e1b0c591942f0f9a1b9c3ad87710ab6550c8d681cb04ea0d9c2aa89a3146e25ac51889fd05d607ec07c84f7071915561dc89a914aa25c45208a0305d607ec07c84ed071b0f5414688d8839726845108a2712d2288c4fd8a2905d607ec38880f90e7212341468363289505de0bf80ad02ee0e341b285c5039612241c185ae839702b49508579285e1554373875b2a8612241c186a3039626845108a27144627ec35e8711091a0a344848a2883971af42eb83b913b226a452a89711482280c39b862b0395175e4e989a3146e25ac97a8a3113fa1cdc0e5c08101f2072a2e2c0ad232a446c2d785550dce46b22d7ca2f14b60ee451e438d881e1f8c1d893bd13ae15f451f9503081e4ef44d3818105d607e430f86430c9619545268a4b144a12cc1ea8cc10c1625bc485886d2a1505de0bf840f0fc605dc9de89d7131a540c4d385af03030604525838387060e322d7c40f277a0ed41d9861f0c8619545268a250e6e12cc660871f12de453c07b80811402072e1469322830316f44d38027003624ac5ca81f113d6198c526417782fe540c0bf83650302094c1c68335091202b40e5861f0c8616bc4ec89a905d605dc97c89ec8b5f1c3c34185af077217122d7c9a113a216bc51445c593a6268c51b85af85d607e40e685ad10cd072e0c0825302fe0e3424480ad003600841d89113125654e404b81cb2ca60cd451789a113a227945ca82eb02ee189451441cb946a263c5138971135227b407b8503039632e21c6d1950c9645d21c1c69903a50d961d783b30aa649ea13ac98f077226220c0c17f0912008421880b7003606ac04982750302257c4be89b900fa09de0558d3c84eb12241da83b313be27444b0897f254201f4176836713aa326c40a88a3071a0ccc19489cb139a1c848a7418182fe122400d80210356024c21880b7015a0ec41b28181132e261c4ad92a100fa540c176898b193625ec39c80f909ee21140fc888322a60fcc64841818912006c01081ab012602ac0c08979145e01f469e418181560d9421c802704a21dc48af8383068a156c3e492490d4604cc13b818110ba21d20bfc40f0fc20e2c8b5829f0b5e264c1b385c5140e1dc48af83831646156c2ba87c923fe291435186bd01f6451c0fe85d7138a0d14924813302fe09d442d45d78872009c97d45c5881e0e2c2e289c3081e06ac8b545c586521d84146838b081e1f848b5829f0bae16bc4c9836705da03dc2e2880d0c7e1af4361914703fa47fa31fc1f7081e0ed41d8861d228e07f48ff838729e2156c14480a90306225418845d7881e0ed41d887370e72451c52286bd0c3a15d416987cc8b8b103c3f085af13260ca41b38893229516be20781a122d515561c49532896702b4519864b0772292a1ebc3af07661cb426443d3a77a287450d87d514250de638f84c68587122489f421d843a497214fd3a50fc21f6c53441a78e7a1d9409ac04b2425047e39283af07661302056c0ad0e7e103c21c83b5004e0ecc08f8135034e0b0c1e9829f06f2155410e873d00964ecc3cb84fa86f3187c0e283af004e006c8b58ffb0aa60de48bb81f105d64f0c31e914703f60f5c3f08a3b0e161404a2b43d793e228e453187110f0601fcb7843798c3e0ed41d8864f0cb2466c89f914706f2241446f8817126e0f5c4f88cc714c50f5e3f08a3b13ea) (q (ReplayFast.packedGroup 6 0x3e430586490c661d2449f894111fa45a42cd8a130c2745f44eb457980fa1b3c113880903621434183842b0862122c3698097076a0ec48cd83af25b64e4c37385f70af218b432486130e0e1c3c52b464985ea0bb450c46138c5a182c07c81b10a1a319c03e87d10c261d24319ca5d1432281c4ed828d03fa44c2309c60b075e0ec449f88150c2518b64b3896f12ea25944b084f10652476a2bcc07d0d9e06c496d873d009608043bf91c717020b842bc896712de25d44b1896509e2571a2bcc60b0af20ebc215843109160ec4309cc8b00ea1062305c4f909e6293a183c07d0fa225b451f8a4514220bb4383850b0e9224d449f888f11fa166c2ad92db062227fa113c42b0862122c03e86d30fa2025c0258439086e0ed400d83b3004a0ec439d8307278e1fc40e985590c161ddc38187050e42174411382d5283a13843248613147a28cc4b584f30c59184e31f8612844f10ac218848b19fa012c21c8227046a578cb314227836201f43e881c5044e56c4ab480f5031a18cc324ca4912da284451889e901a60ccc5cf46338c6618fc51984f312d518fe27684e712dd18ce3168979147a32e44fb462d8c2628cc315c5612021184e1d78e248c1b158429c90968c170c1c39d81b1009610e41da802700360ecc3058703185a1c841a293b50495182e183950483370084218915503360804059460986fe52122ebc333114915f67af939d145218b452e457b8d524f022bcc07d0fa22114427888f1282543c50c8311140d025e32c857908561b54366807d012e29a41be95190f9915e636a80b686231d841b18329062115d68bf83948aab0ebc1d88ff10ba64022286c3b3076248ba05bc0b700fa286a280c07d012e29a207bc07b0a0245e407b89928a0345e48a9897489af2674199899e8967071479641d78076075a1ebc43b2719077612d81dc87a71fcc3aa43a589fa2d6a15ec7d505790e36223923287170bd49984377876641a21b5c44724150d9e2098d9c801b2dbc00641a5806a06921b2c039249d0d46135903c83b70bd40ed432f8e16383a101c44304050c0e4008f1e85fb1c6c36f42f988264bda174c4990af50b9e23b861285870df43f7407d8ef201f2160c44721e909e6220963484ef00d49ef41d784aa075a0fbc44127b9077601a9620839700d4b0541af888e4fb20d2c25b2c4d05fe1d595d282ef01ec03f8968826f27044d4899d03a22662078c365141e09dc0564081925602b41c1865502fe03c450a407d816e04dc03e8383142a02b4040892b02fe1954078c177141d020605b807d026e03c4509811b13c60694040411b8706285405683091982283c1dc8a0d0caa1d62040c9e3003600944b38081141e03cc29c84ff01a63cf2040c383142a0ebc1d9871f039613248d68a0d01a2267c040811a834b02dc09b807d01e20e0c50a870f012e287417e8a17086e10ac2ac8167029e330438f81cb2192259c8d68a0d13f20b9c4cf862b065a4382078c097016e04dc50e807d254228442d381ab06ca006c0128bb706ca283c0d5896709da1c4420792f913c60b9c07880d3108e3cf443c8785233904de0d6807d085610c48c1848a81f715640b8407d881e06bc3ef8097016e0b0c50e8a1300fa1dc48af93570af22c8c2ad85750d461af44c291ff1422451c1b880fb03fa02ac0c1885b10e609e203ec40f035e1f7c05b82c31426025c50e8733076227e41468137274615f40d286c30d7a28444b391ff228e03e427c82f506d607f4160881502420c0c03e913e826f02dc16189f9051a103c0d787df1426025c50e8733003600844c2836d0356259c17a80f705d20cb419789e3026e211444181f70a02267c17c81dd11ad04de17a813701a256ec8bb807b02421414507855307ad0ba607b82f50ec2103c05b873305d22114181913f0a1a5442181c40f0fbe2fb209bc2f5220204da174c0f706da0a3404b80b7143a103c441863f0d861af48ff935f228d0b0e20781af0fbe10e4013802108620b0c0d693d106fa067c05886530d860a24127835122490b0e14f81ad0e66103c9e889eb0ee24d5c14582e90352067c59186bd12de26344eb8a4d01ee02ac1b881fd10e10a7e1bb82f7058506be04b80b70872009c50c8a6506fa06bc17b932b21860e920d7c9f1016e286404b8a6506fa103c00d8021035e0c8c3c2832d23160e9450389ad060243244ba8091029e01ec6c041af816e28640a0800e812f025c05b840f053e1f4c0d78a1885870cf41d2429f812e02dc50d840f035f1edc0d693d0812f0a7c8c18383012e296414f8303015a28b41dc96e31475025e1c1829f081e1f541618a4b25f206bc1c189ed0912289c1b28a3500360084012897101e6140c06991230cae025c4d480811aa10b0e14f9183081e1f5414f830305860d9c1c596e314650e2e14f92f9035e0d9418189e712d602b4013801b00420ec4a81965f1346025c0e780812c9d0d9e512836514410b0e20787d5053e0c0c39a80ad07660ec41dc8a252246187c3218657145226840fd92f913ca0a2c17281cf0586288c27094d90aee03d44b4898724ee0dd443b42c3881e1f5405683b9144a1c3c3ae848d06ce0b0c0d7896886cf16b439a890b0dc647d4145828d13a227944fd833d2bc10b0e42780f0853f1edc05b80ad081e0f4c1b28a0f04ef0e0c0c0c489142a05de1dc8a0c816f) (ReplayFast.packedGroup 6 0x284c0fd8625039e066a111c08f0036008403e8091012a060c32a91110e0a5384a6b80f9016e20141bc86d3069601d41d789a3141e28d44f381fb0c4a0c440cdc3331815060e1c58183011e006c010807d012a02dc369809129b20ed41d78a45033612243268a4f2256139c51c419b8306023c00d802100fa0244a6c8a45135a0e2c1bc834b016e01d41d780270766295c312819b038a07c44818a39043e139c4328a4f120e46bc40387f32916286453284d129dd066e1bc808f030626b4312834b03f6006c010807d01225364522838b016e1b4c03a83af076612c40e78555039a27c426889c51206066c51c8a1909ce0bac52782230fe6219453291af29dd12c636a8fb0871702dc36a838a87ab3fcc80a85d31f550e2e1bc80b707621b3c80090130c0e405a1bcc183011e006c010807d012a02dc25986d3075e009c52e80f90caa2954a70831103e233420c1c08f0036008403e8095016e12cc369809129b20d2c3e88075075e1c1c1bc818305e612c41ea8ff3202a0e2c30f864d0196174c52a438b8da61b3c1c544b3876a0ec432286cf0c2912c617981fb0c5241c411143d5949a13c4521438b87620ed430a83af004e006c8008ff3202a404c80b86290c5e4d1452a8253296612c40f5418386f2023c00d802100fa0244a6c834b016e02544d289a709e20e2c0c1901287171b5405b418387620ed41d786cf0c2a26ac4d389a509e21d0c36987d1086e10ac2188621030626a43fa912b0afe26c44d185590c190de6047801b004201f424480948697023c00d802100fa0254244808f0036008403e8091075e0ecc528812b29b2291c1a584f109ce298c1bc8a3a869701f4047801b004202440958113012a0fbc21b842b075e3c4c7f9834b0ab205940a784a11c2a0f747b2434b875e130c7128a3a83cf02ac75440b7811e006c010807d012206a405b4183933e26bc30f83af135a158c17786210e9226a449b94b3096221e40e2899d03060a720cdc2f7069609bc0ae82aa80fb023c1da83b103361b4c36586d100fa02dc2808615135e0df452f87c90dce1d4c53186291b0a01fc67e8a2c8337066c0f34371842e35f43038d8886230a5c63f8ffa852f173c2e9902c83cf079c0e2808f075e0ec4056807d016e14044d784b306fa271c99589f5039e2964a5981db1459079e047819b00fa14044d781e70c3e2e5452f86250c5229641c18a6283cf023c0cd807d135e02dc05683b103b628b42448cfd23062944322864d14c6297c52c81fb0e12515c278850b0b89076e03f8d7d07e235fa0cdc5ab0daa2eb204bc1e7012d060e26b89ae82430ed41d785fd04da17da07cc71d0036008404a80910ca2444207ac36324a20c4204bc3b5075e3ca2047c3d50336025c1d983b119fa01d4244808f148e1374270810d0736156c07a8197132a1dfc4ee83710156060c42d88350179023e0cd83d5075e025c1d8848914a233f4047897700ea0ed48cd8a5f076603e427984e914c60bd40908845108e213c8a4894103b61354528843708560ebc1d9838b27721c144fa84c7052e130226ac62114b21ca426381610981076e53182f514a213cc07c8737086e10ac2ac8a3b0e16123424893ab03b613543e893d10ab6163c30280b706fa1f2c689875b11d913a667e808f12ee0ebc00d8025278e2f6489c85d1147627d452c8cb901a650ca1eac19b012e0ed41d8919b145a0f542868a4709ee13d4274897714c6535c51d450d80360ecc010850c87ab066c51683b50762466c52f809700360ecc010857b07aa291c286d4d926e2024c286457b945a0ec483e86230c4e44e4531419b80fa16ac0cd450d85920b6411c43a597160e9428284ff149d0e964b783a512e91396272896d0c7e25aa272c4e50c7e13cc51944e5947e13fc518439b886e0ecc21883b109ba089e270810d0b09066e21584310916025c1d883af0336023c20c419b8862089c03e84e50d9e0e6c01080b1201a066c32944e5833e089a183c3b307620434272419b812e01f43698227100a158c1d0839b0fea0bfc36787d1076a0ec48cd850d0336166c924860b0c5a290c524896d147e29144ea875d0a160c1c4a5857a8c5b0ecc1d884dc8b3701f43698097076a0ebc37385f70b35182e21b8431031216122cdc07d044e1fd421884370b36067c2c2459b80fa089c1cd83a10d9e0bfc0cd850d0fea201404b83b50762466c1d9819f09ba290c5248a3f148a2754520898b0d5218842b390b4833710e401380210862403411f80b127b24e040cd450d812e01f43698227100a158c1d0839b0fea0bfc3678439086e009c0108431099a15fc286900d047e02c49ec819b8316066c95f4563876a0ebc38287070e1e17dc52b450d886210dc03e82270fea13342bf83a1100a1b4c1da83b123360ebc1d985631fce166c28693b70dce44640b084c68b3710dc2158559155a425c3c390a08a1b01f411387f5076a0ec48cd88050a1a158e2b189790ac225ba2b1c57900fa1f443058307126a46bc2b18a4d14a6275c3ae857a8ac715842b1819f132d15e65328561149d1436218843700fa089c3fa84cd0afe0e843698fe7029e409c3c3901a860f0bd43a4422780fa1b3c1da83b12336012c21c8027076600840d882271012143439e838918ce0c1c2bc855b27021f0480687030e0a166c61683450495166e03e87d10c5a))) (q (ReplayFast.packedGroup 6 0x50c11f80b10b0a264c0cd89da83c70b8c5328325275a22748d794e929ca156c2bc84d51325050603e871b0e0a079c17784b30e9225048b4814103060e520a0c2ef00fa10ac00d80cb03ce12cc3a4894122d245f40538143047e43144bf41338736047c4ff84e713f9032e0d3840f00fa10e41da802707621fdc3f58133019605048cd81e303f2093a112c1e707164cbc3a4870b13cd07e6047807d086e0ecc2188143069206c42c2800f03ce42f41bd833113e227dc4f38981069e27a20f1c08f00fa1c9c1ad91bd0f1a03bc0d881e30286060c00781f9140e280c50282ef0aea0de20fcc32717be27144dd82ed0aea50c20c1c36906c6282a0a0c0cb00fa023c21c8027028246f40fc81b08283032c03e83b5075e009c00d81eb0306069c09980cb05860504013801b03d6103c03e87eb0fee023c1d9831302e2092c30586e70f32089461681b1217a0dec5528dfc86f727144e489bb12fa26f41a7c2ef02450c4e0138439178d092e0d380cb05860504013801b03d6103c03e87f7069e08960b884370036008401290cf028e02441d281851ae63a5405c8e008283069c207842b075e006c2188025076203cc095848b01ef1b5420c40eb876a0ebc0a040cb834e103c03e83b5075e13a403e835d0d3a09bc0e28133034e103c3f587f70872009c00d80f70c3207c415a91bd04a2089407780cb14ae297453289ad12ea07ec312836900f64572065c2ef01960c4c125893d040621ac53089b101d625e2189c2ef14b626a451a820315ad03be07782ba849754541bc89aa84070da42ba40cb85de269c525896f0c5e1c2403d80ca81ef01f41ae869d04de071409981a7081e1fac3fb83b50762466c1ac80f7149e294c52589eb149a0bbc310837922de24d41928907140247d411f89d681ef01f41ac83b50762466c1ae869d04de07141298133034e103c3f587f7011e10dc21880f70ed630b415a823f226606c42c287051656080c4ed8a5d14ca264c35485672051080e21883b3086e161485e82ef07161d2449a8941235e45a4125820322fa277a101c2ef06d2158410187bf146e1aa44e9424ba2fa2752101c56102461efc4c886a912fd03de10182ef01ee27b45018a5b064a4eb48b09500840727c45328a0705c60c949d68891248103de177870901ee29844f78a05064a4eb47f5837b114103de38482ef0ef20ebc31085ad06f224d449e8937128246bc47a887922d21754101824b13c2525406880f7219e27f493b896484970e9c1b18391064a255c4fb876329d21eec2b2855d271d04ce0d3840f00fa1fac3fb808f076a0ec450c8a1d04960d7434e826f038a13dc50a850123360d6450b89e325fe4d7449a8937120e223c43c91f5292a273c068823f02e227e4099836f0ec60c4a280c08f142a0714207807d0fee286421c8027003618640f8899f056a46f4179951504a2259c49e822500f621ac9e58a1689ef01f41da83af09d31c8c36a9426849701f421c8027178e069c20786d3034e103c125807d0872009c15a824e8497023c4db807d004e006c39187270f3a1e6450a89e303e62a940e88dfc834f023c03e8439004e1f440d3821d0392092a26bc439004e01f4047821d04974ecc12541a780fa464403e871b0fa2012c9c18383034d07261ae9180834f01f438d808f06aa1f4400d80210392267c50a81a712ce024426b808100f6278c0e78d6e83931c6c1da83b300961c0c3b587d109ae07248c094df001e433419889b31369135e1c19191004e006c9e485bb230113561838a4489930c1c4ff44c18ab60c1c1a541c988720722259c3a507172e2ca6c838a8963293c2738a44871713f49d743798e1218843a341a7811e01f420781a7236201f20d3c1a704390d5639d873d04390d3e36982b4869728442b08a1c862301f4181c3af07661542161c11f00f907e60a1824e83cf039c07bc7250575023e03e87ff081e067c0d481ad06aa023c0f387050e4a1c8c38d8a3312d628d41d28a390fb228f49d9918b13a6268c0fc862f01ed079e03e87ff081e012c0d6808f2706079c15d8a33147a1f64a7d8a3885770ebc1d985570991079e025807d270610c4010819f016206a40d6808f075e006c1d9802502c2572c21b84310b0a03bc15d8a33131228f44e9819b8ace079a047c07d004e023c108819b0e4e0d3c8c294ff05ee05843ff91810f621a5c93a419b83361ffc03e419b835201f41aa842b0036067c0cd80a702ca46020cdc0ad03360b0c2558431004202c40478211003602446bf8e1505fb02e475242c388620084058808f0422006c0488d4b1bb2088e05c8e708337006c01284a1035203ca0c1c1370e46050634b85fe81f314144bc84eb29b22922047c08f01f20bfc3e881410f2903e603e83b5076603e44d8873d0eca0b0c0c189a700961af40cd87031356241c391871b0e4e24d44d489ad133a188427e93b883371a8c3b2873d076a0ecc02593b30d7a1c0c4cd89ab0e461c6c0fe89a9277e26b207cc08f00fa03e44d381838912023c3e880ad00fa26841dc89a90d2e0c0a05bc0ad0706122405b89a881f31f4405687d9135a0e0c17e89a90caa02de1dc89a0811f01f43ff840e80fb0d2c05b808f0036008403e8091012a01d421b842b07620de40c18803100a03e432a94d729c244442ac87050d9e088c0cd85392be1066e4d38a4b13d6) (q (ReplayFast.packedGroup 6 0x1c9c9d98439004e04dc8c0834704a1047600d8021012a025c04580ad0762268c0ed8a2081e3012c03e87232706022c1c180f081e728ac1dc8a5681e328bc03e8723019618f4327804b270629944d88a610e1607ec6bc40ef87721c544fd8a23051a123464588451096206443585c10b8e087a069c969077225c2047c081011e01f40698725141e022c05687230301034e040848901e6023c0458081015a01f450680d3133e193c07740d3811e03cc506811d142e022c04080f1143201f410882f300fe197407581c5044221b44a0832f01a50476047808b010202b403e863d01df03bc50a40f381e6046e244808081e7023c0658a15011602b4040807d141a03be1dc80d38606283a065c07d076a236a04bc3110101022e03e87fd0103023c03e80970102103c3fb8a19011e025c040840f00fa022c3c7879b142610dc1da83b30862012c3f587030e82479c508834b019502060478097011601f41da83b30fa20d5402587970102087450c876527064ecc8b987250e4e273c50a8a0f0966278c069899f0c5e073c2b440d3812e023c3e8807d0096020410e93830e4a0ed4045835507661e5c3b29173142a1c9c4f18a1909664ecc4e78a130a6a0ec48cd8a1725fe07f49dc8935127e241c47e93bf0d4646242ad859681031f44047809700fa46444cf811b12ce01ec00d80210122034c0e98a150116009c01285570102283c4f181f101e63522069c08b011e01f421c842b076a10c43cf840f06aa012c9314097811605941da84390116023c04b8355086210ac03e80d30096498c19187d1004e03bc08e821d276613ea08ec07d0856009c00d84312322074c0f882b7125503be1da84390116023c04b8355086210ac03e80d30096498c19187d1076609bc07784d706561c6c15f8703219a1dac19889b481df537c15640d3812e023c1aa808b00fa0ed41d9804b0f2e003a04bc08b00fa0ed41d9840f0f361e3c02587030aae025a065c4f11a31025e20780cb012e1d0439d873d01a603bc4f58a3314a628fc52782e3024606744c640ef881e1cec0658097011614d403e80ef05de167411240ef8e7a1cec16b8141029e2532069c73b0e820e2c2588b8a8197032c06987410e762ab406584370862479c00d8025012e03cc047808b00fa1e7c3d083af1a0e32fc68c8d1f1a1606c40b2814f088605cc6518cc304b604b2069c07d01161e3c3cd81348197022c2ab807c812f01f4045878f0f361e841da83b305221c0c16581612409022e03e842b0036032c053835d01a60a4439391bd01de0d649c1811f034e022c0cd82b50306025c5298979147a26c4176807b072a1a7c45080d11272310c2488a64812f022c069829100fa1c9c9c1801b0856032c053835d034e066c15a8183012e46f408f8359024225bc4d38a01149601ec08e93a123d5048603e801b0856032c053835d01a61c9c0d3808b03360a449c182b50306025c8de811f06b203bc09982ed0242080c4fe8a35134605f408e413392ca25741758395113a46bca7294e912b6156c2b0830712d9048603e801b0856032c053835d01a61c9c0d3808b03360a449c182b5030646f408f82ed04061244090807b023a1a7c0998a06824301f4069842b0036032c053835906ba0e044d6411d85da0ecc1d8807b072a1a7c450889d01a221248d792051886322ca7482c917922912045c1a700fa034c1488727270610ac00d80cb237a047c04780a706b203bc1ae8a130116259c507899f143a27e41788121129e24e44248491023a2864099c0d11885034e00d80cb21d2023c069807d003610ac06580a706ba04cc50e87eb0f6104ce00d842b0196029c03e869d0f6e023c069808b13f2278c509807d003610ac06580a706ba1ec43e88121129e24e41cd8a1103c6443c50c41218ec60dbc3db94e50f7a13044c2408b811e284c03e801b0856032c053835d087210dc1d7802108621dac0a1823f011602c44c289cf142a02ac0a590c9143a161490790e90ace3afc77085d31d2d034e03e801b0856032c053835d01a627ac17181a7081e066c1c087eb149e294c3868121079a12cc3a489351282223c8b48133140208fc3094133864a4902090c0d3034e103c03e89eb0fd6294c1b4801b0856032c053835d0702293c38682e30dce1dac5008325026612cc9cf8120826701f415d80d1173d034e03e801b0856032c05380d30fa20722069c07d081e1fac065807d0266034c373875b0ed6060c08f81e3152205040908935128246bc8b4839103ce0c944fb87bd29ca156c2b08981060e27a20f3ca0b0f7a156c2b385610992260a0f1c07d003610ac06580a706ba0e0208fc39b023e1392090c749265e1d34384861f024227b2069c133033601f400d842b0196029c1ae83cd01161ecc382871b15220e94069823f03060e5445089390e920502069ca910036009407983af03c6228443d89390e9228e44f88a5712ea034c93b8f0f0ba63c6a0f1c39522fa0da44ef414193e2078c5034133833604cc0a0419b80fa006c21580cb0d3a029a099c07d003610ac06580a706ba0e04099819b03c627c20cdc76b03060bbc2ba8224826701f400d842b0196029c1ae83810ed6060c3ad83b3140e27840998a0b265e24d48d787bd0ab6158485e89fe828301f400d842b0196029c1ae8437004210c43d9871b028227c453281e3140e) (ReplayFast.packedGroup 6 0x32e0b98954817b19ccb7440978756146c93c4077819601dc04b8d7b01d635fc12e8d6f04ca361c1fe8263184a094c22585cd2045025e00d807704ca032c6c380eb04ba35bc1318c25006e094c22680bd1b1219cc23880971afa03cc09090f11b06112c0528825116a4a4c6bf41219afe098c12e8c251ade00dc1328d870896094c6c48d5b014a20ac87e8825116a19cc1fb93f51b065ba40918dc681f31b3c20740f39b12034c69e40bd8b9a084c12986a3023e198405b89111afa0dc4462846302821aac1b980f304e621d441b80bc81e7112c02d8cf11afd032e075804b04c6099412e82532a82032c70e8dfd193e384c2e680f91b8a03cc18b812127520be42268729252a128437e9219026e09c470c81331c3e2b740a1c3f71c2904ce70e8e070a4e385c367840f1a3a57ec1c641218036384c70e8dfd0b9a38442219345051e387c458867308e2246434386cf1a3a04cc70b40f9a40e547c1418e11268a387a079d54104c6032c709825d1bfa099470e80eb0422057c70a8dd907ee03cc70893a905f2104c6f68729252a02645b391110b6630743148c1e81e737bc062803b00b602841d58443051e12ac45488af101620fc0e380d881975504075821104ca0974129832301e6032c225815f029a03e491681431dfa3c4478785cd0241050e22580a5105222b40a18f632a8e3d820a1c44b014a20a4456883d104a43644168919013a0844062814302ee0fbc318809921c61a1c34481130e22109432f80d5125e46ac172830d06da452c128889315ee21eca8c829d06c20fcca69900082ef05f4aa381771d4105f67d490fb1fe105de45a809d0756551c02d93f31f4e3fcc27691ca8287084406c80d7022602641f783bd1fe23a847d383ab00b6071c4054141859a047a09bc01b08de14b49144135a752039417c4133889e497a096d0fd02471b3c08dd437081d032e12e8265042203acaa082531f66402408d80cb1ff6111414b812187e6408a065c26504ba33cc02582630195046eaa082652012097410880eb01e63ab402d8fb3006e094c8198ced1ff64ea417c94a9252a046c1a292188237104c02390331d5a046c144820b0129046eaa090090826046c4128385070e0294224901f299240547e29026823722d4a5b83f7202903ce129920704820a0c08d80f30b7a0a5c2e693a91ff5046e7d98fa91f6a547c9a28fa681e700dc079882d10522464456811b023e4024a8f8ffb088a0a3a08fc44b2659046e819900b2a8e547c7fe40f380364a140b98473240e4f54a8f925315ee10f428c94dd201240547b68ffb1e360fdcaa440eb80ee08446c280eb205e03cc132902d0cc2098c70d844b04a6046c1f78099075604ac8098f1907e23fe46f6902504ee04760a68f6a8237098c70d826504ba094c816844b1f6203e47fc85d3204503e69d482f90e524a5437e91ba81d7098c12e8fb119de01dc6c28265205a012c10892091d5603ac4549541200e03e487d8ff901974ea420980ca81f3404c677804b07de0fc48718c3d01323fe425a90db2752469470340eb80ee361407580f3aa82401a075c8b504c6386c132902d089601dc6c2825d1f620844129901301d640946f68ff90ba60fc481140eba026016c677804b0b864c0c7fc83ef2752032e70390e3187a02648d284b521b501de131825d00ea309403b80cb01723aaa065c0cb01a70a0c33992e5003e0d1412840cb84ba099403b902d04c601d46128253205e034c80380eb00fe02e40658eab089a11cc078c48b01df16ac36b40eba05a40bc1d5846320261984225802d013a02e47558473091203ac0408e9102ce4072075c09d0322160428c90de819700b406540d384ba099403b902d205e098c03a8c25005a094c03f80b7019759647fc40b788da113420283e72e020f92056c05907f6022e28d909880ef022c03b4097889a10141f383e5002a1844a019295079501de10b825d04a6098c03a8c2504ca3ecc6e3808f1f4e112c04e807700fe02e474791871f52025c7da90990a3a05347ab40978ce6381c14186cf1551023e22585cb0802408a045c25304ba098c13282171f6601d4612844b005a02742d3844f00f601fc05c8e8f029e16849fd8f570102147c0458fa7220a3ed4acc92e4811731747d58fa9269a13448358fb511761b3c4648bb1081d020681282171f5d0086199802080fb095c0074027ace259d47a04025807200f46eb40218e26331c4a4878880370ed41d983b100fa020404580ad0096025c012873b09121c6c3fc9191070643b43819383023a0b24170875b0ed616bc05b80d309c21cd40bb801b1446289c27680ee8037022c040802500fa4644244811d016e006c01087f9012602b41d881da804b02042d380970236022c056807d075e00841d88025145628e4079872301d6032c8b690dd03b626b2012c0970236023c04580ad081e1f6c01285af147a03e40784025811601f4012812d0d9a4622012c11f0422048404b811b011602b403e87652326012c9c1872701020f4c3f6858b0ef210dc2158027003600941d8857d025a457c8c487cb0d96051c09187b104d207cc1298c3b04ea420cb488ad52b263e22096c5a30101048e16982c50469047e090808b00fa1d948c9804b2706046c30c865d1072047c7d8412180fa0ed41d886bd2caa0a6208fc08b00fa1d948c9804b2706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec156817c8387181cab741c18eea078a011d6cb04ca19b41818317049e008c0e081c30512557416b82c5070a1df4298842d0f4a2134350431f8f0e11042e99365063e22c4212959c863f11049f19364819b0fc4925401b837a5214022831f00360334ad893408d8f0a6c2688b6a8d7b4fd49a789248d7300d40c146a995560c6c24d46a7808a56c4048469f8f061e1480f468f89261562155c2b329be0aac17b86e725a1185657f86152c0a1bdca0992188d030a6c06a45098a124af233dc66d04ca4c9a338d4f91c990aa688992f9223e442ca214249a1ce092437287aa849306f412e824921ce1eac37586e9055119ae221946d23a5072e3c09565039620ac212963e8cd30c545e246678b960e9a331c60929a9197608885f88cb70e741cc82de89330f9ca5684988a13142406b465788aa4aa4a2246558752129cb2045758f0e0eac28e827510be22dc47085748ca70fdc56e465187fa19262e5837a89f700e427d46418a3a146c7c0463fa952185468783ce8c674c9c9a04631a58e4c5a2b2c565268118b672a8df72b0e3792313d2c7296d188e00080888c33129c3c5431987fa0c62309c259267918468798e1a85a34b1c94342cfab924d92102c46126c641aa039c2d1059e01cc102460d8dda4a1a305c441094e170c1f892c88c0b06bc47392e08bff0fc468b45fdab7223822fbc05b013e11841f885c3012e4c1446545ed8dca335a153c241031608f415381e28bb30b1c14445d5a6963dc2197c32f0109171e12081e28b8b116402394631a1e06022e0c6eb1b8516ee0f185b38d8a0fb22d7c17f116e4c5a0cdd16303363bca2d6c51b088e16343c3853c8b4302149a193e48b3b12d4444459b895e1404970459780fa33fa2bec5b3252915ee203860f08ee2fcc1c745798c0205f22bac30726a215122b9c0d90ad34d0c2a24255889209522b3c4572a9613d42b9453fa06a1f1c3b781e28967559487f853e849b4b6ca78824c84ab00dc12a959085430a842594565a28a158e304900c8a7f110429f4319888e0c622aac447110915462318bfe84f3028413c449d8526127221cc445087103fe11780fe8a4f1124b344307888e0c1a0bec74102f9072621d81c889ef0fe427b450d8a524ce2131c67704c506fe2ef81be8a0f110c37f40db8096036a282c45510c104c63898130826f111c09b4501888e48e227dc44325cd09e61d4827884a35b2c12844f7805e4c3227ac3c5228113a604f881e89cb112467244dd8892408a26bd5bd19f513563949062899306ac04c41db8882076a165c2cb05b608e224ec775093a1c0a037c06f09923164a5744c9985630a43e98c26898311a44a344b3950a59ac5c844b1806600f401c8d2681bf037c00b95a68933126c014448da4ae210c5a6443d871203aa21cc0392b1110de5be8c5918e61f5c5fd44318e82560a215c41517762f8220ac41506660cb45ed4415977a0ca45e043e396be2c341968b00866b06f413081f286630f8c19a8bd506622ff219ac337066a2f021f1cb6d174a0ccc5bb43d3861a21421dcc5cf024d0ed622e93f68767103c80e8745201d0ec658b8b4f0fae2d421d7c0351e01049e22083ae8217010c0858126875f474c473853e874f12bc3b443a587fa0e021cdc255001d0e462c7851b071712bc01e81f6870752c487f929883af46e40d84183853652c40eb818310510e062e7837b888a408a131c26504c50dc63a2837086f30fdc56d437189a2307a1b7c4490a3a1b721b6c2552b150d8e9d392c720d50d86b5c80d886b3043c271435583261f120d9c1b3061a3cd21a7c3f7093d0d2e35393f486931184268858d2ab10d1eab58b8f0a661bac2fe4345894e07da19fc2171f65009e0139064865f4c749f5432b89a22cf2153c029019f127406741bb85464954a4d411184b6003a07fc4150bda31b2079c0f30c39031e153804f037a19cc12e8bc50572526c0dd83152852089493980c701fe043c0884319894e172c1dd43138a3a37ba188cdd502f6378a081c67308fe040a183c51d11090ade33582b6837f19a40df430589321372181c66d04ca5222179c527041d0bc606280d885db14940f142eb9d4a129c75342e5a80a05cc2c142e3829a003a07ac32901e90196032828885a719cc0fe42cda03e09b47d642c3858a0aaa15fc3a1081d0aee133866d21d6376a156c47b05590ade29581e284d709aca9e42b58ce651e2156c52b0ce2078a14ed1d92a2e48aa0aacdef02aa37620a3c66d04ca5982084c109028d0a36339847b03f643e40f1427581424dca131c319049d018e10185328037006c031425180361762125c01b060908d600d91ee844b006c66942078036081a087c01b021d088600d96ce81ff006c07f40dd80360372074c01b01d1087e00d83e2843b006c333421380362202107c01b2421082600d9360840b006c8e8420380361d9a0fec01b273507ee00d936883f3006c87b41e780361ae20f1c01b087900a600d802883b74f8c1dd41d38a3e0cfa0e4ceb1049d071e88e81a784c6314a0cdc2050c82458a0c1c83d2b41060694b927e82fb1ca491d4177aa8252ac9d482f92a9a44ec9bb4141888e2a9a09bc78725d904ce4348e248247318c3ed8c64824304840918bfb09de2fe2091c50709ea2fd2090cbeb17d213c45f340f380360824107802881d7006c92d907b0f95) (ReplayFast.packedGroup 6 0x384a2e2c4b11bb2317470c8e150b8a053c6f745c5818a1af470944b1a46a053c36884111a5607567088dd91bde385425881170956075441f88af0b89155e08b84ab0623031418881d487830bc4188d31d124907c60b284170daa169caa79235062205840f843118d46372c6e48dcf2502374a0f8d54f02ca384c0b28e150eaa105c2d386d1243648d4aa786d502ca1a8c399822f008a556c90b90e306b2597c0b395e5029e06740d481f115a616f42f583111c2212ac01e802b0782155c26388a90df222d43e393f500de398a399c5a7246a059c3a6826f029e1d6c3998de30bfe379a399c03f095638642e185ff116e3fac6fc883b0e651d6e71b8e2f16f216445c24755882e169c36892352a9e1b540b282f9275254dca9096eb1c2a05943a681670ea709bc43f807d16e11d363518e052d1a383426885912d2d1d2e08b86de8e7f34d41ff8e308e731ce41fe84011a611ce671584031a59194eb488e288b8b4d6c70e40bf817e17145a9422180ce52ac2069541297216e491a8cb1238208822e2c161017d13de23a852103c50fae0258652859b37b40bb40bf817e1a8c02584f70b8a194c78a8ea7201e40747fa8133007a0ff43428d81022e015c39c82cd1b160faa39cd103220a22cc12988232252371c041468588da0104033840d02961262329cd0d016e0134a0185799a1e15e22e2c0bf1c2e13de0b2846d2a9e486c1f784f71bb234ac70a8e1b1b8a015c0a78def02ce1712304c53f18e9171600781170dbe1c7c6fe44f798ba553c6ec8d2b1c2a386c7088e1d007a440c08b84ab115e20fc0a781d51bdd02fe27b8b53017d13de0b080be866f01148a281bd04c218242b18289058e059c9834273a40203f205fc0bf066e13dc80184f721060edc33c8e171d4e3c5480e8133059a52dc01e827289ef0594709816508c65a4470a8e1b1b8a376430394b7116e22f445589272082107c2138e190da61aac3dc840e884f148423781f8880f52dc98b8dce866f02fc19b8e1727ce3fd219bc33702ca384a19bc1651c3602fc35186071c2a37146ec8e1107ee52dc45f8823066e34ac27b838518490cde6f68b6701870be420993a92a42488a05fc33720060cdc80e80c3066e109c84180bf203d09ce45b85cf080d02fe9a296b304a602fc89494a1106635d44378272884f420c1db8dcd1caa378472b8e471c762f0c213433782ca0cda213c03d2c3252da203c8ab07810cde06183b72d22101c71c8e411bba38fc8fd86610886172c88284ab25d222c44578919107e1a140a781671be2388c19b82f0880f030cb488e151c3a386c6e28dd90886068a139c29d0de2118c30386610d560dcc22192c500b6017c139429d8b96110c49041a38c4e4ba2061c7390186385c0d18ff5201e407480196c707ee052c21341a3a006010422986a32be23fd4807901d20360be4209863f2a4503f620985c481871ce407e81651c22030c7094143842e173404190770c75030e0618e1a822b1984b5080ab0d61030e22786a30c0e045470a8d2b1c3a371464e8c991bb238645b3951b00b25ab43308653022e22ec45f8dfd0aa202ac464882300a606f43dc80c309ee0d64a0d8211080e050ca548053288a0a745594143956a2b840d18bf6822b0fec1fb8d3081fb1ce40b28e111c2603f40a18e1a81fb386c35193a929520be4a9084130c0e2d9c60e40c3822a030c07e47398e721cfc70b874b083251c23a5d0032d8e052ca3883ef084f4804753900f1e2a371c0078d811ece3eb402d8117084d1cfe6f68ff48e731ce439f47498b3e11bc29094c90afe06348d184e102ce1d1e3fd933a8e7f05947099235083214842cf846f23ce012c70a8d2b1c3a386c6e28dd92a36198432996ad029e22dc0558dfd1bde244c4298505018a479420e81388e7348d420981651c211cde7b38023001d1cd601f92e3077a392c2538e548e670a6c178469f801e1a7c207470f8a3e1c3a18fc257095e0c7a38dce5d1c920c6472943bba1f60eec38d8e028e5f0dac7f745738a3a03142b94511894e144238dc4a71c011bfe55085fb0e361bfa395c89729d10ebe7e790451e760ebc0c14727a6160acc25d943e875f00dc1d747259f52173480344f5871a40a2204c409218e13d4a3147238ce6529222dc52d03c5051e0de82610cda116c0a386a10f4649d22ecc5d9260d1c8608b83dc84a309940a38251244a4b62038c66d003e01c412793252a550aee22e82ba8e3f52148a281f906fe4bca38dcbbf1bbe12bc723439384c252148a29341066a48941bf83928e23129c272470f813e198497e93f88e1b095cb1142cf80fa174c16743e787da19141f34213809e451419a82a504251c2e7cf85cf1eb91c2633681e28dff130c60746fb80460e6a376c25b2441140e062817b027221649fc40d9818a00ec14d892510aa20f406c850301a91b86018802f1dfd1b7e10b84268dbb00c40178f048db7148410745db814242622bdc1171f9114c608b850da0d611662688a88880f16f43178b750942144a00bc40708aa11d428281fb079250e400b850d2399109e062829b222d0e3eb63800e870b014c8a285f304c206f47f481ee85cb0eac28e809d0cc2109c42b817f123e22dc3039099261e1aac00584cd0f6e0b92181c47503f507063b981c085af116410183cd226e5162156c407218e176ca318459071e)) (q (ReplayFast.packedGroup 6 0x103c68e87b90ed6180c355891f1246238c47988cd071a15ac27587e68f27027c35182cd05f24c6436a84a1173a386470e8e131a3a111c33083ab23911d6e037875b046e34ac3518c251c363864201851b0b1a1e4c2d5840f052a1ee47098405016e23fc59847939c36100c3518b27080a384ca41860701562d2cb028af48f1f1ee45a8475b8d460b3420993a929520be4a90875a8f1b0b3417c95212752104c09a812b013244e43b9c0ef153d1d6e70d875b1c250de622683790c731044a8c43799bda0de431c878d0ee602e46f68d85006e11246f6844d2a321b4c1f78405081e35f43a2831b0c0e22dc45e882710224aec052478d8ee602e46f6844d1b0a361c12c85cd023e2444a8c88b5080a0c6c6be47739bda1d4e05c8d6e8c7337b411b87730b461d4c6128e1b080618e470984050da61e26593877f8b26103a31cc4030636181c45e88110da618e43bec745081d1dce6fe8753089a386c70e96ad0edf1ccc70947539bda34aa399c4052a310de608c91b700dd0bc601b84490636181c45b88bd104e20441bc80a505e23fba340cda51b4e10746d0457d889a15f2252c6610949193e28d95248afb11b42029403079615f460641cb84b2072a20ec41d269116d622390988907120c0f145479a4e34bc25b8d2c88b334d43b28de51cba38fc83584a9022e163422c454187561292084d3f10212161225bc4410c1912b626888bb11923caa252c781239110768eb838c86f31124a58433b88d6027c1d5936306350cc687f830f8a8e10742a042f18e8a4aea0d4c9311af904660b0811882eb04f4812902d1ff217fc803413d86f20cc208cc53503aa06a40ba853503aa02e429a81d5027a06a408c8d6f1af612ac5d48772827b06a429a81d5027a05d20fad6671ab104f629a81d5017214d40ea81a9023235bc20886d1246a361c6c1844b04b24c6c09e41b7896e489a0d4c1190a6a07540d4844f082e553ca8c86d1036e3bf47888f171e3617fc78741b7882e169c368844f2a321b54aa782f92a423bf4aa78f11081e3c5c78d816709a2164412c826f173106a629a81d50232113c20b86d52a321b440d481b702ce553c0a7840f001e17ac0d2836d07e240220dbc4170b4e1b4422795192a9e4ea417c864f0c96548404c8ad902ce06d61cd826f0ea61ccc00741a98da21b540b3840f1f66069400741198a6a07540d4811902f302e46c24119835214d40ea811902eb02e46a541198a6a075405c853503aa06a46b78167191a32241cd800f074a35ec62e94171afa0eac18d88b7117e209c41d88532962107408c813d829e356a08cc29b006e027c06292ab05e204f4409833b02f205d425284ad061e06d40db811903e90cee01b8680859f112c37641a98a6a075419d81a92a9e0b3c7fc8f19200e0fc41b6845582ce003a167c167059d0de612c85cd023e1dbc4888ff1116a0c6a198cffb101e4022167c39b001e0b3c19883a51fe10cc6007805b19da109c0a785ea859f0b3c1fe876f06da3c6a167cf0f0f4e3fea0d4c53503aa0cec0b382f92a9e4db4a9084130b4e4ea40238727059e0de434c86970da64b3c54f81a9001e103c812859106610b3e1cd82f92a9e4db4a9086a3275252a420985a7008e0de434c86d3059e053c967887f001e3d8c78880d920090de62d3841308aa4ea4868804704de06045f285b5029e4afa19dcfb106f2553c77e8fa91f4e0fc419d831a86f33ec40a7954f26da3bf47d48f5706f23eba3bdd5211f891ddeb2e831a8eeb096ca6e47738da2361a2f5cf610bd63e9c78780d91fed1dc67518ea1268a3ab23b7c03f07fa59623b5c46d07d2303400a9402863b0fdc18e831a8ed311b4202926100a602dca0185e10926137c16c861728211d9ea7091392419194e32983f71c4104269ab81088ecb1d8c69784031c7d1d8e1fc83f71a691d86369840e8eb72d9c7bc4221808608821e0cb3b21810c7645e881121c90c6e1fb94b6859f181c1fb8b8882432464996401b9556521418d801a817f193c04c406f817e07540908ea72402058c0378fad02ba1b4436a8ff5203e04cc34f82ce80df05740268ce92d8e4c2c7d6900f08220134674926702ba17a4262849309de12840a594712d8e01bc80d8f1507820c72277c46d0c7a0f921e0d003001e0a6c566431d807636446b18311853603141e0406f809a1044933815d19d217a426284930e025b1c9908601079a17b40a594710d461b5444487c71e2a0b14b71803b2036193c25084c90132044c0d4806f06223e52090c1d51c2d01be0378437024213bc3f187dd18d507560b280bf0da202fc0ea831d0eb624c43b08d311c560fd471c47618ec20fe41ff8e288ec334bc1f88d2c8eb7385449895370b4e0fbc91a86d502ce1d84137875a8ec334dc1fc8e408eb71d6c55e8e130d460fe42688d3b0f7216445d388ff17311d6e69983f91c790c76aa7831d18211d5671983f11c811d3671783f11c790c7670a82f92a6e0fbc2d393a91c5a48d4aa79521096e012c86886d502ce011c1f7826f1c321d346558889239a0c74127474d957a103c5b3859117311cce14d8b6d09de2daa0eac16503a917ae7f98ff71e1e3d8456d8ff08b8b147c14a44b188864f3a0eac0bf02c207520f8c6d5081d07560f88d2b096254dc0a786d103a912c66e284b11262385470c85c51c221b446fe8e1d0bfe) (q (ReplayFast.packedGroup 6 0x54dc0a48e1d1c36111c1899524831b54dc03785350d46063412a82f18ed2384a12ac6a31c2608cea9b8053080a02dca01926109b217d4262418d80de063470e805b013e111c70d8e1907ee022a0c6c5a308de37b470e876300b601bc04f84470cc234ac70d9099031a14642a881892b3d0636037844700b6027c1899098830712a408b813c82130624296810882eb111c274413d888e1e1c2a288e111ca217c41e801101ad04662248382822b14b438440978c0e4e52011c1190046025c08a813d02ea060c3a9839b231d060e08a813d02ea11ac36a840f0b26060c0c684a70466550436884cd04aa146c3dc856b11de238ca4342559752409a119c0370466182c12a86d12011095601b82592c7a5702119d00507e208cc3689026846700dc12c95c0831b1b54207859308923fdc28d87b9031a3fc4ab086d11e1e184c7fd418d9fee11ac04f84d10ad623bc0bf86d11ff5060e36a840f082e1a8c7d38faf0072129c3dc860b1f525504ab086d111fe130c7d9963d182d05d68db8ff5088a1b44178413d80de384422086d50da204f208ac175022a463c8db85870a3616340bc84a700720de208ac23700de38646128e1b1bfa384469584a70b1a1ce42e793a7116220440c185ab0229060e5a4967b166905d6351818d0466060c253841d02ea1144252846d29561034ab094ad0da6122c2618397081e516c8128255001e19ec26444a5894a22a445788b521fa521c21444a5894e00e422295550786173c8034429a04a0c6c8024175883a129c01c84450752027c2fd8175052e1034ab083c3098622a460783fd204a575c816441d894e00e47d78fb10a3616341bcc3fd03ed060e1198039088a1a8c80e8fad2036173c1fe83651152436445a85c320061034ab0813309863c54607930903061cdc2fd42338d463fe47d38ff51fee163411983791fe25504ab084cd1e1e130499e86fb1ec10de62c6846b09a21dec18d42339fee3e9c0ba8ffb2ac2096499e8f0e831b11ac04f806f1c32386c6fe8e110a36163425385cf07fa00fc1d48441077e08cc30588a90cc2384c4618e1d2a8213342ee4097812e008c08c804b031a0de48c791b70ea60e6e25386d101722ea46c3437d829a3d821bcc46b013e01bc1b6ce111a560ea422093a7115206c46ec81491bde147442f866104cb1b4470e41b1a74e22bc464883f07fe11bc2d18117010a37bc9f884cd0a22064e2c981f0831b11bc2d184170daa1b44245840f087e47a457b813d04ca0bc425385930156010c0958889032610a41be81b08157130c5dc80ab15be06340c99269033a0262178c0391f5a407c33082590ba656a434483f1122a400c456956102664d92132cffb1f4e3fd45bc86610f0200dc8e7413d80de37f47088d1d1c3a129c33093650ba651b204bc0230232025c09e8753236e09941788149231e26fc1a6835b87fa0ffc6c2434d894e13942c9876085e309948db918f0da6103c2c980b91b0a352c1fe836d2572003c160c14d1ab5099605c8d851b0e35ec1fe82590bf104f6235809f00de309470d8dfd1c2234ac39c85cf0752110401f84a70e6a015c45888b31022208c04181171bb205246f7851d0466198470e86d3022b1df431d409788de168c04b811506f204f4228848b07de1034369840f0b2609940a482c11fe21c447b142c187de0b040af961b05e23fe2160c15f07350996207859307de04cc26182651fe23c44272836d05c63d8a132c40f0b260fbc01b834d18920b0421c8b911ff2099417842c185820e6a1a6c3ef0d4607fc3488c4b03c6181c28c81f71ff10b060e681d1166a2f3488f835b069a313462787e117dd04f608a83790bf604f420695610266130c1608ffb205a0a5c1fe8c0e85832ea47fc87a71e1d04f601b813d200e3fe4816955504b20b021bccff5203a11142e783fd25c622a445a831b20061034ab095190266130c22885fb181d045623785a30d463eb47d38fb1089200e425383fd077a22a445988b5105e0c6c7d4840d2ac252b4a8c90d11dfa2bdc97d9564812f01bc70d8dfd1c220ff42208735115222d418d8e13081a5584a8c84510dfd008e011811906f213ac04b8753236e1b5436880b9081e00dc2528d86812f027c35182cd27520be498c86d50b7a128420780970eb604543c9841d20111e4e28d8449081e1ee42c88794822b400c80f86610896096434489111186231408a475b806e406c81384a58cc20964b0540979f5a3ebc7d48fb3089216341d584a4804704641bc84eb0d46012c3ad8023012e11b420294ad016e161c3a987930b1a133428d84050da61dac20786030f7209548ac800f04e24aca3c9c7530172361c12c933d1a9601442be4097812e161c131858d08d613443bd831b20d636123bdc51b117623cc2eec56b0f721d8204bd4170b0e098c04b83f907ee3612131c0b91af9025e224846b013e025c33091b4804713ac3ad86a3059a104c9d482f9008e1e340cd95210e52177425086d30ea2103c2c9877b0f2609543dc800f0f2e337c011812b12a2590c13140238a361a8c78880230a063d8a3cbc51b08921e5623584d10ad623bc47192988f27401465d90248ef73ebc7d88fc51f511d6e8db901b203a1a8c166841327520be4023819b0ef6400a275c75b0da201bc70c858d0a361d6c3c98d2b082211ac04f8e1d088e19844a98e130daa) (ReplayFast.packedGroup 6 0xe46a58175058200e41cd4361815205f418e833d094e006ca3e88a9017211141d4846b013e361c330885f0a3a356c0a48d4b2b0a0b040884343863a006c1ad80a902fa006c18e833d094e51f445480b9088a0ea4235809f1b0e361433085f910be044428e82c0867b0c7400d833d07de0ffc91a8d80867b02a40be80b9015205f418e801b1b02361c0b084451a964ba4459882f059e115218ec01b015203bc8c7817c85a3016c172401b8152006c90080a90036028c037804102ca0c741db84a7088243542d193e102ba51fca3884c307de105c007833d05a21b4c34e9673081d0cf600786612b7a165c3c3866b1df90ceeade91c2863b02a400d804102ca168c9f0815d1bda052ca3f947107de105c7d381331fe23c3c7fc8f61001e52dc01d829b018a0d82172c4470ae9050e018814284930d4412442a98066155a102c3ab04090a7e0179378853b102c2774275808a0aa2132c4612c39098e22085f684ab10143b5423b87e60a720fcc26116e5033622080cc83df00cc370418d89762d9206dc69b01b505e68c78179017236040b0852108de06340fc8d86831b0ff4181411d88de168c022806729721034aa094ab25e2122c21984db08a21b5ca0e86f52195006e0be80ef0046012c00d811d0a6a07bc25385a308de105c36a848b2ab6103c8f4818c83df14d42d1846f082e1b5466d848b2ab6103c57b812b0b2604cc055411d845e0114351811d0b4611bc20b86d52972486caad81092006044c0958f6707e23c5409983dc823b11bc20b921b1fe9006e0258023008a05f407786a3003608ec2d1846f04aa168c01c83a9089211ac04f86a303de04740a48263200e40b47b595550cc24a72131c4a7075211ac04f83fd077a22a445a831b201234547b141ef837a11bc2d1804508a21b4ca42914504c207ec20782a902124d5c2b181ef03d61a5c5b9833d06f1047601c844905a2098c8038f1907e205d408e82e484c71124168803908d6027c1fe8537094a0b9445b8175029a0c6c7b1423b8892011435185a308de08ec0a495611ff23d847f8851d2a4a0cec7fd865f08a21b4c0fd840f055206f41309485228a2c8c2c9932716e607ac1a1829f086d08ee23785a30a6a011435184c31e1e04cc11d825580ce098a11dcff90b4611ac3518ff10756181c18d88b7104e5594129823b1896164c20786d31ff61124330811104ea0df200dc04b02fa03bc01182650072111402286a3037a006cab08161203a400c841831b116e22acaa383bf203e16f4130866d0c65006e23785a3008a1a8c18e954f00ce52e420695412956339c97884990866136c865801b04a90c7622281a3084e0c7416841a39e2a4074801908303450c7691a83ef0607059c17242d1a01240b478d82d106350b9601c8111220a562c78c426584d609940b08ff484d7553c7fa42659fea3fe47878ff1084e00d418d8ffb116e059c41381b1822253720bac661094e11041d4846b013e147413c80c502ea217c42088e10a1105f603780ef004611ac04f804b02fa0db40d8846b013e09947088d2b00ae01bc69593a71166208c45788c9107e22c449388a90066168c25384410752386c23a826b02920624296814d27e237642c2800f099a045c3db80830a2618bc314859b0d664b0470e426b9a56327c03786a31bde1474042885f1bb2197c3308e1d08a24514130830306ee3fa45b9949904d5099639c873e836301bc1728e111c2634ac0d88dd9029237bc98f826485cb384470d8e131a563f2c18d417d8096008c0be85e300ce11d402286a30b46098e2069541295652e497895190866136c865845104ab507436b417d809601bc29a80ef004605f411785a3082e1b547088c9f2a32026420784a7031b2bdc0958593015505f6037846b013e194c7088e1b1c261104253831b116e214c4558537250e0ef470e8dd9000a05246f78ca1259903be01186a3031a54dc077817d04aa1a8ca9b8769089a012c1cb8161083a014ca9b8769037a0d6420982338256485c3ab877282fb03bca9b86a31bda0e142268733029205846f685a32a6e05e418e826308d602e46c38d811ab6112c17240efaa6e1a8c0be82550d4654dc3b480ef046610760bc80b91afa361c6c18d810896193a119c23302f10c7620183f71af908ce05c8d7d1b0e352c18d844b116e209c0b386ed001d03be02986a32a6e1da40de835908264ea417c92170b7a17d4a54831d0bda13143808497005249cc35180ef21a219a4119431d8d464ea4a5485bd0826169c0b38233883a0c741fb8232863b40b418e8f18883b4024788831d8cc2044449942339ef20c743038ab682fb54dc35185a31bda05f429a8233070a02e420e44a588923c6c78c8f1105ca52441718eee883b11ac6be8d8507ee11246c28d871a960b9401a82c107375244007417d9bda05f41cd86a32a6e0e121cdc6a32a6e1b5a0bec6d3009602e4237844d03f637b4a9b80530d460e6c93092670b7a17840be80b708390e6e6f6846f089a54dc202839b16ea16f420ed4171b0a361c6c08d7d0896059c0888cf08737323c2828d808407080c3d543978dca1bac37384bf172d0e0ea9c910b16e90de62c9843683e707bc96f81f2862711249f242f18892198412d9258831b008c3519537031a095695a8384831b54dc03786a3031a0954178818d00de0954226876e84ab)))) (q (q (ReplayFast.packedGroup 6 0x6f4993837f00ca445209ec6a30152004403780a301de04f401141758cda0984a429145037a4c9c1bf85d8827b02a419b8ff4802305d409e8011015205f4051806f094e0b4428d858d1b0e0ffc01981f685a30b440bac011015205f4051806f0882129c1d4846b013e19849bf817d240204f4008817d02ba02a4051806f003605d46c1425f876e17ec29a831c82eb3c5c7d7803302ea0c7c7b481571fcd04f600880a902fa028c037815d00361a8c02094a1029651fc09e8feb03de0cec12f83028677419c3424303a90e238445a85c30b1a146c7e68f391f0a03641c541ef9e9e3e645c183fd07e242cc8339088827b110425383a908d6027c330937f1fce04f428e8f6882fb05f40f791b5060507be0be80a90046004400d86a303de0c0c01c831b204e182c804431b808a178c18d430382fa38720f7c17d0152004403782d10353111480f954f201218340b08f1a82fb00441d4801b08d6027c330844302fa06a425381ef26fe161a0f7c01102fa06a425384430cc20ea400d846b013e386428d858d268e4e1c454878106324e9c69d86d51a6906a6054806f017206a40b08d80835302a403780b900220c0c0f784431b02352c30681a8860702a403780b9002202a40378d811b0a0ff42fc829f82ce04420f7c0a900de006c2c3417d802202a401183b70036011414f8535094e05f436a84170bc608bcaad921721c604ac082965f09861324015417d8a6a110c33083a908d6027c351831b02fa146c9a3888b115222e418c85c3200d05f60f7817c853f02a4011801108860ea400d846b00de0a7c36a84170bc6556c089812b020a103c18185910e1e0cec801814f1ec50cee1f8860d09a23c542d38c188607406c8028f1707e212ac0a783dd1ed10a7e054806f0046011400884430cc20ea400d86a3063607bc139829f0606172c2fc8365022222a40a988b52bfe170c7b14303853e058480e429f815201bc13984430606068a0c1c4430b86183445b81831e3109ce1fe83f1200d07be8128429200a22dc0c1c8ab2a8d05f671e8e5d0e36048602d8cbc802300447fd8011015209cc051806f0a6a057400d804d029605f42088ce928c617a42628493053a04820bec5350d460fac090d02706764022008c273024200440b180a9014601bc0ae801b1af63fdc28d92010cc211ac04f81ef1e1e060c0074011815209cc051806f0a6a0574090801b009a5b1c88e814b04a605f42088ce928c616f42f484a1098a124c14e86d5088e1984235809f06864dfc94c83ab002223a447088e50d02246486c883d2c92249414f8efa82fb09cc88e825302965b1c05480a300de14d40ae812100361a8c1f5833d02fa003a19ec4471aca35f4a928d8484e709cc05480ef1c2109ce09080a902f303bc8c7412182f2048413986d520ce052c05480a300de0574168851b0b1a0cec79c8f850a06424a19dcf1b06723db2168c01b204d09ce0908179029602a4051806f02ba006c351868504e641cc7978f7b06724162139c15d02ca09ca090c1792942094c020947f029602a4051806f02ba006c235809f0cc20cf436a906702420cec04f90551eee0b447f34121888e19849d482f90b7a12841a19299024223a21a1c4471fce1e1c346891721fa0c3c2a285930a3a3e7219ec0a902f2028c03794a1008251fc0a5815d00361a8c342833d240217ac007433d888e1984129801b27520be42de84a10d12244448b88b521fa4a642144179815203bc0bc8ffa84d7105caad417984d602a401180ef0036027c0bc86d5082e178caad812b1fee0cee2c684470cc214d47f881330a82103a0bcc0a90046011400d86a302f20c6e20680672a8252aca5c83c1012505e61358447015203bc00d8ff70a3605e2135c0a901de3fec05480ef04d60ade0b38ff484d702a4077802300de09ac00d8ff7056e1b5420b955b0256003c78781a5081d0ade05480ef056e0524787800f1ff23fc43bb82ce856f0adc28f8f60856f112c0bccff92a4a3fc209ec44108d6027c33087870ca904562e9936504ae576a00dc11500361174237814b056e058c33683b480370454a3883ef0036052c0ae813d0152028c037817902c63fac18d93a7115e20fc7b680851e350c6e6aa8b831ad105e608a81630cc20454a3883ef027a02a4051806f02ba006c0a58441075211ac04f8179274e22c4454891910be147418d800e863b1ec419d431b88821e1caf5868b04a644a47ab41799ab6198423582791a9504f60548115014601bc29a846b013e04f40ae94710296102c20886d51fe23fec20781331ec20eac33084470f02164c9e6413d822a05e40a581632402057405480a300de14d4235809f001e0c6c7fd8f0f026607bc7b08661022e147409e431b8a6a1a8c1f5911d04a605f47d9902d1e3615ec804417d80ae11ac04f8661088e1e1c3458911122a22d441e817d05ca0c6c7b5417d9e2202147b14179822a006c90081792d8e35ea0bcc01b1b0e045400d80a9014601bc0ae85350d46111c6b78d7b1b0a01f42e683eb282e33c46be4115867a1b4418e801b06b602a40be80b9063a05e4054817d067a0d34228846f003604546ad4179867a02a40be80ef00361b440bc433d815205f418e8445003611ac04f833d06860d841ff8d870cc20db40a48d5b0a3a19543c081f086db02a40be831d00360d841ff8d87067a) (q (ReplayFast.packedGroup 6 0x1b6c70c4087aac2553c879840d04ce1bfa015c02b1b0e00ac04381830ce600e40ed8d7d07e20b646c084a7019a04b421c41db8352360416884a7087251f4096c111115e04b416041a9889e13da0c1cd8308d2027c0c18d81094e0d0c2c6851b1a960b4401c878b0f0e006a0c1cd8308e2113c144820f0d9a356c28c835b02f655240b08d4a8057021c0158471008a06f410f81a90306061e2d186cf0072402480f840f08ca016c1f884a7019a164c45484e5116a157c7b64183835201140de821f00720306804901f0c16409a015c087035201140de821f005604ac0af826b0d9e044434f84fb203a586c803402b808a06f410f802b0d9a09ca015c4c302660304366947d115e43f42d18045037a087c22286cf04ea103c01587810b260c3a015d0031e2a119402d802a81831b3402281bd043e19cc23880c10b96060c1b682b5176a061c57b8519041d060e8018183203506a602281bd043e19cc2388535089e0a240b0921b0d9a083c0fe83ef0a3206a40de8187807211140ed92e9030e0efa0edc445115222cc86c882f03b6060c78b8f69244246ac129928e83b73d8c7889309200906a60d4902681af129c2558f468183027c78c901d204a02262348342810f021c69b86cd037a011410f87550112395c7208cab01820b6c0a48feb1bf2127c72f85a30d9e39b413a87b10ce2164c3c28c72818306f4022821f0eaa022472b8441094e390402d84651bce130c25b8e5f0d9e168c13a802a8113087c7208673089e058436686cf03fa379c7368e5f095619c41aa40879a5606f4022821f010e1b343294087810e04ac1358087037a01140b0815f029204ac10f80890b461b3c13a80c108ca016c70d87b10b96385c18c8bdd115222d41ed84cd155a206c8958ac518f6142c63740c19c7e38ec6f885cb094e2f7428e81da8113035c0448e531cba37d47f384a70b961474060408980b60de40448e5486f3170c45b88ab0632385a06bce3f1c76190471185cb094e03063c381da810f1b340de8045043e110c1bc84c317860dfc1c285a30d9e09d41c5846500b600ac6f28de1258637aa015c045037a00f497488a9115e22d441f83db099a2ab4460802b010e00a406080d6871738fc71d92c31c890e163398e531bc6397438d85cb0a023f9c15a8bc507a637d21bfc44306fe18342e18de51bc222dc455831886ff38ec6ee858d0c0a4ae471182b51be10de60de8045043e110c339844f03fa3764709860d1c31087e2388067081a10c418e82e72522087c15690da86ef1d2429081e686ab170c9aa902a855b168c21983548283050445b40e59a1a1014a31872901ca131438082ac85e7012c686840528c61ca4026844d08e21314074849505e60f921b6c11109b90d862c981f68687146c2c684a70752111c09384b30cfa4dfa1a0c3f718ed018e03181e2843f550410f94aa867b004480590211ffa40a425b8f1c8677004472c8de91c6a398425b8e42863b103495842f38d6e1eba16dc673178a0a4c06342d98d9a106491a42d38b3e148491894c885a31b341ad42c7889e0b4a15dc3f107fa4232159c4d103f50a26238844f05e5099e1db8c1107fa1842072c04d1a1a0394a01420b898a12547034031806200bc6eb4107820e36fc1fb8da483f70f6c45d88c90a2901c603880b682af055c6ad41bf88a219b43d7417d88de116a0bcc4472659051e6cf8d9a80e3101426c8070823f0fe42019086820f0fe4201908a81df435c08f40e9880a1134a0185790795037ea9b805308da10143b4940317661412064d30b05661cb4a2c4071a3c64982011c46f03f5004603880b90021006e0af800e80231a8c054801b002201c405180230192037c0388039020e03a4305858d0a3602a4051802300221a8c8a280a9290a0dfc144820b0cc6068c6a58d7d071611b495b40e9815201c4051810701be008c224801100361a8c6c1831b0da2051a06fc0710172037c0548071014603bc6bd40df815201c405180230022006c35180c9002202a403880a3037e008a06ec8a928f901c6008801b01521a8c0bc80710193013c228866d04c252148a281bd0aca0dfc2b185df0bce17c43b38289293a07ac16c82db058e082c06e80e90192038c24e8483280d01c60bc8011020e037c2c6851b015209b407780711c2237641ff838a81bf00440bc826d00363862038c01101521a8c0bc826d00e2013c1309485228a06f42b2837f0ac60a240f5949d058e082c06f80e880e305e40838011003602a435180ef02fa146c2c682671a5a151c2368d2704c24514038866307d20fbc1c54267815200440dfc6a3034701141309485228a06f40ba8563068207aa0bec6a31c5e34cc6f1844106361b4471e874d1cba4a1c963840682f300440548023027b058c336826721d64474a95824f0da2052c5f892492ad60aea083c0a900de02e4083813d1b01041e0b080110da2169c09e80a900de028c01180ef0022006c3518106827b02a403780a30046004435180650d460044054806f0146008c09e84450da2006c18d81a30d460044054806f01460cdc01141479e2e09ccb368428827b02a4037813d0152028c0bc410788a219b413093e9290a45140de932706fe198c14481bf05b20b6c1638107028e17c43ab926b0f5e524c2718a9e827b02a403780a300460044351813d00cb19b41309485228a) (ReplayFast.packedGroup 6 0x2422139d4590b7a111c34f840f0d0e164c8fb4249800a08240e9815d02ca052c1249459226a49b4703424982ca1b341244255800a08240e9815d2d8e032423881650d9a0b5c09a86cf04aa09cca384255800a08240e9815d2d8e03240b284710d9a0b5c09a86cf04aa431c139cfad28821a7c0078dc71ee63c5212ac00504121b340b281d30493052c2e08be50a66381a104c6cd041214d400286cf044a057426181d3049217ec3d884c302661a7c7d38ff90b9a315a124c4a704bd06ae020831d03564f82112c163000908260e980050d9e05742078163001e1e0c0b284c30f623eb478a8ff502660a6c2e98bcf2616315a0e9d201000903e62548569010902f625485ac80571e043da4005800a02e436680f8800b001401586cd1bda361c07c80b901f2074c05e8005005606342d18ded0d9e112c23d809f081e36146ad8d7d1b021d14a1b851d075611941fb87810b2623a4470885f11ba20c445a865f0fce4fcca0087b7099a180c2c196370d9103e605e80050056168c6f686cf01f211340548e1b1c2e1d1468e85930412447ca798383184a2d3a104ce171a3a31cc3d88249046e30945a641d3800a00ac2268732831b1134104418389520cc4ab240c18dd658ea05ec005017a00ae060802b01723872060c02b204e1b340158005018240246c384d12752104c17c86cf221654848169551081d03061338d8680571b3401580c1000a060c802902507ee161c23890250826087c36781812036103c3a287810449060622680470826087c09a889f0302078c0a48b8e830700ac060800501721b3c2078591030635f46c284d107ee4fcc0e988b71ab6238c0a7836b1b01060e367840f0b2211c49d4841305f2087ca6785bd094254840c18781071a23a447088e51232230c4638687022209640c68265068205ec7d882b51ed5063617c93a90e52337c1568fa883070ecc80e92ad200500ae0028183000a030401582670b0d00ae06080b90d9e103c015800504ce03046c282550d7e06346b78259021d06363c0840500a64984a0185bd09420e3447489190d0e2ed4088402b800a030405c804b08ee10145d9826708963604628814f1a9606346ad802b1add099eaa7812c81831b3406041838c1e0952060ce190306099c13986cf0eca16346958e130182074c6ec81491bdd09ce133800508260be436794cf2a4209ca156ce0705b63e92139ce1b081e384c5b3955084cf060c29a800508e21014367812d1a5614d470d840f1a3a100c3a28225046e309459794f316590896226838324c230dc2fa8202825b012c09641838d9a060c70c421f8826486a0c1c0050306087c70b87650d9e103c709814f0b22074c6f7421f98ba385a0c6c40508e2014c9c885e1031a500a0c1c47108260be436794cf2436396c6528e550e8a04b471d9521255904b6023956101d25502087c5cd238903065ce80d10952045c22c80c10a1a3912060c38d251655d2015c2592635001601580c1231e00ac7fd81830d9e0304015804b000a094cb8a8111008a06f415c90e723e2336ca148b2304fa08940878900800b00ac06081830d9e1b34096821f1fea3fc423885a31ff2103c1fb8745000a209441588b521fa4fcca1b84cd27e23d82002c7810b26559478781491ec21474a1b94dd11d2238400288dd21b222d409c87e727e605cc3db84cd1201087e02585a308e2019c2069541295610c417390d1055a136c35f90db0d4e590caf3412d83061b3caa7812c83071b340158ffb030600ac10f8ff107ee3fe204dc5910135087e0c180c10056099c7fa821f1fee3fc424f81491ec1087e1338ff51fee112c7f893f5116e238c367821f02660e32133c1611fee3fc40a78f0f15b63d8210fd05d06963cc20c1c0c10056060c7fd918f043e5584aa084cd1fea3fdc2c68ff71e1e4cf4260837d0221087e1f781db88e2486a0c1c0c10056060c0ed90f3231d076e0ed918e83fb43fc2aa41dbaac210347fc86cf030f533c261840f0266529a0c1c0c10056553c8c740c19c2200ae01580b9018103360c180f881833874366802b07fe030470d8e172206172c25388b1115e204446486cf081e1d14aba807b0c750306238844f1c36033488188af119222c440885cb07fe1b3c20787450b2218ec03d8517095605846ec408780ee09ba015c02b010e361c01580c1010e1b346b78d8504b20e9206bc44f03f903060158d2b010f021c06b81db043e00e423881870181087e22286cf08e2486c1f786cd205a40247d992e3115204b445a85c3204d076e06b95612a9e43cc20684c32cea17ec0ed83fd2059076e62d8c0e81af021c06b86cd04e6087cade847106ca22a445788b521fa099c2d186cf081e0b04232805b07b613349f882d106ca22cc417803903b50b467d694371ead0b067d49007200609643c084fa84cf56f41b288a9116a099c2e1901b1f5e09d62538ba884cf0d9445790fd200a521c801421f8d9e04b401c95bd08e2486c1f78365116620bc45488b5043e170c0ed8fae843f56f41f78365116620bc01c8fa903b70964a6e40d7810e5584aa790f3081a17ecade81db07fa3ec406b8ba883b7130c0998c0e810f021c70e41838f024872096c44f06ed021e0438443025a1b345508653077622c4457891921fa385c25386cf0886103c68e85932c5658ba096c471089e37f470985ff019b))) (q (ReplayFast.packedGroup 6 0x14008954f0da200ec039c2bb0412416a01dc00500223c74aa78073004a053c213803a80e70594aa78025000a004471a8de91c860fc40a78dfb018a1af42138e6080af0014008902100ae03940128167000a02a40228174807700ec255828a80af00941368005002202a419b8d3880770014008907520b62b6c7be4025800a00448198073000a00440ae8f1d01b2015c039803b004a51c420883ef009a052ca3f80050022045c074902f1ede003c36f8fb481d3480403940d9804a00ec6f680bf800a00446c4403b804a01cc0028011007602fc0ae814b011203647a88f3b1df217bc7a540d9800a009403980bf02ba02240a580e8811301346869403011217a4b79829c817f0594039403b804a01cc0268005002205940ae947f029606d4a9b8ce90b7a00ec7a88ef91e963c94785858d026d00ee0088005004a01cc05f81b50822518ca9084a1009a33a42de947f02ba54dc06490d504a6052c0b280d9088e08cc7ed8fe71f3600ec14d87870ae508ce00280111a0208cc19c86d51f4508ce36a909481b3001400890ad210a3e4c8268fd909a20364a0641b580e600940a5815d0022001405f8165036a3d4479d8f551df20d3c7a541b5804a01cc0a58011000a02fc0b280e9800a0044814902120160ce47b740bf809a05942048c9702ba343404480e9053901ce0e9807301c902263b4857c80e7004400280252752104c03980bf000a00946f693a908260be41669521011201cc394878d0466064a05fcf1d025602fa0c9c00500223c72039c005002240cc0c98025011200146f680111c3e0444002801120524cf40394193804a0be49d487290112034426287010c0217b42de84131bda001416680470022064c3c686d511121eac1628399029a0ac40da844b062a0d7c1299221105a246412490ad254e42e2124c00500224cf498d8f92836b00140088e431cc2396419c8dfa8327009417c93a90e52022406884c5092e1c042f68413089a011c90b81b50b56064c24541b5804a54dc00286d6832710d40de949b04ba00a45f8927281130094002801124063c7400280112066009420985a7240600141668ded05f254849d4801102ce064c393826f0492022432581b51f690226008800524060b3422593a90b7a0be425083af01120fdc7d886b9209d09267218e611c16389c55e86c68327001416680112a6e387c0448193044b0fdc8174193800a02ae008900a811337b400282cd001e098cb2e82ce804f112c9104025832600140089033004e00940ae800500223c740399201000a00440b1800f063e3ed2013c165004b074c072800500223ff400280112066004400281d3004a089412a802503a60894124402580220014819822503a600941fe807300ce11b4218840d2ac2012c04485a32a322bdc055402583a60014ab08225004e1de4139858b0b460c6c14680730a360092112c1d301ca00140088ffd000a00440b0903303a6009caa78779000a0044112828d246a105c3d4811109f640ba146c005002240a2145d47d115222d4131c0050022402c9fa9028804f009c0c9420987ee41e20c9c00500223ff2013c027000a0044819402783a6009c00280110412064c124825584aa098a135c12b04d5098e22283a9000a004404f900b204211942539555115222bc87e81491ede147421c93d30a890926002801104aa0014008900b1e3a4084232958502224a9413c814d1edd064e0e9826303a6039401381d3041211b414583ef17660ff4025848b15ee0924055c005002204cc810902f032602aa145c02703a60824131827381ca11b40028011081a122c8688af71e3a04cc81095851752094c8a18fb484c755840724249804e074c104808900e5082600280110412092412ac3f12015092622782490a420a7c55742498412058400280112052089622280050022402c3068f1c8413553c07241ef800a004472c83f100b611946f4803d250e22a445788b5107e4fcc26693f128ba37ea0e9c0050022387a013c0050022009c2d385a30b56074c7fe8011000a00e403981ef216e182c84841ef894e001400881ef2aaa402a0f7c005002222bc87e84f5081d074e00280111cb238d47358e611cde390c3c08262804f168c00880050b56169c01380050b56122436b94ab0c8e1322013c02701cb001400880b91b1102260028011013e40a40448f1c80e700140089020804f38d469c83ff1cb238d469c8e6b1cc239bc2538033005500163658004804b129c3c5803f00490016002807302ba11c401381650d9a5b1c0a58feb05e6039490081071e363ecc6c38f6d205a505c3a540e582ca057409a911d2752104c62281e10991009e00286cf02ba01cc07285a303a614d401384c302c608220e9c073000a059480f40e583a60014039824904aa08947f58ffb02ba07bc0724255829600120f7c14b0356057418181ee8493074c002815d00e609240b18feb04aa41bc7a48fd721563e44b3a803d062109560b28004849301cc144901e84131ec434f921f081d03967fd8d87204e3c6c1548f6c80e70014054815d08e2114c36781d3041201343668165223a5b1c09a82d701ca094c064807304aa111c12494710b460fbca208e070a32003c3c38273094217b4687828d0a8a1c1447488e1123222d4343868b08461994008840f282e1c942c983db28022f545a784cf0516) (q (ReplayFast.packedGroup 6 0x4b636986d1299e1144a8c86cb000a159c9d494a90d321a5c10f9001081e404c3dc8607049a320464187e10fbe300c0d68c7081ff009436581fc804b02ac03381fd000a40540968057000a35fc330844b0d4600d4002809f0346082401282cd043e403c80095350a36016c41294dd2132094c08580ff02f5068e0028e9e825b001409680ab00ce405a096c3ef0076082400290150cc2112c02b8035000a403c7f9821f292204b40d1814d1fc5087e7f98ded2021082600292352022486c23881fd000a4054aa7844b0cc2053c0d1c00520023d941d58c7880af00ec1048057082e1b540d184450752001480a840f0cc206947f1821f029a3d9463c90110b4654648688af72935087e80a83b702160f54499405783460edc008800502f640542e581212002553c02b900f0216467a090c1212a8d068e1db8011000a11440d1900f0da2404c11286d32a32103c10f9010844b00141f7840d25c2189c800421fa026146c2c7839107720fcc7d580572001068e1db801101a202a4aa786d10346084e00290012026203c7d54209876e00440fec005202d07ce1f9839081df00dc12c85cd01de02920f7c3ff0e41078689e808483a7147c10241b58eea43fc18341b3889202741d494db274d066e08b83f9095a41aa0c9c1fd0ee906062249388827f0284172412988f201b426992eb21762e3c1748480821f4b742f9805306a209840de81f3018f013c10980690725019e0088067018e19e40948174821709647d5409b9f5635fc10b901280cf026c008804d00ce19ccb74847b0216031c33c80051f5635fc36682372026085c0ae947f0d9e3c4c0648fe305ae04fc7b9406780ce043c04d413f8cf22b3c5eb909e821f004402680c7000a403c7d5901128fe1b34367807d2026043c207410b818e19e40948010818f00140088193027e381ca9b844d08e206f4029867904ce06049d4841305f237b436785f5242e066c24a84c506b20e0c101804b0e46031c095810b050209f436195e10222026416f81e116f6348a0c9c005240238520c0c471043d05ee0029012825311c46f686cd0301047612c8d6e818f439c15a85328023031c00895610251031e0028ff3023a031c094c12902eb001409fc0b91afd031e0029001002204ac02181290cf20574002804b19c605d409f90130c92096408880c71f5504fe095804302ba105c09f417599c6012c1f783f30132590c809822f0b3904feb21888904d612d2094c01102ba026a08ec00502331b2c80a40e9957a2dc2072c3a908824932015ce1d2206386a008c6cb004a02ac0028f13002202e4366802b000a035c07285cb1c2a052c3678f65081e14743c083a681cb12bc2218e4b28e2052c36783ef1f12429c970851d0f024f8a06bc0051c2a0594807402b81b200ac00290108057035c00880050d9a039425786cf0066404c20784010055035e00880b900cf059404d40118076009406c80d70022019c002900080cf001480a800500ce0b1c80786cd0d9e404c20783f30b9619243c092a50cd5019e00280e9201e404403386cd202503a600286cd20264044aa388a921b24c241448f6481af004400280d7013603a47a086cd0232001479f8f3307e64804a408f030b2e3c8a08cc0051e7903a600290150022026c36680d701d2130c36784af008251fc900825e81d31b34020800528fe1b3c8419047213e1e0c38692011fa10396002900e81af035c06cc0051e25035e0b280051c9a00f422784710752001404f84430ce60a2410780d70a3238e46f98e4900b61b34062817b2d22392c2e583bf115220c486c880b283206cc09f40118076009400880ab800a4052008c011015643cc002954f1e2656f400280d904b2467c80740d9800a3eaa055c03b0356026e0028e148023004401d40739ada1e0c6ae40678a3611141d485cb0cce467c8e9867f19c222a201dc0051afd00960028ff280230114a5c831d0252019c97894ab2a82012c865867305021aa48ee400580e602e403980e50156009401d809b00e6001400882f91bda12840af90291f6a408408c800e815700ec04d807324060392012c0250076001400892b51b11026e039803b004a026c98c80e4813701cc072809b000a0044112803b000a0b34055409b807637b40028011205200440028073004a00ec1668ded08261b4c17c9521299e026c06c900b08920d2c0c9409b8076104c01286d3299e37b400280110b4e40bc814809b081d03668569085215e0dc485840bf9e3a40bc7da800f0e963dba01dc03b017201ce0398025027a074a039c025000a00441368e1e8077001401d815d002203a400280111ffa0364039803b2ac200940a486d1017d01ce039803a81b300ec0ae81d2817f0094002801105760d347b74073800a00440b09020807700ec03980bf000a00447fe80d907fa00943688005002240ba06cc4a701b248b4224800500220ef445790fd1e3a11240128451000a004408e93e5081a546481440d9804a0014008817525de03620bac1ab1c3d01ce01d8025000a004413680e9004a001400886d100ae01cc012826d000a1b4402b80d900223ff408ec535004a0014008833d069a1b4c23785a302123dba06cc535000a004471a84410676390c23785a303dd015e08e831a80770014008902100ae0014008803b01b203a60728d3881b304f4012403b804a) (ReplayFast.packedGroup 6 0x3422381ab0cc20ecc0a583a901fa0b1c1b2846701424dfa07ec3a908c60fc450f937f06f209e41ad40d980ea059400681ab00820b7c1a8831b059a052ca3f8463074e0b9c05080d880bf5284129867901465b1c0ae947102ca052c07e806f0daa06b43c385a90a3a146c1ad405d91ce0c62005c46105650026268846107e2129c2c6851b088222a445788b51186232487e930307b209942b5850f0a2214f4004800b00ba017c1ba875d0e0e0bd4a9a83ad111a16c437141f78a36188c0fb42eb888e3942002c00505d5086e002821a8767001473c43af800a32da1d3c0051d110e960028d448177001405d439b800a3b3a1cbc0051d850e2e0028eac870b00147534383800a34f21bfc0051d490df60028e7e86f3001473d4377800a39c21b9c0051d6d0dc60028e8486d700147414365800a3a1a1adc0051d150d660028eaa86ab001473a4351800a3b1a1a7c0051d910d2e0028e8e8687001469f433d800a32ba19dc0051b890ce60028e8c866f001476d4331800a39ca194c0051cf90c760028e808637001473b4315800a3b8a188c0051d5d0c3e0028eea8607001476b42f3800a3b72173c0051d690b960028eb285bf001475d42db800a3b12168c0051d410b360028ed0858f001476542c5800a3aa2160c0051dbd0aee0028ebe8573001477042b5800a3a8a158c0051d710ab60028ecc8553001477342a7800a3b4a14ec0051d810a360028e9c8517001474d4289800a3a4a140c0051da909f60028ee884e700147724263800a351a12fc0051a81096e0028e9684af001476c424d800a32d211dc0051965084e0028cac83ab0ca41968a8c806b0b3c41288b5105a249c48c803504b6112c1fb809d0cc21bc423186072d7a39449969317261e473c355875f091e16fc2e48373113505fe00286611ca2217c1d48eb8818700340909235000a05fc20781d501861b5475540c3800a059c0ac8dc5000a187c7528ea90d46553c3698ea31d5a13441fb86070222030c3b841d5800a05fc2078ea51d52119c74180a10a3e1b54755954f0da6075475182131d59089e0888ffe8427112c1d5866129ed05fe0028ea52a9e001475485910f72119c75184d1029e3a0c050851f0ad623bc47888b9262e3aac0ea86d11d5a112c0bf41878b4e5992090c473243500360028d811d4e547c7fa900f001a407c368901d07fa0484abd86d3030d048620680051d4e003480f86d10d4657c490396052006403c94284730da64c4c2078e9920361754634400d800a3a9ca8f8ff5240e09c40068417081a40740909002801b0014753951f1fea0034abd8041008a04cc70b8ba91f5907f60028db71a861644a0f8db283471344abf9302825b12246104115a40e4a14239806108a6528402093db02ba0a9a06bc61d2a9a3bca012c02503c5004628f8d60800b001400880d681574a0c2b8409f8dee19d495f40678cc21542012c3d7004a15fa032d2ef29023faa01dc6f90a560094113857e804b14ac3b681e2800b009401d80050da24052012c213007600940028255214500ee0338213000a00ec02dd2011f5500ee10980050076016c7f196c71fe5016e01d81c50cc211ac109815d088e19e401284530a6a001404f83230f0e016c03284a10986180406483cd0156590428e851b1f1218e47c340ab93e60a6c7894065842600940028ff328c61044809405b8296084a01dc66108d6084c0ae8447000a027c1268fe30f0e019408a851d02962f42012c0ab0076016c2328213000a027c0128067025a0fbca3881a320c2058c11d903a8347084c033812d07de51c4330844708a6001404f804d223a0f2c0a582530b7a4cb44888e512a6a068a033c06703f904b6109805b088e00148d388b7122604b43c3824d1fc504b6330861f2c5a1a2c129911d2252135a012c21302ba016c23280670cf2001404f83f3004a04b40a581631f1a2e0c824402587e60094aaf403b8156019c109800504ae057401d90811e66414433085cb0cd61e1c0b190428077084c00281ab00763fcc109815d000a172c2008f130b36058c7f142578156084c02680670c3e14d4002815d029651fc88e83eb04a63dfc821851d0f0e03fc2d440ab8156084c12ac26d027909360b1821284930e3c6bd423b8c0e146c22386610f0e39440bf88e1116e247c2a1969f07bd08ce08c9127220508964708911269245941c64213800a004470a41758cc21ac206cc51b08820ea433080d880cb0ea49b38064824308ec37841198b9658b206cd353035d02a62e991d280cb095cb0b40258a6e22da008c175000a04641db8011202e009406c80a92ac21b44032821281b304641db8011000a405c0128005202a5584002900101b2057c002810b02320484809866100723f8c36a821fac42103a06cc00502324004090826b2025009601280d8825b001411241198232001410f4119804a00147f98f1308264ea490185bd201e146c13390010232405c119812d202908ce0028119202e11240128f13013e394448880b902be3f8a08cc00500ce0462112cf4300ce3d020dcc51f037106a628d9556802f11b42028bb3002e14140d480df28f64cec33a8c128413113c2ac40b98892198412d90ee804b02e401241ad8e5e3f9a0d1c51d1f0d05ee08c901681ff10148004057842e3eaa012c00500ae05d474f8175004a03fc02b80051fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x5841c18377059e20b44128919116a01bc18880ef265a546c1a585bd017e0ad201bc01d006e0e2a00bc017003a1b541ac40bf880a4e42037c6cf002d00de3698016804700e40168d7a802f028c05f806f0096039c05f85a3089e11bc290820f004a008c213801d02c2005c0b38037024a0b6a01bc44f0b4614840b380310896007401c803702221f24a6e82d5105a20a42708919115a553c09f814304ae2474173414388964f3c1bb413f84c624741a140e78b46113c2378521041e00940118427003a0ebc1408161002e0df41cb814f02ce12ac19c803103de0e94aa780e6824b0cc40d282e480df007403740bf88de113c29081e30cbe083c213801d061e0aa40b080bf0227059419d40178b46113c2378521041e0094011842702ce005c01880e789c20b4c16a87c8817f007418e81dd02ce0dca051c01d070900de23792350dae102c16940318ff61a3a00ed41f009606442d2847d09a6065cab9801d1f6e0e1c91f401d8b4a06440cb95ed0432475423e946f022655cc9c08055003e005400e85890da6134c07387d12be64c4c2ad8207024a092c170830905f606ec9f885810b06146429584330f6e1b5414c803109aa00dc051825d167236bc7ea907f1f9242a2051c419014602ec59c901700ce03fa05dc217077e3ed2051c3ef04f2111c6be8d5b0bb63622041c3ef1b620d9c2ed8d60806f40b401b8163027d00c68ad83ef04e205c425080a3006240b401bcfb11c360274225803704b253744128829107a020c6e08e511b45020e0f58e51200d00c605d80bf184a00c469c8d291a5e09e405085b4806300c4041881d1076050c7278de91bf6021472c414380ce384a05fc44b017e050c07783be82873ed410b85cd02862d2459f84f1202d02fe6c4844b013a03bc84c8d708177361c7d990091f9240ca051c0a302c643549248253027e0a4c05d8feb04ba0f8c11683250c422c6c1998afe817702ec13c800f0f0e151447489190d1619846c440bb8176015c10b80bf077f019c7d440bb81760c942e68fbd00ce3eea192cb1916ae03d458540bb885608b43c3859911f620d405d429388360a4c22382790dba371c0418821124e49c481042939fd610ac12e822d0a7609e47eb8f490dbe3e4212ec33f1b0d08b65878b03064a2c7a09fd02d202640bc80e90071ed6003c3308463027d07ae85790a51f4202147aa41bba702007c00e8015049606440cb82190b121b4c26980e72626558c27086fd0daa17040b89267158651c40738ff91f6204cc8168ba91c3505c624283cf0831039e0c885a52bda11f407384d3032e1e44a37923d283a4e0400f8015003a55cc0cb81910432162410381250496480417d81eb047e097491b817081cf06442d295ed262611f42c0842d0a5614a4073804b172e4e0403680f727f5039e9c085a5032211f42c0842d0b061f0c1df85290a561b049ba93f12bda01a4035801f002a039c12792bf05264b5c0dd815f045a52648f1941481cf0974025946f01ce05c21dfc01529890ef620783110f720b1215ec5390ac20af447c8594877711242d043b58b1a0d1213ec5bd28f5017e02f92ef04f907860f087e30fba2d8a1d6c3ab08c24dfa18cc60124d9082618c83830da6507c6c141f59aa2353c0fa8d5681b711cc06d820886330eb41c1855b08ae11cc36983030baa0ed4351800d063214fc2d38d7f2cce103a1d6c3ad076b1b2c6c443ad870611cc36983190da235fc2078d850b1a097e3dc825e863335f4181c6d1230d0bc636a840b004a468c3a384e0859b15bc2b88519099a16cca49425f88ce13443039317117a22ec49388f30ad615c4212817326f61ad20bad6ed0c1102ae0558174832b114c2398195246e05f412380b483330024aaa417f8f92066418c41358a36111c728822482330b341d6858d023211cc369825682330eb42c68473059a095c36a845f08e611c423683ad0b1a146c1da833b050205fc08c8449060602741a88e5104be0b7c48883ab086a14d41dd8607110e09c417882e72936057c09a417f875a163423982fc8233112404e83ad0b1a11c423980390daa0eec18185cb076e0eb428d846d08e6117c0bf89111152046429c83c287770eb42c68473054d0ee617e825e876b11c42398281035a0c0a1d6c47308de0b1215cc13d035a0ae2166c46f0b1e11cc2c982cc874f110c2258e10871f3ff47f98d7b052a3fc21bcd0091eda40546c385c520650dd6230846720150bd617a93031e6e3c0410b8d4e85eb0bd46a941a388c2068a1b2c38701d50d6e46388f086374e4c3e78319870e02d217acf4d042e3c1a159cf191ff2561c7b54279801a36d20f0cb210faa2c7a0e2c04921a904f609e826d069504f60e2813c835b052c1b581ad01b2017c0ae838306ee0b4407e837e835b0dac1c780d90f0e111c330911d04a61a2c06c8787009a147405084471222245c72890fd0a8a1284a0182b482f3447412984110b5103f60f084b081b3028c037405fa402028c03780d90826431c2de94a104a605e448b90fd00bd036603a866102ca00340ae80d901fa528412983770cc249f207ec2df066203f40b182e481fb12a422394a104a61e1c346891721fa151428e814b06e103660ae80d9082e0b442e5835881b351c40b284c300ea003422381ab0cc2036407e82b105760cc49f2814b11c24c441b840fd80ea) (q (ReplayFast.packedGroup 6 0xa0c88384732b360a1405a818521920c84366894280e70edc002804904f236f46cb8d390a36008c0c9858d1afd00460088d7b02ce032c09083ef0236008c22280e500e6029441488ad1b624ba40b08d5681cb02240888d8680e700446bd81670196046c222802300e6029441488ad011200446bd811b088a04841f78daf25d205846aa4073829e046c222812107de0ea42278473000a198407289310daa175429f8073043e3f9a039c6610b4e05848e781f504ee01ca072c5f90cc211141d480051b72359c07295ff104a1dd2065c16718a9009e0028d82802305846a580890022009c6c3811b02b60442013c0110092020c695804b000a0274225812504b2360c6c48d5b1ade147ca9b80df1b0a35fc2d78d7c802302246c3814f089e0044013816718a5009e01388550196101409040cb9172012469c8d2f000a01246998121082234c498b8d34804f012469c8d29018a00146998473024231742088d311a5e34d4568827129864cd2008c44f013a112c013882d104a246486c80cb025a04dc0a880110251054601a8d6b1ca24cb413e8d5e826f147c6ad412d889600d40028dbd265a16f45ba83c71aee10440778db88253113c053865f21b2112c2398035255605cc2d391f90cad00460138825116a43644168919089602742278473006a001404480490a32148c29292ab02e604a42d3812118ba3dc418d80b107de10440258acb00aa059c008930304de324c5cb4129806a00146de8e51265a09f46d040cb889e11cc10785191ab646ac06592aa81cb365c8828d94800f04b4b334003888e000c00395d6806b04a42508d89006a09e40028d830a36119c0448d870cc20124695844b013a0e0c06e8d7b1afe163494c83ad11c235f446184052981037628d84670cc2112c04e83a900720394aeb9641105e22a40528683078500d60028d830252362423380891b0e198425080351af60ea40248d2b0112361c2258383000a360c0a781211ab60fbcac080dc806b0e0c0948d890112361c6448c8d009234ac25e8d7f1a96048462e84111afa36140b38035001d04a608d80050112360c1c18d871afe04a401181371b02130c0a1c51b0b1a04fe0af8193001d04de3668136825300140258383191e3af416492d31afe360c36686cf2a7236148c3840f02521d146be84d107ee3f8209bc47f0242566420c90d301621afc0c592d4825311fc00285930b2207f464a8cf6824b02246c3825304b20e0c8f98d6e8237012469540838112361a008cdad0022020a07ec2c3055503e623381a8814f11cc0f140898da2029c1c1845108e619b40f1808900da566c9ec8128811300146c180a71b0208246bd8c89191a01240448d2a814f08241c186d308a211cc33681e30b4e048436586d11b0a10640028d83081e36243dc838308e601b485d8d7f05d216443a2817507d902266be81991afd012602482551b0d01260b280f904f2111c02483b70cf236240028d830a3609240ae87871a9635fc0448179095235f45518d848093059407c8d890cc2114c6bd8d8101fa046c6a581690092003c053878704a629ac9008d6e823703f46c083831af64b8445790fd0236003c0d78b831b0606546ad411b870611cc2298d7b04d235bc2e9947f002a02c40b9929b02ad03f66c08d7b240235bc07e8d4b063e058c00740fd9af60e0c9008d6f0ba6114c1f793fb0b1605a40a8800f026e356a07cc38308a6028e14192e50ce6069c9b5407188a6071a00ec2171f51005e2538360800b007403882d1014604f419d801706fe03e41a6800506d605241bb40f987fa02163688358800b005c29a801d00e20b44002837f014604f419d844908a2168c23792e9069a22bc1b588c90da64fc4042840f099a0d643a285930a1d028e03880170a6a00741c582d101460dac1bf800501ce0ceca38815d035a0fbc1bb831125721b3c3bf40e797520d2c073837701fa0e0c08d83fd07e203e41ac411ba342561495c81110b260afa073cba90696039c084c43902be0442073c3fd07fe0d641358382814700741bf801d00e20b440a5833b02920ddc00b838b01ce56142578ba90696028c1ac83ff07e20e0c07cc5e30569039e00e814b067602fe0a681108147005c00e814b067601c4168838b0b960ff40a6836c810b168c296846f0312161424581e70daa102c0844071803a37b41c1801d00e20cecb63814b02ba04f400b838b06ee0dac007837f088e1e1c01b40719bda01c4104801d0da2168c00b8359010a0ad481b840506fe0d2c11b86d30806085c3c44085803a01c4368835901460c446f68209089a168c237801707a2546c1fd88b7117a238c41d88110da6103c1bf81090b261d141b5818121ca021425085bd242a0dda051c6cb00e301c40c680a31bda005c00e838306d61b3c016837f0892103c3c08593006e06d400d8376814700741c54071803a0e2c00e8311014602fc0a48017089200741bf8377095201c436a9537081e072c1a54071802e02fc00e85a30a5a11bc0c485850f6e11340be876d23ce5b4c224835901de019c1a58071056902fe2268733002e112404e801d06d60ad41bf851d269a39441ac88e10daa046a051cded003a0e0a037c03327c64a2201bc51d01f1005e051801d0226028c00e8017006e059c05f82d1044e01bc18840bf8146059c00780370222112c00b801d1bda) (ReplayFast.packedGroup 6 0xb7c1dc956104d6086c32482a6804700d40af8005007a0e2c0238535006a008cab0826b009a022428e865100ba0b94158858d03260c1c1fb85fc804700f41c580470002008c02a84a705a1015622480a5105220ac45690fd274e4a6402e404d800a14d401a9561029209ac044865106e1011e01a811106fe0b440a984a701ce0daa01ec38b06fe00d401e8001005a00140a182c4807b0dfc01e82f90942104c226809d006a0014ab082c5056a0e3409a88e50622231c366834106b100f620782f908260dfc01a8051006a001409595610daa16ac04c8bcb2a42174454f4035800a00d419d813d00aa00f41be81ad0d9a0c7201ec055006a0cec09e8047009a0dfc01e805f0a361634001812707fe0fc400086cd0356030c072405f85721b3418a405586fe011c0268035067604f41ac82c500220e2a01ac04d008e0dfc01a8001274e22bc87e844100aa4f94162405580be00d6023804d06fe00d41d9805500720d6404582c480ab02dc1f882b5058a43cc18880dd00a9013601a8384808f00d41c282d1008e01341bb405f84460002026c0351c0e019419d804d00be3434a0187291f49017e1bf805f00020b140cd82b480cb0dfc02f8001058a12a4224929911ca231c366811709520d6436784032aea103a02fc03505f24ea4394820a808f0b14168801f02ee0dfc17c9521008e104c226803501de0c4402f835506fa134498c863f1ef20ca202fc31105a203bc1bf801f05f200d49d48729098a125c24a81771a1e011c06b833b01e604f41cd84d1027a007c0bb839b06fe0be4a9084131ef209cca9b828b006a4ea4394860100ca5b1c14d80c90f662f4c3c286d500bd035e00f93a902ee0be4a9084a1008e104c226809d0892035c15a929911c2230c233858d0a3613441d6856b0cbe1a942418c6081df0c440d6833b013a1984223801f05f20dfc2508177075a0ad2072c2a90ba64804146408f87de023a061c1ad0735023e2c58119091500d604786cd0b4e00d41ac80e5275200040618113011e0014227822308e21b3c24582c506fe0ad420783ef08c2134408b80590e8a16440fd40e58b4e030c0028035011e11c422786cf2dd6122c209800101ca04140b2833b05fa0b1415a9031081d039601a808f08e2113c24583c5000a1b3cb7580c306fe2ab4182820e81b3104c07240c3811e00d420281da811f030c188808f0a6a0362061c0350826030a065c13d011f012419d403585a2044c065838b08860014162837701e200d418886cd06b2023c00080ef2a9e1b3c45782b5081e0dfc46484ab0681023e0478358806b032c1c5844306ee001416280f10752198413b803481e30e2c0b2829f067503beaa7837f250e0ad2065c0cb01cb04f419d86cb0091032e36883590d96553c1bb813d06761114002837f058a0c4415a86312081030e29a807501860c4205cc5910a6102de01c8003058902a61fe80390005022e1fe800281130b0419b824d04760a740cc82ac81071bf437484c680e70034179405d800a0aea024c04900e6020c23686d100ba1b4c22880050b4e486c162837f081e0ef40a785910e8a18248c187592226075a041c0490002001418882c5056a0dfc233906b117a249c36886d306b2103c1de860729760a52039c01f07090126000801f0622012403986d918ba0e2c1688167044d01ce1c2805d92620d62024c001000a007c18882b50db20e2c04e866108960b141bf81d3006b053c1b5401f80920c44233851b00ba198400f833b08920004016809d00e60dfc2c6820503260ad400780352a6e0d2c12c933d06ee311c0a984a106de0daa01ac67900690176000801f067600b4024805506b201741bf82d10806000a039c37f03660b4202ec00106220e2c024851b0da60174207837f052a0ad202ec38b0da60004188804900aa0d642ad8405016e40dc47f8237081e1ee41a5837f042e100c59840558da20e2a024c005058900d6202844d08da03c2013c1c12489007e18881ad027a0e2a000c3830002046a008c05d290d00060088083003e35ec000811d004e09e46ba85d306f6566c0a340278106112c00f8023000204740528829115a35ec6b780a9006a352a000c0012b56004413c801f1af6020c01a8049094e009c06e8d88809300146d58db11aa212bc06e403582be000200fc0830022007c02482710896362402a8d85006a03bc6b74035800a360c01a8053280635fc5688d7c80ab00146c18279089a00d49be84111ade0f2412c80510172352a024c44d006a01242088c1507910126008801f04f21134041844b013a00d48c390d3002a01541e483ef000a360c6c48d85011635f200fc44d08e600d400282832b364b943668285002a007c36783cf22c61c8a001c51b076900060088073009235ec08d808301ca02742268d81006a00140008d931fce119c0019215188e16f46c783ab1ba1000e0028fe701ca02e46a6400181ca36040008003011102e699e8d7e80071e1c330844929221a2c00189108113001410a8d52800303946c08449089a00d40029215188e01442de8d7f079202e42088911292200040018db919e23682024c0491a5600440398d81013a039401c808929ba11041d48005104a575c6c14089807203940088d81088200140448dbb014a20ac87e94871afd01ce0448d8700e635ec8d48d8880e7004403980490112))) (q (ReplayFast.packedGroup 6 0x29dc53885610e564902034c01f00421134239800502ce05340348243038249b40534069803e014422693fb082211cc36b83a102ce001419180212752009c11b87d1000201a41ab835d02be180418d88092df20b84192808b00f201c48098fab0b9a4052038c071022e13cc57c8b150e2e2e7a03cca7114e603d453e4071968e13cc53f4069803e014422693fb082211cc36b83a102ce001401094d706ba057c03480708043007c22693fb08224ea4013805108e61b5c0259459079e0054b7380b121a609ec010826f047e090405382e900ee4b5c0b3819d05c20e8c0028323046e1f441ab835d06161fc403c808b015e032c07a8b07160a0af458840cb962a2c4c15e8b20815f2d8c3158b4481172c245a780f5162d01e611b800100be045c081811c80bf017c53c4021800a007c0108473089a0f3c00a80b128b24fec2088051080a186c9d48027046e00042ea80ef020206740574021803e11341e7801521a609ec1388473016205ccb738019242a51649fd841100a2101430d93292752009c11b86d70fa2012c1f7800129c2460c3f887f701a6032c023832306be0c3412380e12ace070405382e10e9e1c0c174926b0a5200840758101022e022c09d88551172040c08e807905e9047657d8b51166a2c5c38c8b9e820708dc07180fa82033854085901481f713fc2798b3281d7400c80e901b2042407c568900e804308dc01080e314ea29bc53d8a7d03a214e4341813081c700040408dc70b1a026a010ca8f157229e454c8abf1582073c341875d0041038696b801e80bf017c53a40d386120402065c6d70fee032c00f8185039203ea065c01f0dae1fdca708b690fe24fec8c182370fa20004191816701960384069807b15d5038603d8ae681a713fc809805715c62b945bf8af2819708dc5368a8515162a0429c8dc6815f0a8480980572d162bc43108aee80d3007c0f48068804f014c05791d9004d01a6ad28809071202d2013c01f015e11345ba805300a24fec20884730dae101430d804b245606f499494e10e5a009c15282f700d2078c33b80dd0f662024002831a80d3125493584c4804f007c39682af01c6009c014806924a902be00f8473089a2dd405793fb0822014405a93a900a6021c11c82a305fe44bc8fe86d70196477433b83cd000a4b42065c1c11859009e25c84bf004e2542057c01f275211349fd8411010e032c11c80af0995032e00f844d16ea014c23980b1037a03840144087803e01ac10090d280e318049684051803e4ea4226800500a21b341429187009601c411b82cb04722dd426581851fca032c8cd810280e3007c2268c5300e2014c8ec4071803e01c4b09812680e3007c366844d0d9e047400f8473089a4ea400280510d9a01c436791870baa012c14380eb0d9600040698129081e048c5a680871745048e00f828701d61b2c3a2812d00f602048038cef09a23af4558812306022fd2096cb39091a2d4457582350fb604b2094c001025213c420785910fb202045a34129881e007c14280010b2233ac0408ebd15e22d84164826f0fba196c58e40d3803e11cc9d4800500a21b3403886cf230e175436580012026015c808840f02522d0c0698b4c8253007c239844d0d9e0a1c07586cb0d9a04a42468b5115d61f6c137812d86a62c5a094c01f08e6461c2ea844d0d9e0a1c07580d30fb22d1a069c01f08e61134367828701d6158457980d304dd049e00f8253248d049600f843d06ca02d208ed539023901c6038801e80a3007c002844d09120f2c66a801500a2434c35d80a70a9218049ec926c823b57d41e740cb803e19bc065411b8226103a08cc01f22b6434a089c43702261f7c3ec87e51811044e08987dd0fc63212089cc050faa301a06fc01f005a003c0258473089e1c7c6299015202e04443ba8fff104a3fcc45a80df2a364002082c16d0e3d03ce1fd8059013a3d9480881b9202903c62a580ef833a2ab2074ccdd003d039e268855d18c103962448c3881bb12ec0db4025803e11cc2cf85210049036628e934c81af112c9a640cd890a007c95185b701972e3c05340c98f9e1db417640c3a176007a05bd2eb003d02a61fd9170800f1ee41fc84d1000d002e02c800a814b17cc2f2823681173be47768ef51dee5ab4778408985664072042cac1157e1f5c54c4073ab0e3d92032c283003d017e2738a7680bb547c00f4055832e1382026ce451cd238347e48e6e809312ac0f74047954a03a201ec01f032e48d42cf844f08fa14841784035800a406a00fc01f0da2007c365804d003e1b2c01e807500e6001400f813d067600d402383590da6103c1bf84a72aaa22bc4648341058900d61ac82d1003e036401a801f0da6114468480510d96011c1e883cb29520dfc00f86cb0622011c1fb801f0da6181c3be8c32808f011c042801e808f007c3658311006a012402a9561008d0156351804d8196007a024c6a3003e04f419d82b504ce0122023c005008e007c09e833b069e0d4416380a90561011e351861f003e04f419d80350092088415a401f803e0e1401ec1610069008e2068000803f00d400f815d0675007e01e82d1007a0e2c0118047009a001400f80010892129c9d388af058a43f428d80cc809b00f41c580230772011e1bf82d1008e001413a828904b60cf41098198808f558401a4023807a0e2c02380350046) (q (ReplayFast.packedGroup 6 0x7600f802708e61134002800b27f616ac092801500ba000400e86d70c7a5b6c2ea8e151c26386420780071c3d009e00f8473089a001400593fb0b56049400a96eb00ba000400e85bd0cf217cc05285e506061b2c34b80270baa01348098e390d2a393a026c0010eca2cb45988b2f164a1f4c27c804c804f30942f98e1c80170174000801d1c2a122400f805d000200742088027081e005488584051c26001423985d5078a0fbc4608e1b1c321d142c8800a804f007c20280150d9e07fc2d5805d0002104400e8e13000a11cc2ea83c507de16f470d8b671c3e009c0284069a732546a033c51f0345017e2448b390e3a444402bc05f01f601a459a4055803e01542ea401d803a007c23986cd230e00541429163089a1b3c002812500ed007602b801f002a00140338071003a10442f286d50242409c207863d203e5b6c28d82952011007600f8071000a01d400a85bd089a11cc8c380530baa00742d586d327f64024813902d020e0f1483584d1004f181c45e8c611882204427e90e4803b007c0028473230e17540388075002a1134885840f010240948029027023e1d142f9801d004d020600f8473000a049420787b90b22020480384030e8a03943044081803e164423982952cce097c28d85a7203901c600f800500ea00542399033205217cc05285e506061b4c7da902f2016175488581ed081d019e00f8005002a16f4033902900e21044a9b86d502423ed4207902104b24712038c01f00ce461c8058005205241ac45b88e3104e00b403890210b1a066c78e815f0a361554007407182ce06c2033c44b005a00542de866100ce059c088891b0d11019e00f800508e601c48c385d500a6112c04e80810b56021480e9003203657c403380e70b5d0216330844b000a00b404e9491001e053404289531ec60eec0af8f10810b409480280d91ed1020633c86d680e3007c33c8005002a16f42268473082254dc2f486d50916048420781250b1618f410196db0baa01c48018007203501c62258005013a1e049a48911122e43f4a1b80711f5e3da412c814903063c5a038c7812bae1ee45334057803e027400a844d00e20eac02b90130822179480a80050daa048422590110d9a103c80790172bae089202bc071003e001430f83d1002a11342398057202e1b3c142812500f3458c03bd5cf003d015e00f83fb002a16f423986072a3622f440880770be6015c31b4077803e546c45e8927000a03cc80a818526f61bc2038c01f00e2461c8004071803e0054208863d2db64002034c4ed16790146835951b1cc10086042802115921f8c54e40218faa1f7454d4015804201446748015003e11cc0d080b080a30084028848924c1014600f93a9046e01448c3805300420004226847309120f2c66a8015016215dc2d5840f2a7250bc41c902f2026401c00380052049014e30d801e8077007c2a9911d000a052c0ae81a10632171c05a4021803e014c22693fb08224ea401082cb00a2101430d83ef0002337c6778cf9199200ea029c01f089a4fec20893a900420b2c028805300d21f449a086d680d3007c2268b7527f610449d4802105961cec16e874100a2101430d83ef0002103c66f8cef19c633e4369860719e61984054827121a64ccca46803b00f62ad455d84f1158d00ee39e8741004e181c5a58b4116ba13c42b080051a31008600f8473089a01449fd840500421b4c01d841127520004207807100d240bc8099007000a175400390248077007c29f803b02fd01c600f80210096043a034c021000a007c22693a900a211cc9fd8411080a1b4c00e8237081e19e430d83ef000214fc2ea806902f603fc80886070f722d72034c069201640142c8878e80d31d1401390290b220caa013c0972a35007600f840f000211cc04d8217003a3ed4002853f0baa001c0404021803e11349fd841100a211cc202861b00964ea40138237004202bc034911d00e2001403b9015201240b4819902709a2181c5a04077803e0014239844d275201449fd8411080a012c30d8027004202bc034911d00e208dc03b90131f62401c70d902509a209645744077803e11cc22693a900a24fec20884050096186c0138021015e01a488e8071265208dc0008077014e146403c85cd167e2bb412c8b6680f337f47d48fb5013a035a03bc01f0cee03744a8831b00ee01e439285cd1bfa3ed47d6844b013a02b203ccb3f16b215845a440779c323c5c81487a71f5d01c60008c2501360274045844b00e2085c00e80bb1f6a1edc303934d0a32039c2bf808080e3112c04e8001205e401c3308005010208144a985191b8e03740f14069803e0084250844d27f610442398405004e012c9d4800100d209bc0028071001e01e416b807701170cfc8164079803e113406e854d014d01de000809b0102371c07184470f0e31bc7f6872480e3007c22693fb080a11cc025841100a20084034802704de001405793a9046e1b5c3e88001029605940ae831905ae180407e81e30636090c12080b3016a01ac0c7819d033e4b5c03b82e1064a022c03c80cb00e213cc1168af906662c52065d0130b9a3eaa03cc6d7262a032c03c907e8197045c7a4858d1e9d01e68098f4121523f54303829b0c2901de03c8a7d14e20cb45374069803e11349fd8405004202bc208807700d102be00f91a3032e548203cca7f14f2) (ReplayFast.packedGroup 6 0x1c00b86cb1e3a007400286d300f2103c78b8f111e26039c2688186802f00b400380051e2e006c78883f500ea00741db8f1301ce03bc2d3814f08323bbc36a86cd0c8a1964326840f00f200d2003c00502c2001c802901b002e025c00290272036006c1fa84a70211005e00281491ed2147400d83f500661b4c20780172021001e0b0805302923d9c28f9003000e1b4c207900f052a1b2c8104053800e1b4c2078005003a1144092801b006601d41db806b0832594c3658003202e014c80081c3202501ae3688007800e058400d803300ea594c035806d0006400a036c01b06c641ac80f96b1203901ae00d80752ca6058480790152026172c0af836c800f007400280e702c2027436686d5081e01e40039001201e405480b851b0b1e1e040a482eb1eca2384ac74007803600cc1ff859100d60d8c003902080d7001400d90032012052432087810c3100d602c801b088a0274019807508c213442c8800706f2074c9658c61167a317c67a86650e2a128c484402d805a01ac01a806b00da025e002901080db01ac0368005012d00f60b7803c812f053c7b4406d803601ac024800502ca3862035c02d00da400c00d83a900d640040a786cd0da23d8c1ba900b2012028428f86610886536c258406b80da00b480185a700ea006c1db802d00da400c227806a80db006c0198075076e0fd402c846100da12ac08b84d10a1a025c965858b081e10fc07b808480db00b4807806d081e00be00d8075076e1b5401740af8036386c70f96b31c3901b6036802d00ea006c1db841901de403a03cce9929e20142036c06d005a385480786cd0da2405c80a81a508a901b6016806d02ca01e204bc3f5095602e203cc01b07ea03441db900f0266045c286859103e101be00d8fb121f640b2036c0fd04aa01d400d83b708a61b5c2d5806b88320212017c41901dd00b600d802d07ea0ffc800402d80364b8445490d9000a0074025802d005e3da467593eb170646840b9800f07320e7406980e0805f006c970802d115e43f4220839127ca103c369802f001e0e848d08f64805f006c97088af21fa06bc5c18f6c805b052c00d8005088212bc01690051c32561401784510da6103c0a6800f0f0a01bc28c80f2805f052c0028e19017e409a016c14b00360e4420786d3005a387430282e2805b006c1c8840f0da6110425792e1115e43f428d854527ca22a404e9585202a14bc800401b801600bc7fd802d1fe20eac00d8ff5000a053c7fb8f6100d61b3c36a8ffd1ff21984303806d0002025c0758271074e54fa036c0051fee006c7fa814f1ec2147c050802f1ff600b47f8934d02ca0e9a035c01b1fea01ac36680ef005a035c20c406b881e00147fb801b1fea053c7b0851f01de00bc01686d7082e0e3a017cff300d63fdc0168ff100363fd4227801d0da6039c20781250b4e1b2c017406b805a006c7fa844f19b6167c290821d015e1b4c06d91a3004900be26896651ff900b600d8ff502c2006c7fa814f000a3fdc7b0851f1e1e0314016800f00363fd400e80c31fe605cc09c885510ae20f4415954f000200bc08b80d505363e9c0b28e110eea1c7c7fd402d856e006e002801b118622d47fb8ff30b1a00b47f8906b04ca00040b9806c805b3fdc7f9858d01fe3844035851b00365584000802d01f604fc7fd406b81fe38447fb851b0036436400e8f0f00f23d84955817300d600041dd8ff280f33fdc00d88b500f2032c0008015017903fe7fb801b116a436400e815d02963c3c7b093eb02e601ac0618001017b3fc48358ff2803723847f980bd1c2200147fb83131e1e03fc369840f0a4e006a07fc0ff000a3fda07fc0bd1c223fcc47083131e1e3fec28d858d0aaa006a05ecff311c209547fd8447000a3fdc05e800f02d2108205ec0051fee02f40ae8f0e81fb114c05140fb8016230c06181730da6103c07c86cb1ff903d622880f38cda007a063c04f066a0a4406386ef029207e2053c1e10761007e053801e81df048400f40db81b6007a075c115003d039e2ea801e818f031c00f40e5ab36007a071c393003d0376128801e81b336a400f40d7a412007a051c0a3003d034e5c3801e81974f6400f40bb9ee2007a05ad6db003d02ceb7a801e81635b9c00f40af832e007a056d33f003d02a6a24801e814b563400f409ba5ca007a04bd207003d02169fd801e8103525c00f4079a7aa007a03bd255003d01c68e3801e80db4a1400f406ba3da007a034c0b3003d0186035801e80bf09ec00f405d84fe007a02dc061003d014605a801e809b02c400f403ba1a6007a01bc18b003d009e0c7801e803b11cc00f401580da007a005c01f089a11cc005801508224fec01d9462802b007c005911d000a017400a8473230e49942ea801d078a009c02f801f009a009c8c3800b223a094c0b2814b2d8e0574002805d000200542de800f006e48046e34037888e1e1c02880371e2e3c44835858d028101467b18f6903363bba026c01f004e00148c3805d001605940ae93e70002407c813900903363c6a013c01f0016009c3679013003a0fbc8c3805d000200542de804d200201a480b404d842e016a013c01f089a002cb6393e718a61b5a00ec01f001605940a5815d27ce113400293fb28c616ac0d08319125a1b5a005c01f089a001400a847300164fec2d58125003a1b3414288f700f1)))) (q (q (ReplayFast.packedGroup 6 0x12602d8000807b514c06340358a9a03c2019c3f103ed00c6ade870a805f191408c402d80b6024a015c05b0129009602d8090802f02946884015814a333a009c0a519bd001e0178017000e02dc061801500ea007400d83b7005a197c01880b507da0fbc2058489288200cc01280130ef24ecc34986d7052e1f443fb87ff0056085c5a48b5916aa2c6400282ef06d20e54a3488a1166e24e4248402b803601bc81688b1088651aa012c6910bf5004e01980070186007400a803107da043400b8075016a5104244840b005a10ec217801b000a137ca3486eb0ab25bf4009901d1b8e403c2e78b37169213fc27e8a7b22222d52009c005000e030c017801d002a00c41f6810d09be1be49c98017005a02d420586eb0912470406583ef02e602dc0158241048e09140cf8025005205740af80ed008e004a015c6d30ea2067c0154033805a10ec07a802f002e3ed40038031016a102c7d88015005a197c00d8fb30886440c454804900360ea4aff80cb1ead00c6016843b085e00bc00b8007016e09c40618173002a007436280f508161b541f390d10166103c266858b00623ed47d98faf0f72119c0554031805a001c33b80b70d8a1b54591840f085e102c05982410c8e10ec07a80351836197c00b801b00660edc018803d07fe0f5480887b900fe2d6201ec01b007a174c81387b9171a0734598403d803630c428387b9204d00c6016802f000e19dc05b86c50daa2c8c207840b087603d401a8c1b0cbe006c0199033202e174c1ff8506805b00bc00b8007016e09c40618075003600b43018c1b006a00f430f8401046e00c42e7821712762ca45aa86370836107c1f08489121a2cfc5a488c509e21abc80b4031805e001c061802d007a187c2dc8035016e0834301801704e2029400d804b1f6a013c36980311f6603a43d784432206587c3308489046622c41298779124e093c35786ad255e119c3db8faf00560e7c056404f802e3eac00380b7018600b401e861f278a1bdc017840f0dae2c8c3a2845101d2013c2c88048809f1224207802f002e3ed401a8c750f7201260028fae807b001c061802d002e005400d8033003a012401e8fab1f663ec41ff844308161b5432383e7081e133417487af089e121c0278fac809300bc00380b70c0609c40618173002a007403a801b076e114436886d301d240bc809840f000a40943dc84670b221acc94182cc807b001c061802d006a02dc60d8015003600cc00e803d08161b5432383e7081e442426682e90f5e10fc2278453090e012480a901f07fe013e2538593164e01ec8904049805e006c2e9804907fe403c70a90172c7a025a024cc3118461f64617403d805e001c00b80c302e6006c01983b70b7240bc809902d07fe5964129807d04b2093c70d8317007900d60178017000e030c0b9801b00660edcb7686d3100a1fdc01a8643205e3ec4816901329c219841ff95c504a601f412c95671c3600f60b781c5011100d601796ed0fee1fc440286d3000e02dc3a18c1b0c06005c03a801b0c3e08dca7093c50dd21d5c17080351f66022c14b8b5715fa2c645ac87130bad00d6200861f2b7a440c8f086348063001c05b861f278a006c2008c1b0c06005c1db843f089e121449d881b1f563ecc7d695bd094e303a016c015003a00b200bc007002e1b4422880b70186005400e80e90d9600c401a843b05d20fb488692a3290a098437e81450d4200140314035800e06fc00b4031803a1b2ca9481bf0186029400a82e90a4a0fb406e81f8802f001c0408017000e030c20580a9016a021436a8643089e103c884810d000a137c060819f0225005e00b802f81ca001a016c0b507da121417487ae802f001400b402b9012046a00bc007002a032c003801702c2113c05b805f2402030c052801b009600dc2d386d702ce4754007802d00560ba496987af0ab2090412387f7033a0a8401784ab022e2a5c1938a92805f37640888f1a8057059c0168007002a06f405b80c3006e00ac014800f0096029402f86d723aa169c22780e907de480400e80b100360edc1f686c50c2e1ebc041809f25e6094c0f281df005e10540ce805700f6075454a84e7152500be00d802f1c3a386c70f8443046500be00d84452b163c6c78c82331e3900b69008e1501be404a015c44f002a007424d8c7d0b75005e0de8007016e48040618173002a007400d8017005600b4027802901b2470406683ec805b006c0128f151c2e3d9c024900e805710041ff9012804b006c01280731e25009600d803300063c5c1978f68802f001c00a80ca800f001c0ae8016800f0094003801b1c26385c0028e1906c63852012c017000e0074227816b005e00ac01a802d1c3200942cf852100aa1b440b68030805b001c00b816b006a387c70a802f081e384c02c801b07ea00b43dc859100ce055201ac6cd0057006c003801702d601d401a86cb005622a445a8e13076e385416c906b1c3100d600d801d000e005c0b58e1b1c26387c0579531020a37f200bc02d006a005c78c40358d9a00b47888f13006a3c5436a840f000e376478e80531e2e1b4401e4053805a3c4478980351e2a001c6ec82950a3e0564777403580360d8c0028f16802f00b40038dd908a63c4400b80a31e39005e00d96b32a623c6c1368efc800f00b400d80071e22001478b80171e2a0d8c7894017805a) (q (ReplayFast.packedGroup 5 0x4480f801300220014025801d0056001c0248069009a00dc00b800300a6016402f806a800701240658011000a000c0138f99267a0052013c4a700720dbc21c858d07fa42ca001c0050022005c00e8049009a05cc0588039009600ec01380e100c62a940af90270b1a000c47583fd1ea5005e00b8d24804f012406580270061005600a8ef6805700440158012804f0074013803b0096012403180cb198a0382015c039094e11141e188af21fa001494c90268027004480a8007003a0014009800b00921b44058804d019600dc01d80f5068e2e3c2f88063008a01b48aa86f30a65004e008801321361b2c003805a8027004480a80130066032a009c45100261b44003802c802700f400980070da6114400e8049009a05cc0158f4500a23e3a015c01d0092013401b81730056404c022845100ae32fc0714057800a01447c381f31efd0146ac3808f11d500f60098011000a007401e8051000e012402680cb02e6015c36890130b9e1b2c02d8f1325363d9202dc00d2139015e850909b1e823e2c2c788ea80a300147e88fd31e06163c019801d009a032c0b988eb1eb500f600887612029004e0088013202a007400280f500a2057470a84450072001c7d580490086013c000805300ae026c01283ef2026400480b8211121d00ce00380488027004401e8d1f003a009c01d804b01c2001c03140118022004c025801d0076009c0038ce300c60382009c01100ba19e4005801d000e012402680cb1eca0f540b9929b1e2605740008e1507de042c1bd401180ba129c00380130066016c008889926c9017e033807680b700740038049009a05cc06580051c323da47d7815d0ba64a6c78b403380260174253800500662ea47d740338026001c02e84a717520042009c01d000e0124026803702e601a402e80050096018c01980770026412c6754033800e018c900801d0092013401b80690096327c03b4015894e00041f7843880230074024804d00ba1634253804b002200cc7d8801500a601640ce806a80b3016c02c807080bb001c006806900ca4082000c043009e0002028c2e90175009e02e802700a100ee030805f007501e6842909d09a242b2031c04500c501d636180c880c7019c0318024802f1cc46438199002d01ce8039025202640bc037c4892ccd015e01180a88057011402b8053005501a600e804900d101b622881bd290a19b4014849d003d00b601180e8800300b4000402b80560002012c025000101ae04c800080cf04bc00040638456000202dc23100010166114800080af08bc0004055811a0002029c4170001013e095800080830104000404380860002022c0450001) (ReplayFast.packedGroup 4 0xc00c819d0049000e369840f003a001c024804d0002169c07a8525029e19b40b392bf0d3a00140778053004602c4227806900ea039c01786cb04aa000c9798037019e00a402a82530d3215340cf817307de029c08980211802003c2158073001a385422283811e065a747e9400d89fe13cc6208625187d000e00e81670e3d0006002801d0026000c22886d3024a001c02486d1009a032c016817301ce1b2c12a8011001a005400b96911c7e18b472e8e6900de000200bc4a7002e103c7cb90870b260fc42724017894e16348258f83211e06049ac80f8802b42d4846904b1ccd003600690ae8023000c00380050092032c368801d08a21b4c01686cb04aa039c026817300260ff4008800d215a3e4c72c90b1210a01e428f859108c255243a2856d1e9623bc4788043009e22ac463802528fa2ec488f84a11fba2302008c01300061b4c00384510da200b412a840f0b260ff407a8519002200e41a24011881e384c253801d009201340b980051c320d241ad83408007000c00380098296114c0ae801d009201a4020804d21aa00dc11e82410052033c00f400380260044002804b003a000c72b80071952397c6538cab088201242c680b1009a032c0b98df911d6379c021804f000200940298023010e399472080e10012018c1478e088007))) (q (ReplayFast.packedGroup 3 0x18c02281bd001e01da005c01d0092013401b80b10096011c01d8010800b002400080ef000e014c0018167003a012402680370046001407380b10b4e053c025800b00760034008c063008a06f4070800fabbe00a2006c3ef296609bc0068ba1173644b427384f317562e4ca6b8a86801b172c55085cf2b163c22004c00101de001c02990130006059c00e804901620fbc025803b0012385400680e100c6011c0ec837a801b347c32e8d20800700740038049009a001400080ef0046039c058844f00d201d402985a70da6000c88f80f502ce2ebc2a7803502264062001c0070006010c02780248007001c00e8049009a) (q (ReplayFast.packedGroup 1 0x19400080ef029e001c001805302ce003400483ef001600147d8800f1f6200fc73296591ccd003e1bd84390ba6508a006c01d0092013401b80690096) (ReplayFast.packedGroup 0 0xd800102c20004003816500d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38763 : (runProg 6 (evenMask 217) (s38763,get4 s38763 0) p38763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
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
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h78 h80 h85 h88 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38763 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨Z2593,(R Z6952 u108 108),Z2593,Z2593⟩⟩,⟨⟨Z161,Z3570,(R Z7780 u108 108),Z161⟩,⟨(R u85 Z1189 85),Z4957,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 Z2042 104),Z5867,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2770,Z7051,Z2770,Z2770⟩⟩,⟨⟨(R u91 Z544 91),Z3776,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z5349,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2237,(R (R Z6492 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z7206,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z748 u16 16),Z4204,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1591 91),Z5464,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2430,(R (R Z6823 u24 24) u88 88),Z2430,Z2430⟩,⟨Z3172,Z7365,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7676 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1013,Z4556,Z1013,Z1013⟩,⟨(R u37 Z1879 37),Z5767,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2649,(R (R Z6981 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,(R Z7824 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1331,Z5014,Z1331,Z1331⟩,⟨Z2117,(R Z6074 u108 108),Z2117,Z2117⟩,⟨Z2804,(R (R Z7108 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z590 u16 16),Z3821,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1496,Z5372,Z1496,Z1496⟩,⟨(R u101 Z2304 101),(R Z6648 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7238,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4276,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1648 80),Z5488,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2465 80),Z6851,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3200,Z7393,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z7696,(R u65 Z62 65)⟩,⟨(R u85 Z1072 85),Z4628,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1910 37),Z5791,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2677,Z7006,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3661,Z406,Z406⟩,⟨(R u27 Z1377 27),Z5041,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2164 u108 108),(R (R Z6246 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u120 Z2840 120),Z7133,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u78 Z645 78),Z3864,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u78 Z1532 78),Z5392,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2352 u14 14),(R Z6741 u108 108),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7275 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4348,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨Z2544,Z6879,Z2544,Z2544⟩,⟨Z3240,(R Z7524 u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7749 u108 108),(R u65 Z115 65)⟩,⟨(R u85 Z1128 85),Z4708,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1969 37),Z5818,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2703 37),Z7029,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u78 Z492 78),Z3742,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,Z5287,Z1394,Z1394⟩,⟨(R Z2220 u108 108),(R (R (R Z6466 u24 24) u88 88) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2926 57),Z7164,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4068,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1553,Z5416,Z1553,Z1553⟩,⟨Z2388,(R Z6772 u108 108),Z2388,Z2388⟩,⟨(R u57 Z3112 57),(R (R Z7333 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z922,Z4424,Z922,Z922⟩,⟨Z1799,Z5691,Z1799,Z1799⟩,⟨Z2577,Z6911,Z2577,Z2577⟩,⟨Z3277,(R (R Z7634 u24 24) u88 88),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3313,(R (R Z7657 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u91 Z977 91),Z4508,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1848,Z5752,Z1848,Z1848⟩,⟨Z2616,Z6956,Z2616,Z2616⟩⟩,⟨⟨Z177,Z3577,Z7788,Z177⟩,⟨(R Z1199 u88 88),Z4963,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z5981 u24 24) u88 88),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R Z2776 u56 56),(R Z7061 u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z5356,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2241,(R Z6542 u108 108),Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z7212,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4220,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1598 91),Z5468,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2434,(R (R Z6827 u24 24) u88 88),Z2434,Z2434⟩,⟨Z3180,(R Z7379 u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R Z7680 u24 24) u88 88),(R (R u65 Z34 65) u69 69)⟩,⟨Z1025,Z4572,Z1025,Z1025⟩,⟨(R u101 Z1889 101),Z5772,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2656,Z6992,Z2656,Z2656⟩⟩,⟨⟨Z300,Z3632,(R Z7830 u108 108),Z300⟩,⟨Z1351,Z5020,Z1351,Z1351⟩,⟨Z2130,Z6091,Z2130,Z2130⟩,⟨Z2824,(R (R Z7113 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨(R u80 Z596 80),Z3830,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1504,Z5376,Z1504,Z1504⟩,⟨(R u101 Z2313 101),Z6715,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),(R Z7250 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4292,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5494,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u80 Z2477 80),(R Z6863 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3204,(R (R Z7503 u24 24) u88 88),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R Z7716 u108 108),(R u65 Z66 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4648,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1914 37),Z5796,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2682,(R Z7017 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3668,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z5056,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2168,(R (R Z6356 u24 24) u88 88),Z2168,Z2168⟩,⟨Z2858,Z7139,Z2858,Z2858⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3879,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u78 Z1536 78),Z5397,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2356,Z6750,Z2356,Z2356⟩,⟨Z3075,Z7280,Z3075,Z3075⟩⟩,⟨⟨Z892,Z4368,Z892,Z892⟩,⟨Z1760,Z5616,Z1760,Z1760⟩,⟨Z2552,Z6892,Z2552,Z2552⟩,⟨Z3259,(R Z7532 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3510,(R Z7753 u108 108),(R u65 Z125 65)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨(R u37 Z1973 37),Z5831,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2732 101),Z7033,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z499,Z3747,Z499,Z499⟩,⟨(R u27 Z1398 27),Z5319,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2225,(R (R Z6474 u24 24) u88 88),Z2225,Z2225⟩,⟨(R u121 Z2932 121),Z7171,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z714 78),Z4084,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1560 27),Z5434,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,⟨(R u121 Z3137 121),(R (R Z7338 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z929,Z4440,Z929,Z929⟩,⟨Z1814,Z5710,Z1814,Z1814⟩,⟨Z2581,Z6915,Z2581,Z2581⟩,⟨Z3291,(R (R Z7639 u24 24) u88 88),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u1 Z16 1)⟩,⟨Z989,Z4524,Z989,Z989⟩,⟨(R u104 Z1856 104),Z5756,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2632,(R (R Z6972 u24 24) u88 88),Z2632,Z2632⟩⟩,⟨⟨(R Z188 u72 72),Z3591,Z7794,(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4988,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2086,Z5993,Z2086,Z2086⟩,⟨(R u120 Z2780 120),Z7085,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,⟨(R Z1469 u21 21),Z5362,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2245,Z6592,Z2245,Z2245⟩,⟨(R u57 Z2952 57),(R (R Z7229 u24 24) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4236,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1629 u16 16),Z5474,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2441,Z6833,Z2441,Z2441⟩,⟨Z3188,Z7385,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R (R Z7684 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1035,Z4592,Z1035,Z1035⟩,⟨(R u101 Z1894 101),Z5778,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2663,Z6997,Z2663,Z2663⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3639,Z7842,(R (R Z348 u69 69) u72 72)⟩,⟨Z1357,Z5029,Z1357,Z1357⟩,⟨Z2138,(R (R Z6122 u24 24) u88 88),Z2138,Z2138⟩,⟨(R Z2830 u56 56),(R (R Z7117 u24 24) u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z615 u108 108),Z3841,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1511,Z5381,Z1511,Z1511⟩,⟨(R u101 Z2322 101),(R Z6724 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2999,Z7256,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4312,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5506,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2499 57),(R Z6867 u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3208,(R (R Z7508 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3441,(R Z7734 u108 108),(R u65 Z70 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4668,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5801,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2687,(R Z7021 u108 108),Z2687,Z2687⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u91 Z1385 91),Z5268,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2175,(R (R Z6449 u24 24) u88 88),Z2175,Z2175⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z7153 u108 108),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u78 Z702 78),Z3886,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1540 78),Z5402,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2367,(R Z6757 u108 108),Z2367,Z2367⟩,⟨(R Z3099 u108 108),Z7285,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z901,Z4384,Z901,Z901⟩,⟨Z1765,Z5624,Z1765,Z1765⟩,⟨Z2558,Z6898,Z2558,Z2558⟩,⟨Z3264,(R Z7546 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,Z7759,(R u65 Z130 65)⟩,⟨Z1148,Z4940,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5846,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u101 Z2740 101),(R (R Z7041 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z505,Z3753,Z505,Z505⟩,⟨(R u27 Z1402 27),Z5324,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2229,(R (R Z6482 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u121 Z2936 121),Z7179,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z722 78),Z4100,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u27 Z1570 27),Z5441,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2407,Z6797,Z2407,Z2407⟩,⟨(R u121 Z3144 121),(R (R Z7342 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z933,Z4460,Z933,Z933⟩,⟨Z1820,Z5719,Z1820,Z1820⟩,⟨Z2585,Z6923,Z2585,Z2585⟩,⟨(R u120 Z3295 120),(R (R Z7643 u24 24) u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R (R (R Z7672 u24 24) u88 88) u108 108),(R u65 Z22 65)⟩,⟨Z1009,Z4544,Z1009,Z1009⟩,⟨(R Z1868 u108 108),Z5761,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2644,(R (R Z6977 u24 24) u88 88),Z2644,Z2644⟩⟩,⟨⟨(R Z192 u72 72),Z3603,(R Z7819 u108 108),(R Z192 u72 72)⟩,⟨Z1307,Z5005,Z1307,Z1307⟩,⟨(R u121 Z2102 121),(R (R Z6053 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2792 120),Z7091,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z581,Z3816,Z581,Z581⟩,⟨(R u85 Z1482 85),Z5367,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2276,(R Z6636 u108 108),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R (R Z7234 u24 24) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z770,Z4256,Z770,Z770⟩,⟨(R u80 Z1635 80),Z5481,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z6841 u108 108),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3195,Z7389,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,Z7688,(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z4612,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1899 101),Z5787,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2672 u56 56),(R Z7002 u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u8 Z354 8),Z3645,Z7848,(R u8 Z354 8)⟩,⟨(R u27 Z1365 27),Z5036,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2152,(R (R Z6186 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u120 Z2834 120),Z7128,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z640 u14 14),Z3860,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1525 u14 14),Z5387,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2341,Z6729,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7262,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z852 u21 21),Z4332,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1726,Z5552,Z1726,Z1726⟩,⟨(R u121 Z2529 121),Z6874,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,Z7512,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,Z7738,(R u1 Z92 1)⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨(R u101 Z1938 101),Z5806,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2692 120),Z7025,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z484 u14 14),Z3722,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1390 91),Z5274,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,(R (R Z6454 u24 24) u88 88),Z2207,Z2207⟩,⟨(R u57 Z2915 57),(R Z7157 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u78 Z706 78),Z3930,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1544,Z5407,Z1544,Z1544⟩,⟨Z2376,Z6763,Z2376,Z2376⟩,⟨(R Z3103 u108 108),Z7310,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z909,Z4400,Z909,Z909⟩,⟨Z1786,Z5641,Z1786,Z1786⟩,⟨Z2568,(R (R Z6905 u24 24) u88 88),Z2568,Z2568⟩,⟨Z3270,Z7555,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z149,Z3564,Z7764,Z149⟩,⟨(R Z1174 u21 21),Z4945,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1997 101),Z5854,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2753,Z7047,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3758,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),Z5344,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2233,(R (R Z6488 u24 24) u88 88),Z2233,Z2233⟩,⟨(R u121 Z2940 121),Z7186,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z738,Z4120,Z738,Z738⟩,⟨(R u91 Z1584 91),Z5458,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2418,(R (R Z6818 u24 24) u88 88),Z2418,Z2418⟩,⟨Z3158,Z7358,Z3158,Z3158⟩⟩,⟨⟨(R u27 Z941 27),Z4472,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1827,Z5729,Z1827,Z1827⟩,⟨Z2589,Z6929,Z2589,Z2589⟩,⟨Z3302,(R (R Z7648 u24 24) u88 88),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3307 120),(R (R Z7654 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u91 Z970 91),Z4492,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1838,Z5746,Z1838,Z1838⟩,⟨Z2594,Z6953,Z2594,Z2594⟩⟩,⟨⟨Z165,Z3572,Z7783,Z165⟩,⟨(R u85 Z1190 85),Z4958,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5868,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨Z2771,(R (R Z7056 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),Z5350,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2238,Z6493,Z2238,Z2238⟩,⟨(R u121 Z2945 121),(R Z7208 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4208,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1592 91),Z5465,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2431,(R (R Z6824 u24 24) u88 88),Z2431,Z2431⟩,⟨Z3173,Z7366,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z7677 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R Z1014 u24 24),Z4560,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1880 37),Z5768,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2650,Z6983,Z2650,Z2650⟩⟩,⟨⟨Z247,Z3618,(R Z7827 u108 108),Z247⟩,⟨Z1344,Z5015,Z1344,Z1344⟩,⟨Z2119,(R Z6076 u108 108),Z2119,Z2119⟩,⟨Z2806,(R (R Z7109 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z591 u16 16),Z3822,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1500,Z5373,Z1500,Z1500⟩,⟨(R u101 Z2307 101),(R Z6652 u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),(R Z7241 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4280,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1651 80),Z5491,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6852,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3201,Z7397,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R Z7698 u108 108),(R u65 Z63 65)⟩,⟨(R u85 Z1077 85),Z4632,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1911 37),Z5793,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2678 120),Z7007,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3663,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),Z5042,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2165 u108 108),(R Z6268 u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u120 Z2841 120),Z7134,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u78 Z647 78),Z3866,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1533,Z5394,Z1533,Z1533⟩,⟨(R Z2353 u14 14),Z6742,(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨Z3052,(R Z7276 u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4352,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨Z2547,Z6885,Z2547,Z2547⟩,⟨Z3247,Z7525,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R Z7750 u108 108),(R u65 Z116 65)⟩,⟨(R u85 Z1129 85),Z4724,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1970 37),Z5820,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2706 37),Z7030,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z495,Z3743,Z495,Z495⟩,⟨(R u27 Z1395 27),Z5314,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2221 u108 108),(R (R (R Z6468 u24 24) u88 88) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2929 57),Z7165,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4072,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2389,Z6773,Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R (R Z7334 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z924,Z4428,Z924,Z924⟩,⟨Z1811,Z5696,Z1811,Z1811⟩,⟨Z2578,Z6912,Z2578,Z2578⟩,⟨Z3280,(R (R (R Z7636 u24 24) u88 88) u108 108),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R (R Z7658 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4512,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z1850 104),Z5753,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2618,Z6957,Z2618,Z2618⟩⟩,⟨⟨Z181,Z3578,Z7791,Z181⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4964,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z5982 u24 24) u88 88),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R Z2777 u56 56),Z7063,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3792,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1446,Z5357,Z1446,Z1446⟩,⟨Z2242,(R Z6544 u108 108),Z2242,Z2242⟩,⟨(R u57 Z2949 57),Z7213,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z755 80),Z4224,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5470,Z1606,Z1606⟩,⟨Z2435,(R (R Z6828 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3182,(R Z7380 u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3376,(R (R Z7681 u24 24) u88 88),Z35⟩,⟨Z1029,Z4580,Z1029,Z1029⟩,⟨(R u101 Z1890 101),Z5773,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2657,(R Z6994 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u8 Z308 8),Z3633,Z7834,(R u8 Z308 8)⟩,⟨Z1354,Z5021,Z1354,Z1354⟩,⟨Z2132,Z6092,Z2132,Z2132⟩,⟨(R Z2827 u56 56),(R (R Z7114 u24 24) u88 88),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u80 Z602 80),Z3833,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1505,Z5377,Z1505,Z1505⟩,⟨(R u101 Z2316 101),(R (R Z6719 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z7252,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4296,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5496,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6864 u108 108),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3205,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,Z7718,(R u65 Z67 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4652,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1915 37),Z5797,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2684 120),(R Z7018 u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3670,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z5214,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2169 u108 108),Z6362,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7140,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3880,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1537,Z5398,Z1537,Z1537⟩,⟨(R u78 Z2359 78),(R (R Z6752 u24 24) u88 88),(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨Z3076,Z7281,Z3076,Z3076⟩⟩,⟨⟨Z894,Z4372,Z894,Z894⟩,⟨Z1761,Z5617,Z1761,Z1761⟩,⟨Z2553,(R Z6894 u108 108),Z2553,Z2553⟩,⟨Z3260,Z7534,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,Z7754,(R u65 Z126 65)⟩,⟨Z1139,Z4935,Z1139,Z1139⟩,⟨(R u37 Z1974 37),Z5837,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2734 101),Z7034,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z501,Z3749,Z501,Z501⟩,⟨(R u27 Z1399 27),Z5320,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2226,(R (R Z6476 u24 24) u88 88),Z2226,Z2226⟩,⟨(R u121 Z2933 121),Z7172,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z715 78),Z4088,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u27 Z1564 27),Z5435,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2403,Z6777,Z2403,Z2403⟩,⟨(R u121 Z3138 121),(R (R Z7339 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z930,Z4444,Z930,Z930⟩,⟨Z1815,Z5714,Z1815,Z1815⟩,⟨Z2582,Z6916,Z2582,Z2582⟩,⟨(R u120 Z3292 120),(R (R Z7640 u24 24) u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z993,Z4528,Z993,Z993⟩,⟨(R u104 Z1857 104),Z5758,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2639,(R (R Z6973 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R Z189 u72 72),Z3593,Z7795,(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4993,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2093 121),Z5996,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2781 120),Z7086,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨(R Z1473 u21 21),Z5364,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2247,(R Z6629 u108 108),Z2247,Z2247⟩,⟨(R u57 Z2953 57),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4244,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5475,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2447,Z6834,Z2447,Z2447⟩,⟨Z3192,Z7386,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R (R Z7685 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1036 u88 88),Z4596,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1895 101),Z5780,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2667,Z6998,Z2667,Z2667⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3641,Z7843,(R (R Z349 u69 69) u72 72)⟩,⟨Z1358,Z5030,Z1358,Z1358⟩,⟨Z2139,Z6153,Z2139,Z2139⟩,⟨(R Z2831 u56 56),Z7118,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨Z1513,Z5382,Z1513,Z1513⟩,⟨Z2325,Z6726,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7258 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z830,Z4320,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5507,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2516 121),Z6869,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,(R (R Z7509 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3443,Z7735,(R u65 Z71 65)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5802,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2688,Z7022,Z2688,Z2688⟩⟩,⟨⟨Z475,Z3712,Z475,Z475⟩,⟨(R u91 Z1387 91),Z5269,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2193,(R (R Z6450 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z7154 u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u78 Z703 78),Z3890,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1541,Z5403,Z1541,Z1541⟩,⟨(R u78 Z2368 78),Z6759,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3100,Z7287,Z3100,Z3100⟩⟩,⟨⟨Z903,Z4388,Z903,Z903⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,⟨Z3265,(R Z7547 u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z7760,Z139⟩,⟨(R (R Z1169 u21 21) u24 24),Z4941,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5850,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7043,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z509,Z3754,Z509,Z509⟩,⟨(R u27 Z1403 27),Z5326,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2230,(R (R Z6484 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R Z7181 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨(R u27 Z1571 27),Z5443,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2409,(R Z6799 u108 108),Z2409,Z2409⟩,⟨(R u121 Z3149 121),(R Z7355 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z934,Z4463,Z934,Z934⟩,⟨Z1821,Z5722,Z1821,Z1821⟩,⟨Z2586,(R Z6925 u108 108),Z2586,Z2586⟩,⟨(R u120 Z3298 120),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R (R Z7673 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R Z1010 u24 24),Z4548,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1873 37),Z5762,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2645,(R (R Z6978 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z193 u72 72),Z3613,(R Z7820 u108 108),(R Z193 u72 72)⟩,⟨Z1324,Z5010,Z1324,Z1324⟩,⟨(R u121 Z2106 121),(R (R Z6054 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2793 120),Z7092,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z586 u16 16),Z3817,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u85 Z1487 85),Z5368,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2278 37),(R Z6638 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R (R Z7235 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z776,Z4260,Z776,Z776⟩,⟨(R u80 Z1642 80),Z5482,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6842,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3196,Z7390,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3413,(R Z7690 u108 108),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z4616,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1901 101),Z5788,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2673 u56 56),Z7003,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3647,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1371 27),Z5037,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2160,(R (R Z6188 u24 24) u88 88),Z2160,Z2160⟩,⟨(R u120 Z2836 120),(R Z7130 u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z642 u14 14),Z3861,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1526 u14 14),Z5389,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2343,Z6730,Z2343,Z2343⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7263,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4336,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1733,Z5556,Z1733,Z1733⟩,⟨Z2537,Z6875,Z2537,Z2537⟩,⟨Z3233,Z7513,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z7739,(R u1 Z101 1)⟩,⟨Z1115,Z4692,Z1115,Z1115⟩,⟨(R u101 Z1939 101),Z5808,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2693,Z7026,Z2693,Z2693⟩⟩,⟨⟨(R Z485 u14 14),Z3726,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1391 91),Z5276,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2214,(R (R Z6456 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u57 Z2916 57),Z7159,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z707 78),Z4056,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u78 Z1545 78),Z5409,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2382,(R (R Z6767 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3105,(R Z7313 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z918,Z4412,Z918,Z918⟩,⟨Z1787,Z5656,Z1787,Z1787⟩,⟨Z2570,Z6907,Z2570,Z2570⟩,⟨Z3271,Z7559,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3566,(R Z7776 u108 108),(R u8 Z158 8)⟩,⟨(R u85 Z1186 85),Z4946,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1998 101),Z5860,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2758,Z7048,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z531 27),Z3761,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z5345,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2234,(R (R Z6489 u24 24) u88 88),Z2234,Z2234⟩,⟨(R u121 Z2941 121),Z7187,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,Z4192,Z739,Z739⟩,⟨(R u91 Z1585 91),Z5461,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2421,(R (R Z6819 u24 24) u88 88),Z2421,Z2421⟩,⟨Z3160,Z7359,Z3160,Z3160⟩⟩,⟨⟨(R u27 Z945 27),Z4476,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1828,Z5735,Z1828,Z1828⟩,⟨Z2590,Z6930,Z2590,Z2590⟩,⟨Z3303,(R (R Z7649 u24 24) u88 88),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3308 120),(R (R Z7655 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z4496,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1845 104),Z5750,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2597,Z6954,Z2597,Z2597⟩⟩,⟨⟨Z175,Z3574,Z7785,Z175⟩,⟨Z1193,Z4959,Z1193,Z1193⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5872,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R Z2774 u56 56),Z7058,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3783,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z5354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2239,Z6495,Z2239,Z2239⟩,⟨Z2946,Z7209,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z752 80),Z4212,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1596 91),Z5466,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2432,(R (R Z6825 u24 24) u88 88),Z2432,Z2432⟩,⟨Z3174,Z7367,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R (R Z7678 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1015 u24 24),Z4564,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u37 Z1885 37),Z5769,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2651,Z6988,Z2651,Z2651⟩⟩,⟨⟨(R Z272 u14 14),Z3619,(R Z7828 u108 108),(R Z272 u14 14)⟩,⟨Z1347,Z5018,Z1347,Z1347⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨Z2817,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z592 80),Z3823,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1501,Z5374,Z1501,Z1501⟩,⟨(R u101 Z2310 101),Z6680,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7246,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4284,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1654 u88 88),Z5492,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2471 80),Z6853,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3202,(R (R Z7501 u24 24) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,Z7703,(R u65 Z64 65)⟩,⟨(R u85 Z1081 85),Z4640,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1912 37),Z5794,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2679 120),Z7008,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3665,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z5045,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2166 u108 108),Z6284,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2845,Z7136,Z2845,Z2845⟩⟩,⟨⟨Z660,Z3868,Z660,Z660⟩,⟨(R u78 Z1534 78),Z5395,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2354 u14 14),Z6745,(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨Z3069,(R Z7277 u108 108),Z3069,Z3069⟩⟩,⟨⟨Z883,Z4360,Z883,Z883⟩,⟨Z1752,Z5608,Z1752,Z1752⟩,⟨Z2548,(R (R Z6889 u24 24) u88 88),Z2548,Z2548⟩,⟨Z3257,Z7526,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3508,(R Z7751 u108 108),(R u65 Z117 65)⟩,⟨(R u85 Z1130 85),Z4728,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1971 37),Z5822,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2708 37),Z7031,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u78 Z497 78),Z3745,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u27 Z1396 27),Z5316,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2222,(R (R Z6470 u24 24) u88 88),Z2222,Z2222⟩,⟨(R u121 Z2930 121),Z7167,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4076,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u27 Z1558 27),Z5431,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2390,Z6774,Z2390,Z2390⟩,⟨(R u121 Z3132 121),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z926,Z4432,Z926,Z926⟩,⟨Z1812,Z5708,Z1812,Z1812⟩,⟨Z2579,Z6913,Z2579,Z2579⟩,⟨Z3283,(R (R Z7637 u24 24) u88 88),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R (R Z7659 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u91 Z980 91),Z4516,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1851 104),Z5754,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2619,Z6958,Z2619,Z2619⟩⟩,⟨⟨Z182,Z3579,Z7792,Z182⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4980,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z5983 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2778,Z7065,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z557 91),Z3793,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,Z5360,Z1447,Z1447⟩,⟨Z2243,Z6554,Z2243,Z2243⟩,⟨(R u57 Z2950 57),(R (R Z7227 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4228,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5472,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2436,Z6829,Z2436,Z2436⟩,⟨Z3184,(R Z7381 u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R Z7682 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1030,Z4584,Z1030,Z1030⟩,⟨(R u101 Z1891 101),Z5774,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2661,Z6995,Z2661,Z2661⟩⟩,⟨⟨Z326,Z3635,Z7835,Z326⟩,⟨Z1355,Z5022,Z1355,Z1355⟩,⟨Z2133,Z6113,Z2133,Z2133⟩,⟨(R Z2828 u56 56),(R (R Z7115 u24 24) u88 88),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u80 Z603 80),Z3835,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1507,Z5379,Z1507,Z1507⟩,⟨(R u101 Z2317 101),Z6721,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z7253,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4304,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5497,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2490 57),(R Z6865 u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3206,(R (R Z7506 u24 24) u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,Z7721,(R u65 Z68 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4656,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5799,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u120 Z2685 120),(R Z7019 u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3697,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),Z5215,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7141,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z3881,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u78 Z1538 78),Z5400,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u78 Z2362 78),Z6753,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z3077,Z7283,Z3077,Z3077⟩⟩,⟨⟨Z896,Z4376,Z896,Z896⟩,⟨Z1762,Z5618,Z1762,Z1762⟩,⟨Z2554,Z6895,Z2554,Z2554⟩,⟨Z3262,Z7536,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z7755,(R u65 Z127 65)⟩,⟨Z1140,Z4937,Z1140,Z1140⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5840,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7035,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u78 Z502 78),Z3750,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u27 Z1400 27),Z5321,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2227,(R (R Z6478 u24 24) u88 88),Z2227,Z2227⟩,⟨(R u121 Z2934 121),Z7174,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z716 78),Z4092,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u27 Z1565 27),Z5436,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2404,Z6778,Z2404,Z2404⟩,⟨(R u121 Z3142 121),(R (R Z7340 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z931,Z4448,Z931,Z931⟩,⟨Z1817,Z5716,Z1817,Z1817⟩,⟨Z2583,Z6918,Z2583,Z2583⟩,⟨Z3293,(R (R Z7641 u24 24) u88 88),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z19 65)⟩,⟨Z999,Z4532,Z999,Z999⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨Z2641,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2641,Z2641⟩⟩,⟨⟨(R Z190 u72 72),Z3595,Z7796,(R Z190 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4994,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2096 121),Z6012,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2784,(R Z7088 u108 108),Z2784,Z2784⟩⟩,⟨⟨Z569,Z3813,Z569,Z569⟩,⟨(R u85 Z1475 85),Z5365,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2248,(R Z6630 u108 108),Z2248,Z2248⟩,⟨(R u57 Z2954 57),(R (R Z7232 u24 24) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z765,Z4248,Z765,Z765⟩,⟨(R (R Z1631 u16 16) u24 24),Z5478,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2456 u40 40),Z6835,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3193,Z7387,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,(R (R Z7686 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),Z4600,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1896 101),Z5782,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2668 u56 56),Z6999,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3642,Z7844,(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z1363 27),Z5031,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2143,Z6155,Z2143,Z2143⟩,⟨Z2832,(R Z7121 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z630,Z3858,Z630,Z630⟩,⟨Z1515,Z5383,Z1515,Z1515⟩,⟨Z2329,Z6727,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7260,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4324,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5508,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2523 121),Z6872,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3210,(R (R Z7510 u24 24) u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z88,Z3445,Z7736,Z88⟩,⟨Z1112,Z4676,Z1112,Z1112⟩,⟨(R u101 Z1936 101),Z5804,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2690 120),Z7023,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z480 u14 14),Z3715,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1388 91),Z5270,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2194,(R (R Z6451 u24 24) u88 88),Z2194,Z2194⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z7155 u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u78 Z704 78),Z3891,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1542 78),Z5405,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u78 Z2371 78),Z6761,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R Z3101 u108 108),Z7288,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z906,Z4392,Z906,Z906⟩,⟨Z1773,Z5636,Z1773,Z1773⟩,⟨Z2563,Z6901,Z2563,Z2563⟩,⟨Z3267,(R Z7549 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z141,Z3542,Z7761,Z141⟩,⟨(R (R Z1170 u21 21) u24 24),Z4943,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u101 Z1995 101),Z5851,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7044,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,⟨(R u27 Z1404 27),Z5333,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2231,(R (R Z6485 u24 24) u88 88),Z2231,Z2231⟩,⟨(R u121 Z2938 121),Z7184,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,⟨(R u27 Z1572 27),Z5452,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2414,Z6800,Z2414,Z2414⟩,⟨(R u121 Z3150 121),Z7356,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z935,Z4464,Z935,Z935⟩,⟨Z1822,Z5725,Z1822,Z1822⟩,⟨Z2587,Z6927,Z2587,Z2587⟩,⟨(R u120 Z3299 120),(R (R Z7646 u24 24) u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R (R Z7674 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z1011 u24 24),Z4552,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1875 37),Z5763,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2646,(R (R Z6979 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R Z7821 u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1329,Z5011,Z1329,Z1329⟩,⟨(R u121 Z2109 121),(R (R Z6055 u24 24) u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2794 120),Z7093,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z587 u16 16),Z3818,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u85 Z1488 85),Z5370,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u37 Z2285 37),(R Z6640 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),(R (R Z7236 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4264,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1644 80),Z5485,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z6849 u108 108),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3197,Z7391,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z7691,(R u1 Z44 1)⟩,⟨(R u85 Z1069 85),Z4620,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5789,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u120 Z2674 120),Z7004,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3649,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1372 27),Z5039,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2161,(R Z6206 u108 108),Z2161,Z2161⟩,⟨(R u120 Z2837 120),Z7131,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z643 u14 14),Z3862,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1527,Z5390,Z1527,Z1527⟩,⟨Z2350,(R (R Z6736 u24 24) u88 88),Z2350,Z2350⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7272 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4340,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1734,Z5591,Z1734,Z1734⟩,⟨Z2541,Z6876,Z2541,Z2541⟩,⟨Z3234,Z7520,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,Z7740,(R u1 Z103 1)⟩,⟨(R u85 Z1126 85),Z4700,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1941 101),Z5815,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2697,Z7027,Z2697,Z2697⟩⟩,⟨⟨Z488,Z3727,Z488,Z488⟩,⟨(R u91 Z1392 91),Z5277,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2217 u108 108),(R (R Z6458 u24 24) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2917 57),Z7161,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4060,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u78 Z1546 78),Z5411,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2385,Z6768,Z2385,Z2385⟩,⟨(R u57 Z3106 57),Z7317,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z920,Z4416,Z920,Z920⟩,⟨Z1788,Z5663,Z1788,Z1788⟩,⟨Z2573,Z6908,Z2573,Z2573⟩,⟨Z3274,Z7560,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3568,(R Z7778 u108 108),(R u8 Z159 8)⟩,⟨(R u85 Z1187 85),Z4950,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1999 101),Z5861,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2760,Z7049,Z2760,Z2760⟩⟩,⟨⟨Z534,Z3762,Z534,Z534⟩,⟨(R u91 Z1424 91),Z5346,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2235,(R (R Z6490 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u121 Z2942 121),(R (R Z7203 u24 24) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z740,Z4196,Z740,Z740⟩,⟨(R u91 Z1586 91),Z5462,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2427,(R (R Z6820 u24 24) u88 88),Z2427,Z2427⟩,⟨Z3166,Z7360,Z3166,Z3166⟩⟩,⟨⟨(R u27 Z954 27),Z4480,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1832,Z5736,Z1832,Z1832⟩,⟨Z2591,(R (R Z6947 u24 24) u88 88),Z2591,Z2591⟩,⟨(R u120 Z3304 120),(R (R Z7650 u24 24) u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z3310 120),(R (R Z7656 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z4504,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1847,Z5751,Z1847,Z1847⟩,⟨Z2600,Z6955,Z2600,Z2600⟩⟩,⟨⟨Z176,Z3575,Z7787,Z176⟩,⟨Z1194,Z4960,Z1194,Z1194⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5942,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R Z2775 u56 56),Z7059,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),Z5355,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2240,(R Z6508 u108 108),Z2240,Z2240⟩,⟨(R u57 Z2947 57),Z7210,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4216,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1597 91),Z5467,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2433,(R (R Z6826 u24 24) u88 88),Z2433,Z2433⟩,⟨Z3178,(R Z7378 u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,(R (R Z7679 u24 24) u88 88),(R u65 Z33 65)⟩,⟨Z1018,Z4568,Z1018,Z1018⟩,⟨(R u37 Z1888 37),Z5771,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2655,Z6990,Z2655,Z2655⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3620,(R Z7829 u108 108),(R (R Z296 u69 69) u72 72)⟩,⟨Z1350,Z5019,Z1350,Z1350⟩,⟨Z2128,Z6089,Z2128,Z2128⟩,⟨Z2819,(R (R Z7112 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨Z593,Z3824,Z593,Z593⟩,⟨Z1502,Z5375,Z1502,Z1502⟩,⟨(R u101 Z2311 101),Z6714,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7248,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4288,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6855,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3203,(R (R Z7502 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R Z7712 u108 108),(R u65 Z65 65)⟩,⟨(R u85 Z1083 85),Z4644,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1913 37),Z5795,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2680 120),(R Z7016 u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3666,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z5048,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2167 u108 108),(R (R Z6354 u24 24) u88 88),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2850,(R Z7138 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z670 u69 69),Z3875,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1535,Z5396,Z1535,Z1535⟩,⟨(R Z2355 u14 14),Z6747,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨Z3074,Z7279,Z3074,Z3074⟩⟩,⟨⟨Z885,Z4364,Z885,Z885⟩,⟨Z1759,Z5609,Z1759,Z1759⟩,⟨Z2551,Z6891,Z2551,Z2551⟩,⟨Z3258,Z7528,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3509,(R Z7752 u108 108),(R u65 Z118 65)⟩,⟨(R u85 Z1131 85),Z4731,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1972 37),Z5829,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2729 101),Z7032,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u78 Z498 78),Z3746,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u27 Z1397 27),Z5318,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2224,(R (R Z6472 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z7170,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4080,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u27 Z1559 27),Z5432,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,Z6775,Z2392,Z2392⟩,⟨(R u121 Z3136 121),(R (R Z7337 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z927,Z4436,Z927,Z927⟩,⟨Z1813,Z5709,Z1813,Z1813⟩,⟨Z2580,Z6914,Z2580,Z2580⟩,⟨(R Z3285 u56 56),(R (R Z7638 u24 24) u88 88),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z4520,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1854,Z5755,Z1854,Z1854⟩,⟨Z2626,(R (R Z6971 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z187,Z3589,Z7793,Z187⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4984,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2076 57),(R (R Z5984 u24 24) u88 88),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2779 u56 56),(R (R Z7083 u24 24) u88 88),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3799,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1457,Z5361,Z1457,Z1457⟩,⟨Z2244,(R Z6574 u108 108),Z2244,Z2244⟩,⟨(R u57 Z2951 57),(R (R Z7228 u24 24) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4232,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1628 u24 24),Z5473,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2438,Z6830,Z2438,Z2438⟩,⟨Z3187,(R Z7382 u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R Z7683 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1031,Z4588,Z1031,Z1031⟩,⟨(R u101 Z1892 101),Z5776,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2662,Z6996,Z2662,Z2662⟩⟩,⟨⟨Z343,Z3637,Z7838,Z343⟩,⟨Z1356,Z5026,Z1356,Z1356⟩,⟨Z2135,Z6115,Z2135,Z2135⟩,⟨(R Z2829 u56 56),(R (R Z7116 u24 24) u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u80 Z608 80),Z3837,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1509,Z5380,Z1509,Z1509⟩,⟨(R u101 Z2320 101),Z6722,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,Z7254,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z822 80),Z4308,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5498,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2497 57),(R Z6866 u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3207,(R (R Z7507 u24 24) u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,Z7728,(R u65 Z69 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4664,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5800,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2686 120),(R Z7020 u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z455,Z3707,Z455,Z455⟩,⟨(R u91 Z1384 91),Z5221,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2172,Z6368,Z2172,Z2172⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7142,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u80 (R u78 Z701 78) 80),Z3883,(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨Z1539,Z5401,Z1539,Z1539⟩,⟨(R u78 Z2365 78),Z6755,(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨Z3091,Z7284,Z3091,Z3091⟩⟩,⟨⟨Z898,Z4380,Z898,Z898⟩,⟨Z1763,Z5623,Z1763,Z1763⟩,⟨Z2557,Z6896,Z2557,Z2557⟩,⟨Z3263,Z7537,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3536,Z7756,(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z4939,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5841,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u101 Z2738 101),Z7036,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u78 Z504 78),Z3752,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u27 Z1401 27),Z5322,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2228,(R (R Z6480 u24 24) u88 88),Z2228,Z2228⟩,⟨(R u121 Z2935 121),(R (R Z7176 u24 24) u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z717 78),Z4096,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u27 Z1566 27),Z5437,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2406,(R (R Z6794 u24 24) u88 88),Z2406,Z2406⟩,⟨(R u121 Z3143 121),(R (R Z7341 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z932,Z4452,Z932,Z932⟩,⟨Z1818,Z5718,Z1818,Z1818⟩,⟨Z2584,(R (R Z6920 u24 24) u88 88),Z2584,Z2584⟩,⟨Z3294,(R (R Z7642 u24 24) u88 88),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z1005,Z4536,Z1005,Z1005⟩,⟨(R u104 Z1863 104),Z5760,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2642,(R (R Z6976 u24 24) u88 88),Z2642,Z2642⟩⟩,⟨⟨Z191,Z3596,(R Z7818 u108 108),Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5003,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2100 121),Z6022,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2790 120),Z7090,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z580,Z3814,Z580,Z580⟩,⟨(R u85 Z1481 85),Z5366,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2249,(R Z6632 u108 108),Z2249,Z2249⟩,⟨(R u57 Z2955 57),(R (R Z7233 u24 24) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4252,Z768,Z768⟩,⟨(R (R Z1632 u16 16) u24 24),Z5479,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6837,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3194,Z7388,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,(R (R Z7687 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4604,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1898 101),Z5786,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2670 u56 56),Z7000,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3644,Z7846,(R Z352 u69 69)⟩,⟨(R u27 Z1364 27),Z5033,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2148,Z6158,Z2148,Z2148⟩,⟨(R u120 Z2833 120),Z7126,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z634,Z3859,Z634,Z634⟩,⟨Z1518,Z5384,Z1518,Z1518⟩,⟨Z2335,Z6728,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7261,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4328,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u121 Z2525 121),Z6873,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,(R (R Z7511 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3446,Z7737,(R u1 Z89 1)⟩,⟨Z1113,Z4684,Z1113,Z1113⟩,⟨(R u101 Z1937 101),Z5805,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2691 120),Z7024,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z481 u14 14),Z3716,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1389 91),Z5272,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2195,(R (R Z6452 u24 24) u88 88),Z2195,Z2195⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z7156 u108 108),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u78 Z705 78),Z3922,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u78 Z1543 78),Z5406,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2374 78),Z6762,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R Z3102 u108 108),(R (R Z7308 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z908,Z4396,Z908,Z908⟩,⟨Z1775,Z5638,Z1775,Z1775⟩,⟨Z2565,Z6903,Z2565,Z2565⟩,⟨Z3268,Z7554,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3563,Z7763,(R u8 Z147 8)⟩,⟨(R (R Z1172 u21 21) u24 24),Z4944,(R (R Z1172 u21 21) u24 24),(R (R Z1172 u21 21) u24 24)⟩,⟨(R u101 Z1996 101),Z5852,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7046 u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3757,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),Z5341,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2232,(R (R Z6486 u24 24) u88 88),Z2232,Z2232⟩,⟨(R u121 Z2939 121),Z7185,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z737,Z4116,Z737,Z737⟩,⟨(R u91 Z1580 91),Z5457,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,Z6801,Z2415,Z2415⟩,⟨Z3155,Z7357,Z3155,Z3155⟩⟩,⟨⟨Z936,Z4468,Z936,Z936⟩,⟨Z1826,Z5727,Z1826,Z1826⟩,⟨Z2588,Z6928,Z2588,Z2588⟩,⟨(R u120 Z3301 120),(R (R Z7647 u24 24) u88 88),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R (R Z7675 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R Z1012 u24 24),Z4553,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u37 Z1876 37),Z5765,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2647,(R (R Z6980 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R Z7822 u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1330,Z5013,Z1330,Z1330⟩,⟨Z2112,(R (R Z6056 u24 24) u88 88),Z2112,Z2112⟩,⟨Z2797,(R (R Z7107 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z588 u16 16),Z3820,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u85 Z1493 85),Z5371,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z2291 37),(R Z6644 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),(R (R Z7237 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4272,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1645,Z5487,Z1645,Z1645⟩,⟨(R u104 Z2463 104),Z6850,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3198,Z7392,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z7693,(R u1 Z45 1)⟩,⟨(R u85 Z1070 85),Z4624,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1905,Z5790,Z1905,Z1905⟩,⟨Z2676,Z7005,Z2676,Z2676⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3651,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u27 Z1374 27),Z5040,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2163,(R Z6208 u108 108),Z2163,Z2163⟩,⟨(R u120 Z2839 120),Z7132,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z644,Z3863,Z644,Z644⟩,⟨(R u78 Z1529 78),Z5391,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2351 u14 14),Z6737,(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7274 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4344,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨Z2542,Z6878,Z2542,Z2542⟩,⟨Z3236,Z7522,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3483,(R Z7748 u108 108),(R u1 Z104 1)⟩,⟨(R u85 Z1127 85),Z4704,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1958,Z5817,Z1958,Z1958⟩,⟨Z2700,Z7028,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z491 78),Z3729,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u91 Z1393 91),Z5278,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2219 u108 108),(R (R Z6460 u24 24) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2918 57),Z7163,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4064,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1548,Z5415,Z1548,Z1548⟩,⟨Z2386,Z6770,Z2386,Z2386⟩,⟨(R u57 Z3111 57),(R (R Z7332 u24 24) u88 88),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z921,Z4420,Z921,Z921⟩,⟨Z1791,Z5671,Z1791,Z1791⟩,⟨Z2574,(R Z6910 u108 108),Z2574,Z2574⟩,⟨Z3276,(R (R Z7633 u24 24) u88 88),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3569,(R Z7779 u108 108),(R u8 Z160 8)⟩,⟨(R u85 Z1188 85),Z4951,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2000 101),Z5862,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2762,Z7050,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z541 91),Z3763,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),Z5347,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2236,(R (R Z6491 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u121 Z2943 121),Z7205,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4200,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1590 91),Z5463,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2429,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2429,Z2429⟩,⟨Z3169,(R Z7363 u108 108),Z3169,Z3169⟩⟩,⟨⟨(R u91 Z964 91),Z4484,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1833,Z5737,Z1833,Z1833⟩,⟨Z2592,Z6949,Z2592,Z2592⟩,⟨(R u120 Z3305 120),(R (R Z7651 u24 24) u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38763 ok38763)
