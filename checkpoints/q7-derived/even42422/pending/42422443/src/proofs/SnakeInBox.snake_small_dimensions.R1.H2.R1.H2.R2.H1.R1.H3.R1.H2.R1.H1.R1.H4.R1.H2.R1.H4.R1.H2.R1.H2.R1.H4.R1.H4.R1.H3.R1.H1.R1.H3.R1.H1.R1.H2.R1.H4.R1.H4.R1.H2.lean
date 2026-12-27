import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s28548 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 810742502202319010) (lf 9371846792941266337816) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436416071) (lf 9372081013107238862932) (lf 5436416071) (lf 5436416071)) (node (lf 17114718443) (lf 792718201376342042) (lf 17114718443) (lf 17114718443))) (node (node (lf 5436219405) (lf 878294296917508126) (lf 5436219405) (lf 5436219405)) (node (lf 59926403915789) (lf 9371810766343270563868) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976533143) (lf 12013142084) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 8707908128071660404772) (lf 2089207) (lf 2089207))) (node (node (lf 1270046982769172498) (lf 954870335063883822) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1098977826827436180) (lf 7822257249148155150376) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862815) (lf 8117306059743079727116) (lf 140202833862815) (lf 140202833862815)) (lf 17249067261)) (node (node (lf 122608365609119) (lf 1117002671837872200) (lf 122608365609119) (lf 122608365609119)) (node (lf 8388976669) (lf 9371846805035894243374) (lf 8388976669) (lf 8388976669)) (node (lf 108203214782563847118798886) (lf 7305703364793423233038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440943))) (node (node (node (lf 873787397950750854) (lf 878294296514854936) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15503581351) (lf 6346436651858344083484) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 135799081828364) (lf 1794187) (lf 1794187)) (node (lf 140753462198504) (lf 738678305187987488) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 83417800140907063963435012) (lf 1035935127282958366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468943) (lf 9371909845535072895004) (lf 7449468943) (lf 7449468943)) (node (lf 6510256201) (lf 130853897093200) (lf 6510256201) (lf 6510256201)) (node (lf 16980598971) (lf 1153018270220681264) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944730714125) (lf 900827139937992756) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (node (lf 8657838173) (lf 1062926485121695756) (lf 8657838173) (lf 8657838173)) (lf 17248821441)) (node (node (lf 4362346527) (lf 1026938372113596502) (lf 4362346527) (lf 4362346527)) (node (lf 12953575599) (lf 9298023806540972556346) (lf 12953575599) (lf 12953575599)) (node (lf 57731273498665) (lf 8117459183229922230286) (lf 57731273498665) (lf 57731273498665)) (lf 3350935))) (node (node (node (lf 11342651527) (lf 711654512359882780) (lf 11342651527) (lf 11342651527)) (node (lf 11879653541) (lf 7379472334386467536924) (lf 11879653541) (lf 11879653541)) (node (lf 16040845519) (lf 806241100255068180) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1153009474127560736) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248530) (lf 1026927928699289640) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288719401) (lf 8412490003615593103390) (lf 3288719401) (lf 3288719401)) (node (lf 14832853147) (lf 5682263784414951669772) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719085) (lf 1044956066809086020) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223397525) (lf 963877535123947578) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 9150422824656682041388) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 8707908114877520871436) (lf 6913040483) (lf 6913040483)) (lf 3293461)) (node (node (lf 123708011454621) (lf 1144037463741677664) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 9371954898024021098554) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712016101) (lf 8117261028144852451348) (lf 16712016101) (lf 16712016101)) (lf 3227993))) (node (node (node (lf 1171471) (lf 954848892238331932) (lf 1171471) (lf 1171471)) (node (lf 401453) (lf 7084360458003596869660) (lf 401453) (lf 401453)) (node (lf 5704818709) (lf 1062947929088426016) (lf 5704818709) (lf 5704818709)) (node (lf 16980582645) (lf 8707655926492527198244) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1008913530458210348) (lf 2214797333) (lf 2214797333)) (node (lf 864788446912544936) (lf 7084324435803647606824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053717661) (lf 8559982881516640485388) (lf 139103053717661) (lf 139103053717661)) (node (lf 140203773386943) (lf 1062970465587003472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18144022454295) (lf 1026926277485690944) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389140539) (lf 9150611975841031946284) (lf 8389140539) (lf 8389140539)) (node (lf 107598678076773038304034852) (lf 9445426598155821203470) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3227941)) (node (node (lf 55528894341157) (lf 1144052853146370172) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910847266820) (lf 8486466154184659615816) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 68726792429613) (lf 1062930883168206868) (lf 68726792429613) (lf 68726792429613)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 1026919682631073957) (lf 8265105198911463276568) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874309) (lf 9298194964217533874272) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 990876586591420442) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 878297595452440606) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 135805256138820) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034793) (lf 1044931877553078320) (lf 8658034793) (lf 8658034793))) (node (node (lf 120407060603027) (lf 1026916381881040942) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515699) (lf 9150422822457658785832) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 792710504794947596) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969537)) (node (node (lf 122606218043535) (lf 963886881576763476) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 8560081961807954444302) (lf 131407277777063) (lf 131407277777063)) (lf 3473717))) (node (node (node (lf 4630683653) (lf 837753102903230488) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 7084306414808068325404) (lf 57727649128485) (lf 57727649128485)) (node (lf 761937) (lf 1112510063635562508) (lf 761937) (lf 761937)) (node (lf 140753462165680) (lf 792721500716531744) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 83418980840616371454885892) (lf 878296496611885096) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131403519221903) (lf 9298167905236374257692) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704851481) (lf 5682236762817187397644) (lf 5704851481) (lf 5704851481)) (node (lf 16846119099) (lf 8560289146082511536176) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 1026919680415924276) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 9372080988917983051816) (lf 3825639465) (lf 3825639465)) (node (lf 6510223393) (lf 8560181039900245147660) (lf 6510223393) (lf 6510223393)) (lf 3514795)) (node (node (lf 4362346521) (lf 1117010368419266646) (lf 4362346521) (lf 4362346521)) (node (lf 12819325087) (lf 8265096210403906191418) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 1071934784022380558) (lf 66527500738633) (lf 66527500738633)) (lf 3178821))) (node (node (node (lf 13423018118) (lf 774704907143184412) (lf 13423018118) (lf 13423018118)) (node (lf 12416589993) (lf 8412490002516081475612) (lf 12416589993) (lf 12416589993)) (node (lf 6510223433) (lf 98416626008090) (lf 6510223433) (lf 6510223433)) (node (lf 1859763) (lf 1044923081460154400) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 4362477609) (lf 7822257243650597011486) (lf 4362477609) (lf 4362477609)) (node (lf 14698569883) (lf 666609715228344332) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131228) (lf 1153043558988234820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 1026927929907249210) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416524441) (lf 9298023798844391161900) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 6493920524759159963662) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 1008911880453079196) (lf 1117018065000661092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 9371972912422530613306) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899561) (lf 8117288049742616723476) (lf 136904835899561) (lf 136904835899561)) (lf 3277151))) (node (node (node (lf 927828394254614662) (lf 1008892087766876188) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3020201997) (lf 7379535384781250838556) (lf 3020201997) (lf 3020201997)) (node (lf 134155184283858) (lf 135800692441124) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549861) (lf 1044925280483311652) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 1116987274916986924) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 9150359772062875484200) (lf 1532083) (lf 1532083)) (node (lf 1135028616763703452) (lf 6493974566855176880140) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 1062971565098647632) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915351) (lf 1116999922857476160) (lf 52228882915351) (lf 52228882915351)) (node (lf 3959791645) (lf 9372062976718496792620) (lf 3959791645) (lf 3959791645)) (node (lf 134706081112293) (lf 8117288046444081840142) (lf 134706081112293) (lf 134706081112293)) (lf 3408169)) (node (node (lf 88255274414894044026257412) (lf 7822122132363240767512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1468220762355195910) (lf 9371954905720602493000) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 139104127639781) (lf 1062930883168305172) (lf 139104127639781) (lf 139104127639781)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 6346391615862070296604) (lf 6912598055) (lf 6912598055)) (node (lf 15570903238) (lf 1112467182681440268) (lf 15570903238) (lf 15570903238)) (node (lf 16040960177) (lf 891797393983979546) (lf 16040960177) (lf 16040960177))) (node (node (lf 10403111059) (lf 878307491057238046) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 8265096193911231774748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120885333) (lf 108863664291910) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284664) (lf 891809488611885104) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043492070650799079562) (lf 1116999921649516590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023609) (lf 8412580081105698816040) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 8707655913298387664908) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751841)) (node (node (lf 8191210140627843104918) (lf 1026937276360065108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 891790796243107854) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408183))) (node (node (node (lf 1171591) (lf 963877532842246168) (lf 1171591) (lf 1171591)) (node (lf 10920940896786378440740) (lf 8412471988117571960860) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 892997) (lf 792711603165724686) (lf 892997) (lf 892997)) (node (lf 2023669) (lf 8707655924293503942688) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 878307491728326696) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071953480082833550) (lf 9298185919634883772444) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120967193) (lf 639588117464072204) (lf 8120967193) (lf 8120967193)) (node (lf 70926889492573) (lf 990900775847247940) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129505521685) (lf 1135014320561684532) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362543129) (lf 6862999537914772619308) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 1062926485121794060) (lf 123710025212065) (lf 123710025212065)) (lf 3211535)) (node (node (lf 88521357631641) (lf 1026943869671735392) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 9298113878533520130106) (lf 17114325151) (lf 17114325151)) (node (lf 13282128667113555558440) (lf 9445723835731228196878) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509))) (node (node (node (lf 1155211) (lf 810733704162213916) (lf 1155211) (lf 1155211)) (node (lf 3959808045) (lf 6862972507520915324956) (lf 3959808045) (lf 3959808045)) (node (lf 14295916691) (lf 1112485875721568288) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 8560280130087163756576) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 878300894926897196) (lf 10268893319) (lf 10268893319)) (node (lf 11879702701) (lf 9298113863140357341214) (lf 11879702701) (lf 11879702701)) (node (lf 68725987057749) (lf 9445399575458545303564) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548161054703836) (lf 1071986461069115460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506840682637) (lf 1135009370007896122) (lf 121506840682637) (lf 121506840682637)) (node (lf 483355) (lf 9150485875051465343020) (lf 483355) (lf 483355)) (node (lf 59930162520133) (lf 8559955861018387841038) (lf 59930162520133) (lf 59930162520133)) (lf 3326235)) (node (node (lf 303139) (lf 1144039662764933220) (lf 303139) (lf 303139)) (node (lf 1153027620231119008) (lf 9371846814931498893376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835670185) (lf 792714902841458708) (lf 136904835670185) (lf 136904835670185)) (lf 3514795))) (node (node (node (lf 2214715405) (lf 1035913685531148316) (lf 2214715405) (lf 2214715405)) (node (lf 7315234829) (lf 8412553052910864777244) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269653364884) (lf 1112497971423395888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 8560181053094384680996) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 1144021519279570988) (lf 12416458905) (lf 12416458905)) (node (lf 3557072917) (lf 9150368779262130241576) (lf 3557072917) (lf 3557072917)) (node (lf 53332690001951) (lf 8560009903114404757516) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 1153051255569743952) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357615255) (lf 1144021520621748288) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362510365) (lf 8264952088618760306734) (lf 4362510365) (lf 4362510365)) (node (lf 1099008067021611234) (lf 6493992582353198022670) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3522857)) (node (node (lf 125905424130211) (lf 6641602569237720039448) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 9372081006510169096264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484269) (lf 720660607338283034) (lf 16980484269) (lf 16980484269)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 1695883) (lf 1112477078286237708) (lf 1695883) (lf 1695883)) (node (lf 17248919785) (lf 1153006175592775706) (lf 17248919785) (lf 17248919785))) (node (node (lf 29139004497941) (lf 1008893187278503966) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 122057803939920) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 999895880608383024) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 837768496066019380) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 9371846801737359360040) (lf 1564839) (lf 1564839)) (node (lf 6510338129) (lf 76971183210508) (lf 6510338129) (lf 6510338129)) (lf 141304224555201)) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9298023803242437673012) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 1062927584633323534) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178813))) (node (node (node (lf 10134610055) (lf 1035935126880305176) (lf 10134610055) (lf 10134610055)) (node (lf 11342766245) (lf 6420241642551826022428) (lf 11342766245) (lf 11342766245)) (node (lf 892941) (lf 98415820800014) (lf 892941) (lf 892941)) (node (lf 2007219) (lf 990879885126303776) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 963877533915988008) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 12691900407449651839000) (lf 8190993956846249820172) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 114852675792889672658419804) (lf 127550328799300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946329101) (lf 900822189384204346) (lf 1946329101) (lf 1946329101)) (node (lf 8120639513) (lf 7084387488397454164012) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214564941984) (lf 8560280119092047478796) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178773)) (node (node (lf 123705863954585) (lf 1117015865977405536) (lf 123705863954585) (lf 123705863954585)) (node (lf 8657575969) (lf 8412724206189379584058) (lf 8657575969) (lf 8657575969)) (node (lf 15638257865) (lf 9445795893325266255886) (lf 15638257865) (lf 15638257865)) (lf 3260743))) (node (node (node (lf 3020136461) (lf 864776899690758172) (lf 3020136461) (lf 3020136461)) (node (lf 163831125213218) (lf 8412499009715336232988) (lf 163831125213218) (lf 163831125213218)) (node (lf 8043744303020015894674) (lf 135800424103968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 7305703376888051138596) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546503) (lf 900827139401121836) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 9298275992726942973982) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510733455517) (lf 693631312992616460) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634747966) (lf 1071965570347958342) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990879889489084556) (lf 954870336271843392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451504287898) (lf 8412724198492798189612) (lf 137451504287898) (lf 137451504287898)) (node (lf 59930162274341) (lf 693632412504244238) (lf 59930162274341) (lf 59930162274341)) (lf 3211553)) (node (node (lf 1351717) (lf 1135043454868357240) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8412670170690432434248) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 81369229721620) (lf 16846266603) (lf 16846266603)) (lf 3539301))) (node (node (node (lf 5436088335) (lf 1134992877333479452) (lf 5436088335) (lf 5436088335)) (node (lf 7315267629) (lf 7822284264148849655836) (lf 7315267629) (lf 7315267629)) (node (lf 6376054855) (lf 1112516663121346608) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 1044925280483409956) (lf 1040503) (lf 1040503))) (node (node (lf 10404224882845128286226) (lf 864786795295408174) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 9150395800859894513704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1576329145255452702) (lf 6493992581253686394892) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70926889590849)) (node (node (lf 88521357582479) (lf 1026930675532202056) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389140509) (lf 9297996778346138517550) (lf 8389140509) (lf 8389140509)) (node (lf 1099008067021611172) (lf 8117306060842591354894) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260715)) (node (node (lf 99517413531813) (lf 9298023787849274884120) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9298167936022699835476) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 8560009910810986151962) (lf 69826438291503) (lf 69826438291503)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 1026915284316102818) (lf 7896161310237346398232) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718439) (lf 792718202181648410) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219425) (lf 774706006654812190) (lf 5436219425) (lf 5436219425)) (node (lf 7315234829) (lf 7822320292945868685340) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951430) (lf 16576544836) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 891809487940780080) (lf 2023655) (lf 2023655))) (node (node (lf 87421711769747) (lf 963865987097739310) (lf 87421711769747) (lf 87421711769747)) (node (lf 466983) (lf 8264979106917989695528) (lf 466983) (lf 466983)) (node (lf 140202699612375) (lf 8191093036038052151308) (lf 140202699612375) (lf 140202699612375)) (lf 141304359002337)) (node (node (lf 87421577519247) (lf 1135017070347386952) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658630516849915559964) (lf 8265096203806836424750) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 108203214755541699262988326) (lf 792711605111881742) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 878296495538143256) (lf 1409392645) (lf 1409392645)) (node (lf 15503515783) (lf 6420223628153316507676) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 1112497969007476748) (lf 1925259) (lf 1925259)) (node (lf 1153052362330144944) (lf 8560027928508030550048) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 83418980732527781374738436) (lf 1116999920575774750) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122137102) (lf 8412724189696705167388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120967253) (lf 140749501890640) (lf 8120967253) (lf 8120967253)) (node (lf 17114816731) (lf 8191345257408394657840) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378261) (lf 954870335466537012) (lf 1946378261) (lf 1946378261)) (node (lf 2023575) (lf 9371954888128416448552) (lf 2023575) (lf 2023575)) (node (lf 6510321697) (lf 1071933684510654476) (lf 6510321697) (lf 6510321697)) (lf 9482770506747171569856)) (node (node (lf 6509830175) (lf 1026938375871692886) (lf 6509830175) (lf 6509830175)) (node (lf 12953575583) (lf 8486403096093294919738) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755017) (lf 990869989521752078) (lf 66527500755017) (lf 66527500755017)) (lf 3440961))) (node (node (node (lf 13490135175) (lf 878288799225069596) (lf 13490135175) (lf 13490135175)) (node (lf 128104984289445) (lf 7822194192156302082076) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972559) (lf 98416223354900) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 891800692518862880) (lf 2056403) (lf 2056403))) (node (node (lf 954862087519273109) (lf 1035935127954047016) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4362477615) (lf 9371720695450234617886) (lf 4362477615) (lf 4362477615)) (node (lf 14967070931) (lf 5903624713299868942348) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 1062970465587003460) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223397517) (lf 1008908580441292858) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 9297996777246626889772) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 8781713105571002810380) (lf 15504023779) (lf 15504023779)) (lf 3326229)) (node (node (lf 123708011454617) (lf 1035953267949748324) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 8486529196882861523002) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638241481) (lf 9445426601454356086804) (lf 15638241481) (lf 15638241481)) (lf 3342681))) (node (node (node (lf 3154370575) (lf 954870333855924252) (lf 3154370575) (lf 3154370575)) (node (lf 3288702989) (lf 8264952078723155656732) (lf 3288702989) (lf 3288702989)) (node (lf 51132995510293) (lf 792723697793630244) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 891802890871013412) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345598996) (lf 1026915282369413164) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 434227) (lf 7379472340983537303592) (lf 434227) (lf 434227)) (node (lf 1135030266232520916) (lf 8707556834106585333772) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445881521099734106302) (lf 1071977664975962192) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18144022454287) (lf 1026927930309902400) (lf 18144022454287) (lf 18144022454287)) (node (lf 3959857197) (lf 9371972904725949218860) (lf 3959857197) (lf 3959857197)) (node (lf 130307766132963) (lf 6493974567954688507918) (lf 130307766132963) (lf 130307766132963)) (lf 3260709)) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 1639378441399468076) (lf 891794095449096212) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3539303)))) (node (node (node (node (lf 1161947396767268868) (lf 3187075) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9298276029010826690656) (lf 7047028805) (lf 7047028805)) (node (lf 9372022478413690945710) (lf 999883785980379162) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 878300893987373086) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 9150485866255372320796) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798001593970114710) (lf 129754385449028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 1062946276330995760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102815008776339) (lf 1026927929101942830) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 9297996775047603634216) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 7305703363693911605260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17249067233)) (node (node (lf 122608365592719) (lf 1008922874092453972) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 9150611976940543574062) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 8707655914397899292686) (lf 128108608413863) (lf 128108608413863)) (lf 3506485))) (node (node (node (lf 4630814725) (lf 878307490654584856) (lf 4630814725) (lf 4630814725)) (node (lf 10920724719606218145828) (lf 7379454319987958022172) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 893009) (lf 1112511163147206668) (lf 893009) (lf 893009)) (node (lf 140753327947952) (lf 8117360113933724549152) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 83418980840616371656237060) (lf 878297596123529256) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 9371954881531346681884) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120868889) (lf 5903597691702104670220) (lf 8120868889) (lf 8120868889)) (node (lf 9372081034554964132026) (lf 8707908134668730171440) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241361947) (lf 1026927929504596020) (lf 6241361947) (lf 6241361947)) (node (lf 3825639449) (lf 7822203208151649861676) (lf 3825639449) (lf 3825639449)) (node (lf 8657838113) (lf 990868890010124300) (lf 8657838113) (lf 8657838113)) (lf 3547567)) (node (node (lf 6509830169) (lf 1135024766928781398) (lf 6509830169) (lf 6509830169)) (node (lf 17114325179) (lf 8412670162993851039802) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 1152999578523009038) (lf 66527500738601) (lf 66527500738601)) (lf 3195205))) (node (node (node (lf 13423149190) (lf 878296495806578716) (lf 13423149190) (lf 13423149190)) (node (lf 15637815465) (lf 8486276978811053899804) (lf 15637815465) (lf 15637815465)) (node (lf 1728595) (lf 98416626106394) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1062937480238071840) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 8264979101420431556638) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846119067) (lf 666609716033650700) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606975724) (lf 1062977062656868420) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572230797) (lf 1035935129162006586) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622825) (lf 9371810775139363586092) (lf 16711622825) (lf 16711622825)) (node (lf 15772442787) (lf 666610814739972110) (lf 15772442787) (lf 15772442787)) (lf 3244315)) (node (node (lf 1008911880453079192) (lf 1135032459752079460) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 9150620990736868098106) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712016073) (lf 8560009907512451268628) (lf 16712016073) (lf 16712016073)) (lf 3318163))) (node (node (node (lf 927837190347636870) (lf 1008913529384468508) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7315234853) (lf 7822257242551085383708) (lf 7315234853) (lf 7315234853)) (node (lf 120960574963860) (lf 98417297195044) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549845) (lf 1062939679261229092) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 1116999921515298860) (lf 10805780629) (lf 10805780629)) (node (lf 1466531) (lf 7084333443002902364200) (lf 1466531) (lf 1466531)) (node (lf 1135030266232471708) (lf 720652910756888588) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023841401) (lf 1071978764487606352) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52228882915343) (lf 1135012668542779456) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389091373) (lf 9372080991117006307372) (lf 8389091373) (lf 8389091373)) (node (lf 130307766132901) (lf 8560009904213916385294) (lf 130307766132901) (lf 130307766132901)) (lf 3424553)) (node (node (lf 88255274414894044227608580) (lf 6420178589958019465240) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1468229558448218118) (lf 9371972920119112007752) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 139104127639725) (lf 1071938082557263892) (lf 139104127639725) (lf 139104127639725)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 6862900449926877265948) (lf 11342766243) (lf 11342766243)) (node (lf 1695939) (lf 806229005090111500) (lf 1695939) (lf 1695939)) (node (lf 17248936169) (lf 990876586591518746) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161240211) (lf 900827138461597726) (lf 14161240211) (lf 14161240211)) (node (lf 129754184654988) (lf 8412670146501176623132) (lf 129754184654988) (lf 129754184654988)) (node (lf 5839167513) (lf 135802974240838) (lf 5839167513) (lf 5839167513)) (node (lf 1121531563521933496) (lf 8117459201921619902512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539944263818) (lf 1135002772938129454) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564851) (lf 8486367057400671240232) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 8781442889593360089100) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751809)) (node (node (lf 8191210140627843104910) (lf 1035944475614822484) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 8264979113515059462196) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 78070694838286) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424567))) (node (node (node (lf 1237127) (lf 1008913529116033048) (lf 1237127) (lf 1237127)) (node (lf 10920940896786848227366) (lf 8486258964412544385052) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 565261) (lf 806241099852414990) (lf 565261) (lf 565261)) (node (lf 2056437) (lf 8781442900588476366880) (lf 2056437) (lf 2056437))) (node (node (lf 99516339658901) (lf 900827139132686376) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176731410574) (lf 9150620974244193681436) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120770585) (lf 7305550241306580729868) (lf 8120770585) (lf 8120770585)) (node (lf 8658067565) (lf 1044943972181000260) (lf 8658067565) (lf 8658067565))) (node (node (lf 2214830093) (lf 1144021519816441908) (lf 2214830093) (lf 2214830093)) (node (lf 8120705081) (lf 7084360466799689891884) (lf 8120705081) (lf 8120705081)) (node (lf 141302345474209) (lf 1071933684510752780) (lf 141302345474209) (lf 141302345474209)) (lf 3293455)) (node (node (lf 106113677910173) (lf 1026943873429831776) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 9371900854828492554298) (lf 1581121) (lf 1581121)) (node (lf 13282196222757233557544) (lf 8560289127390813863950) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162439))) (node (node (node (lf 1171595) (lf 878300893853155356) (lf 1171595) (lf 1171595)) (node (lf 1342104577880981538) (lf 7084333436405832597532) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698602707) (lf 98417028661280) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8781641058972081029152) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 837764098019508268) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 9150593953745941037086) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332555767837) (lf 5903651734897633214476) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609204256988) (lf 990900775847329862) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572181645) (lf 1135014320964337722) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466155454618) (lf 9298113870836938735660) (lf 104466155454618) (lf 104466155454618)) (node (lf 59930430971973) (lf 9445399576558056931342) (lf 59930430971973) (lf 59930430971973)) (lf 3359007)) (node (node (lf 11208532131) (lf 1117019164512288870) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231053472) (lf 8265096213702441074752) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9150634525732254580904) (lf 792714903646765076) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391845))) (node (node (node (lf 3288457229) (lf 1035935127148740636) (lf 3288457229) (lf 3288457229)) (node (lf 3288703013) (lf 9150422815860589019164) (lf 3288703013) (lf 3288703013)) (node (lf 134155184283796) (lf 98418102501424) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443416757) (lf 8781541981979301953572) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278484) (lf 878300895061114926) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93091568007182266614972436) (lf 6862999535715749363752) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701855) (lf 8707583855704349605900) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 9445732885811436437596) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521357615247) (lf 954873085252239432) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140533) (lf 9297969756748374245422) (lf 8389140533) (lf 8389140533)) (node (lf 1062977070778040484) (lf 738668408778031118) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162411)) (node (node (lf 99517413499043) (lf 7084360455804573614104) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 8265105231896812109908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127590573) (lf 720660608143589402) (lf 139104127590573) (lf 139104127590573)) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 8412426952121298173980) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 806241099718197260) (lf 1794243) (lf 1794243)) (node (lf 15906709681) (lf 8191345245313766752282) (lf 15906709681) (lf 15906709681))) (node (node (lf 46731190542357) (lf 1008913529518686238) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719375) (lf 9371900838335818137628) (lf 3288719375) (lf 3288719375)) (node (lf 8120885321) (lf 127555362160720) (lf 8120885321) (lf 8120885321)) (node (lf 8389615675) (lf 1044931877553176624) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236565) (lf 878304193998700596) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 9150539916047970631720) (lf 1564823) (lf 1564823)) (node (lf 8657838175) (lf 990868890010025996) (lf 8657838175) (lf 8657838175)) (lf 17249018081)) (node (node (lf 2214846493) (lf 1144030866671910996) (lf 2214846493) (lf 2214846493)) (node (lf 8523341871) (lf 9371846808334429126708) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1071934784022282254) (lf 1908841) (lf 1908841)) (lf 3244349))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 11879653543) (lf 6641602571436743295004) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 135799216144398) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 999887084515262496) (lf 2056439) (lf 2056439))) (node (node (lf 810733705035423890) (lf 1008898684836642856) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 26941189365801) (lf 9297915704756752678942) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 8559928838321111941132) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768237) (lf 129749620490308) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237020685) (lf 900827140340645946) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526453) (lf 7379535393577343860780) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564941984) (lf 9445723834631716569100) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195157)) (node (node (lf 123708011454623) (lf 1135030260728823904) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862469153) (lf 8486511182484352008250) (lf 70922862469153) (lf 70922862469153)) (node (lf 15638257833) (lf 6493947549655459119124) (lf 15638257833) (lf 15638257833)) (lf 3293511))) (node (node (node (lf 94568470126730) (lf 878307490923020316) (lf 94568470126730) (lf 94568470126730)) (node (lf 163831125229602) (lf 9150368772665060474908) (lf 163831125229602) (lf 163831125229602)) (node (lf 1744981) (lf 1112510064977739808) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 792723699739787300) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 954870334929666092) (lf 14429708439) (lf 14429708439)) (node (lf 11879686313) (lf 6420241649148895789096) (lf 11879686313) (lf 11879686313)) (node (lf 139103322218709) (lf 693631313797922828) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138711704186634616894) (lf 8560280150977884684358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990878240020267148) (lf 963877535526600768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362559541) (lf 9298167914032467279916) (lf 4362559541) (lf 4362559541)) (node (lf 107598678076773038304280612) (lf 693632413309550606) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244321)) (node (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8486457146985404858440) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 990873288056537108) (lf 16040943843) (lf 16040943843)) (lf 3359079))) (node (node (node (lf 5436219407) (lf 1135014318951071772) (lf 5436219407) (lf 5436219407)) (node (lf 59926672416781) (lf 8265006121918684200988) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641470535) (lf 1153019922709741616) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 1062939679261327396) (lf 974951) (lf 974951))) (node (node (lf 1270031589472165906) (lf 878307492130979886) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1098979476296319140) (lf 9297969753449839362088) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195679) (lf 738667309266403340) (lf 123710025195679) (lf 123710025195679)) (lf 70926889394241)) (node (node (lf 122606352326807) (lf 1026930679290298440) (lf 122606352326807) (lf 122606352326807)) (node (lf 3557138461) (lf 7822284274044454305838) (lf 3557138461) (lf 3557138461)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 125905692598437) (lf 7896107267041817853976) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 9298185950421209350228) (lf 44535120453701) (lf 44535120453701)) (node (lf 201218077802542) (lf 8707583863400931000346) (lf 201218077802542) (lf 201218077802542)) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1026919682362613922) (lf 8265096191712208519192) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7047028807) (lf 9298167937122211463254) (lf 7047028807) (lf 7047028807)) (node (lf 16040911023) (lf 8117360110635189665818) (lf 16040911023) (lf 16040911023))) (node (node (lf 1225005489071439884) (lf 878296495940796446) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 97318390243469) (lf 8265042150715703230492) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 135804450734148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 96762392510512) (lf 2023639) (lf 2023639))) (node (node (lf 102815008792731) (lf 963877534318641198) (lf 102815008792731) (lf 102815008792731)) (node (lf 319511) (lf 8412553059507934543912) (lf 319511) (lf 319511)) (node (lf 122610245099679) (lf 8560027917512914272268) (lf 122610245099679) (lf 122610245099679)) (lf 141304359002305)) (node (node (lf 105014032031887) (lf 1144024265844047944) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126495326236) (lf 8412670156396781273134) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 131407277777123) (lf 8117360104038119899150) (lf 131407277777123) (lf 131407277777123)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 783709907374686232) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 6641584557038233780252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398139018) (lf 98415686582284) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 130857723297968) (lf 8707601881097975398432) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 83418980840616371656237074) (lf 1135014319085289502) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318524477583) (lf 8486511165991677591580) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510256153) (lf 1112516666208354398) (lf 6510256153) (lf 6510256153)) (node (lf 17114816699) (lf 8560280138883256778800) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069845) (lf 963877534721294388) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076653869361316282518) (lf 9298194933431208296488) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 1152998479011282956) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 4362346525) (lf 1035945575126450262) (lf 4362346525) (lf 4362346525)) (node (lf 17114341567) (lf 9150485882748046737466) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 1044913185855504398) (lf 66527500754985) (lf 66527500754985)) (lf 3522881))) (node (node (node (lf 13490266265) (lf 756690508633669660) (lf 13490266265) (lf 13490266265)) (node (lf 12416524453) (lf 7895981168451274506268) (lf 12416524453) (lf 12416524453)) (node (lf 16040714383) (lf 98416223453204) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 990879885126402080) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1116985075893731368) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 7084360459103108497438) (lf 3288703017) (lf 3288703017)) (node (lf 16846151899) (lf 6051198665889813790732) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 1153042459476590660) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682651) (lf 1008913531397734458) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 7896071249239915102252) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 5682263785514463297550) (lf 15772459235) (lf 15772459235)) (lf 3490073)) (node (node (lf 864779649745649816) (lf 1035953271707844708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241449) (lf 720657308803399700) (lf 15638241449) (lf 15638241449)) (lf 3211615))) (node (node (node (lf 1215997190170861574) (lf 963856091493089308) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7315267629) (lf 9297969746852769595420) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785941) (lf 806241101328810020) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 90165322743844) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929301) (lf 1026927928967725100) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 8412490009113151242280) (lf 483379) (lf 483379)) (node (lf 1008927827197329564) (lf 9445426597056309575692) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881521099733975230) (lf 1153042459476590672) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52229017165851) (lf 1035935129564659776) (lf 52229017165851) (lf 52229017165851)) (node (lf 3959857181) (lf 9150620983040286703660) (lf 3959857181) (lf 3959857181)) (node (lf 128108474425509) (lf 720654010268516366) (lf 128108474425509) (lf 128108474425509)) (lf 3309861)) (node (node (lf 88255274414894044227608610) (lf 6641530511643681980440) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687899719) (lf 9371909869724328706120) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 990873288056635412) (lf 15906726117) (lf 15906726117)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 9150593950447406153752) (lf 3154452519) (lf 3154452519)) (node (lf 7047094345) (lf 9372063005305799114848) (lf 7047094345) (lf 7047094345)) (node (lf 16040960233) (lf 1044919782925172762) (lf 16040960233) (lf 16040960233))) (node (node (lf 10403094675) (lf 837756401438113822) (lf 10403094675) (lf 10403094675)) (node (lf 96768634421388) (lf 9298059818845317169180) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510272597) (lf 135805524607044) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284712) (lf 1071953475719954480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407194820755) (lf 1035935128356700206) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515687) (lf 7822284270745919422504) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 792710505600253964) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17249067201)) (node (node (lf 7010483411371519295630) (lf 1008922877850550356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 9371972905825460846638) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 8781442890692871716878) (lf 131407143526599) (lf 131407143526599)) (lf 3522869))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 7822176177757792567324) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 663565) (lf 1112516660705427468) (lf 663565) (lf 663565)) (node (lf 958563) (lf 8191147090228696973344) (lf 958563) (lf 958563))) (node (node (lf 86321931657363) (lf 878300894658461736) (lf 86321931657363) (lf 86321931657363)) (node (lf 855780697969049742) (lf 8486529180390187106332) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967241) (lf 6051171644292049518604) (lf 8120967241) (lf 8120967241)) (node (lf 2072701) (lf 8781695110963702595632) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 1035935128759353396) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639541) (lf 8412499018511429255212) (lf 8120639541) (lf 8120639541)) (node (lf 106390194929471084095471648) (lf 999876089399083020) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3383707)) (node (node (lf 6510092321) (lf 1144031962425442390) (lf 6510092321) (lf 6510092321)) (node (lf 12819226783) (lf 8486457139288823463994) (lf 12819226783) (lf 12819226783)) (node (lf 57731139051561) (lf 8191345238716696985614) (lf 57731139051561) (lf 57731139051561)) (lf 3227973))) (node (node (node (lf 109962438312070) (lf 783712106397941788) (lf 109962438312070) (lf 109962438312070)) (node (lf 15637881001) (lf 9150359765465805717532) (lf 15637881001) (lf 15637881001)) (node (lf 5839167571) (lf 1112511164086730778) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1071944679627030560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 878297596391964716) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 9298023791147809767454) (lf 97318524526761) (lf 97318524526761)) (node (lf 9224371956933029675162) (lf 8117234002149041668108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 1071984262045827140) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88521223348365) (lf 1116994971498381370) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 8412616112101741101100) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 666610815545278478) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083)) (node (node (lf 1008911880453062808) (lf 1135032463510175844) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 869299194036617376) (lf 9298194943326812946490) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712016041) (lf 738671707312914452) (lf 16712016041) (lf 16712016041)) (lf 3342687))) (node (node (node (lf 927837191354310794) (lf 1026906486276390940) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 368653) (lf 7896044218846057807900) (lf 368653) (lf 368653)) (node (lf 1098999269653364884) (lf 98418102403120) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549813) (lf 1071946878650187812) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349909) (lf 1135001673426501676) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 8412499016312405999656) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 720652911562194956) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 1153043558988234832) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86440483642843358226989070) (lf 1135014321366990912) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389091357) (lf 7379508373079091216430) (lf 8389091357) (lf 8389091357)) (node (lf 134705812644005) (lf 8707583856803861233678) (lf 134705812644005) (lf 134705812644005)) (lf 3457321)) (node (node (lf 95119098552483) (lf 6641584554839210524696) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023060679) (lf 9371981927318366765128) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484325) (lf 8560280123490093989908) (lf 16980484325) (lf 16980484325)) (lf 3244399)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 11745435815) (lf 7822131141761518780444) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 1112473779751305228) (lf 1794255) (lf 1794255)) (node (lf 16040927409) (lf 1062934181703188506) (lf 16040927409) (lf 16040927409))) (node (node (lf 7748434236364146507923) (lf 954870333990141982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129753983254668) (lf 8486457122796149047324) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510272585) (lf 1112516664597741638) (lf 6510272585) (lf 6510272585)) (node (lf 1153058410315186360) (lf 8560181059691454447664) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466535) (lf 9150449844055423057960) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 9445525676248111906828) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 8191210140627843072142) (lf 1117009265149542484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 9297996781644673400884) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 990869989521653774) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473719))) (node (node (node (lf 1368199) (lf 1026904287253135384) (lf 1368199) (lf 1368199)) (node (lf 10920940896786848227364) (lf 9150341751067296202780) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 893021) (lf 1112485874513608718) (lf 893021) (lf 893021)) (node (lf 2007267) (lf 891800691847757856) (lf 2007267) (lf 2007267))) (node (node (lf 117108525703317) (lf 954855489308098600) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 9298275991627431346204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691792315561036808216) (lf 639588118269378572) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 8658067549) (lf 120952453726276) (lf 8658067549) (lf 8658067549))) (node (node (lf 51129505521677) (lf 864793392365174842) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825541145) (lf 8264952087519248678956) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668572) (lf 1152998479011381260) (lf 140752589668572) (lf 140752589668572)) (lf 3326223)) (node (node (lf 123705863954589) (lf 1035951072684589152) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362477601) (lf 8265105217603160948794) (lf 4362477601) (lf 4362477601)) (node (lf 15638257893) (lf 8707908115977032499214) (lf 15638257893) (lf 15638257893)) (lf 3211591))) (node (node (node (lf 1269899) (lf 837755301926486044) (lf 1269899) (lf 1269899)) (node (lf 163830319906850) (lf 7822203199355556839452) (lf 163830319906850) (lf 163830319906850)) (node (lf 14430134419) (lf 135800424005664) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 9445795903220870905888) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546515) (lf 878304193461829676) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 9298167906335885885470) (lf 11879702697) (lf 11879702697)) (node (lf 68725718556701) (lf 6051225687487578062860) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089087) (lf 1044943972181082182) (lf 2089087) (lf 2089087))) (node (node (lf 720662262378037388) (lf 1144021520219095098) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 137451705688242) (lf 8265105209906579554348) (lf 137451705688242) (lf 137451705688242)) (node (lf 59930430971941) (lf 5903651735997144842254) (lf 59930430971941) (lf 59930430971941)) (lf 3440927)) (node (node (lf 15235063971) (lf 1135033563021803622) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 9371909865326282195008) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040960235) (lf 8117360107336654782484) (lf 16040960235) (lf 16040960235)) (lf 3424613))) (node (node (node (lf 5435940877) (lf 1116978478823964700) (lf 5435940877) (lf 5435940877)) (node (lf 59926672416805) (lf 9297996768450533867548) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 135801497845808) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 990882084149657636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 837765197531136046) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 7084360464600666636328) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 8781370831999322030092) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 9445777921807710224476) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014166282395) (lf 963880284506996808) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362444829) (lf 8264979110216524578862) (lf 4362444829) (lf 4362444829)) (node (lf 1099005867797004452) (lf 7305649321597894688782) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195179)) (node (node (lf 125905692565667) (lf 7084387477402337886232) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 9150548947436481200212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598572) (lf 8117288053041151606810) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 878287699444989976) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 9150296715071022415900) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 1112485874379390988) (lf 1925315) (lf 1925315)) (node (lf 17248919729) (lf 6493992592248802672672) (lf 17248919729) (lf 17248919729))) (node (node (lf 46732801155093) (lf 1026907585788018718) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 8265105201110486532124) (lf 7449485359) (lf 7449485359)) (node (lf 5839069209) (lf 135805256138832) (lf 5839069209) (lf 5839069209)) (node (lf 8523833403) (lf 1062946276331094064) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 864790093830291508) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 9298113868637915480104) (lf 2023615) (lf 2023615)) (node (lf 6510338081) (lf 999876089398984716) (lf 6510338081) (lf 6510338081)) (lf 17249018049)) (node (node (lf 2214846489) (lf 1008923973604081750) (lf 2214846489) (lf 2214846489)) (node (lf 8523341855) (lf 9298167918430513791028) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 1152999578522910734) (lf 66527500755045) (lf 66527500755045)) (lf 3277117))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 6862963500321660567580) (lf 15637749927) (lf 15637749927)) (node (lf 16040714439) (lf 1112511163281424398) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1044923081460056096) (lf 2023635) (lf 2023635))) (node (node (lf 954848893111279762) (lf 1008913530189774888) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719405) (lf 7895981169550786134046) (lf 3288719405) (lf 3288719405)) (node (lf 14832853203) (lf 8707502790911056789516) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768221) (lf 130849266335812) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241361941) (lf 954865384912748602) (lf 6241361941) (lf 6241361941)) (node (lf 12416622761) (lf 7822257251347178405932) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668512) (lf 8560289126291302236172) (lf 140752589668512) (lf 140752589668512)) (lf 3227925)) (node (node (lf 106113677893785) (lf 1135030264486920288) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 9150593969139103825978) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915977) (lf 693635711039127572) (lf 136904835915977) (lf 136904835915977)) (lf 3342663))) (node (node (node (lf 10470137994) (lf 900805696709787676) (lf 10470137994) (lf 10470137994)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 6241820741) (lf 1112511164489383968) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 8117360116132747804708) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 963864887586111532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460909) (lf 6641602578033813061672) (lf 12953460909) (lf 12953460909)) (node (lf 123709890928797) (lf 8117261023746805940236) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358887647) (lf 999920069864292432) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 990879889489035404) (lf 1008911878976176192) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362559533) (lf 9371954890327439704108) (lf 4362559533) (lf 4362559533)) (node (lf 107598382910851810972958756) (lf 8117261024846317568014) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3178789)) (node (node (lf 55528357437477) (lf 1144050654123114616) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 9371900862525073948744) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 999880487445495828) (lf 16846282987) (lf 16846282987)) (lf 3408231))) (node (node (node (lf 3288604685) (lf 1144000076588236828) (lf 3288604685) (lf 3288604685)) (node (lf 3020201997) (lf 9150449837458353291292) (lf 3020201997) (lf 3020201997)) (node (lf 122609976631495) (lf 135802974158916) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 1071946878650286116) (lf 974935) (lf 974935))) (node (node (lf 1270046982769180699) (lf 900827139535339566) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1098979476296319124) (lf 7084387486198430908456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862871) (lf 7305649320498383061004) (lf 140202833862871) (lf 140202833862871)) (lf 70926620958785)) (node (node (lf 105014166282383) (lf 1035937878545055816) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389042221) (lf 7896071250339426730030) (lf 8389042221) (lf 8389042221)) (node (lf 61029942616135) (lf 8707601871202370748430) (lf 61029942616135) (lf 61029942616135)) (lf 3326251)) (node (node (lf 125906229469349) (lf 8265042148516679974936) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 9150621005030519259220) (lf 4899528773) (lf 4899528773)) (node (lf 201219084509230) (lf 738675005847797786) (lf 201219084509230) (lf 201219084509230)) (lf 3539315))))) (node (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 1026919682631049378) (lf 9150539907251877609496) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416069) (lf 9298185957018279116896) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 84667764604954) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 783713205909569566) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 8412616103305648078876) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108003719927611542) (lf 127555362160708) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 990888681219326000) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 1008913530592428078) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 8486340035802906968104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 8707601870102859120652) (lf 140202699579551) (lf 140202699579551)) (lf 17249067257)) (node (node (lf 122606218076303) (lf 1144024269602144328) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658900736126092673052) (lf 8412724199592309817390) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 131407277777095) (lf 8191147080333092323342) (lf 131407277777095) (lf 131407277777095)) (lf 3375413))) (node (node (node (lf 2483200005) (lf 878300893584719896) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 6862945485923151052828) (lf 1384489) (lf 1384489)) (node (lf 663621) (lf 135799081926668) (lf 663621) (lf 663621)) (node (lf 140753462198448) (lf 792721499911225376) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 83418980840614172431630340) (lf 1144001176099864606) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015240155279) (lf 9150593952646429409308) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120868937) (lf 5460875833932270125068) (lf 8120868937) (lf 8120868937)) (node (lf 16846250171) (lf 8707854091473201627184) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378253) (lf 1008913530995081268) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 9298275998224501112872) (lf 4362543157) (lf 4362543157)) (node (lf 8657838161) (lf 891789697402585100) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 6509830173) (lf 1117010364661170262) (lf 6509830173) (lf 6509830173)) (node (lf 12819325103) (lf 9371846811632964010042) (lf 12819325103) (lf 12819325103)) (node (lf 57731273269289) (lf 1062927584633421838) (lf 57731273269289) (lf 57731273269289)) (lf 3547567))) (node (node (node (lf 11275534470) (lf 878294296783290396) (lf 11275534470) (lf 11275534470)) (node (lf 15637749925) (lf 8264916049926136627228) (lf 15637749925) (lf 15637749925)) (node (lf 1071978770998018190) (lf 806241100657721370) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1859795) (lf 999887084515360800) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 1116999921246863400) (lf 2080579607) (lf 2080579607)) (node (lf 4362477613) (lf 7084387480700872769566) (lf 4362477613) (lf 4362477613)) (node (lf 14967070875) (lf 6493920523659648335884) (lf 14967070875) (lf 14967070875)) (node (lf 139104664527069) (lf 1044957166320730180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 1026922978950807610) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 5903624714399380570126) (lf 15772475619) (lf 15772475619)) (lf 3162395)) (node (node (lf 1008894837821505688) (lf 1117018061242564708) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695665) (lf 9298185936127558189114) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 720657309608706068) (lf 136904835899593) (lf 136904835899593)) (lf 3244383))) (node (node (node (lf 783713206178758790) (lf 963877533110681628) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 368677) (lf 7084387479601361141788) (lf 368677) (lf 368677)) (node (lf 134705007206549) (lf 98417297096740) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114357) (lf 990882084149559332) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893333) (lf 1035935128222482476) (lf 10268893333) (lf 10268893333)) (node (lf 1482931) (lf 8486276985408123666472) (lf 1482931) (lf 1482931)) (node (lf 1135030266232520860) (lf 6051252709085342334988) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445881518900173848766) (lf 1044957166320730192) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52229017165847) (lf 1116998270033264704) (lf 52229017165847) (lf 52229017165847)) (node (lf 8389091381) (lf 9298276000423524368428) (lf 8389091381) (lf 8389091381)) (node (lf 130307497681061) (lf 720654011073822734) (lf 130307497681061) (lf 130307497681061)) (lf 3375401)) (node (node (lf 88255274378863047984037892) (lf 7084252369413516525592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229559387750471) (lf 9150593976835685220424) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16980484331) (lf 999880487445594132) (lf 16980484331) (lf 16980484331)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 6198817663272125448220) (lf 6912548903) (lf 6912548903)) (node (lf 15638012103) (lf 806222408020246540) (lf 15638012103) (lf 15638012103)) (node (lf 17248936173) (lf 1062934181703090202) (lf 17248936173) (lf 17248936173))) (node (node (lf 14161191059) (lf 878304192522305566) (lf 14161191059) (lf 14161191059)) (node (lf 129754184655012) (lf 9371846795140289593372) (lf 129754184655012) (lf 129754184655012)) (node (lf 5839167561) (lf 130853897093188) (lf 5839167561) (lf 5839167561)) (node (lf 9445854497302812360888) (lf 1153018270220582960) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 1116988374428614702) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515671) (lf 8265006128515753967656) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 8117360102938608271372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17249050873)) (node (node (lf 8191075032088930599054) (lf 1026937272601968724) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 9372062977818008420398) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 9445525677347623534606) (lf 131407143297191) (lf 131407143297191)) (lf 3359031))) (node (node (node (lf 4764852231) (lf 954870333587488792) (lf 4764852231) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 8264898035527627112476) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 761925) (lf 806232303759261710) (lf 761925) (lf 761925)) (node (lf 111830139851395718072385586) (lf 8560081971703559094304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516071190675) (lf 878304193193394216) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 9150611967044938924060) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510157849) (lf 6493893502061884063756) (lf 6510157849) (lf 6510157849)) (node (lf 8389615725) (lf 108857020432452) (lf 8389615725) (lf 8389615725))) (node (node (lf 2214830101) (lf 1116999922052169780) (lf 2214830101) (lf 2214830101)) (node (lf 4362543145) (lf 9371729710346070769708) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 1044912086343876620) (lf 141302345490653) (lf 141302345490653)) (lf 3162383)) (node (node (lf 87046201075363972919820312) (lf 1144031966183538774) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325167) (lf 9150539925943575281722) (lf 17114325167) (lf 17114325167)) (node (lf 66527500509225) (lf 8560280120191559106574) (lf 66527500509225) (lf 66527500509225)) (lf 3260741))) (node (node (node (lf 13423149208) (lf 878297595318222876) (lf 13423149208) (lf 13423149208)) (node (lf 8560118009301034123428) (lf 9297933718055750565916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 806241101060374560) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1153009474127659040) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 810742500255236140) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 9371846796239801221150) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 8559955859918876213260) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 1153049056546455620) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682645) (lf 1116999922454822970) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 8486403088396713525292) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8117234003248553295886) (lf 1876069) (lf 1876069)) (lf 3293467)) (node (node (lf 1335331) (lf 1144039659006836836) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 9298276008120105762874) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638012073) (lf 738671708118220820) (lf 15638012073) (lf 15638012073)) (lf 3490145))) (node (node (node (lf 7600842271574514024582) (lf 1026927927893983260) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 892973) (lf 8264979100320919928860) (lf 892973) (lf 892973)) (node (lf 134154714497172) (lf 135801497747504) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443547861) (lf 891802891542118436) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393365) (lf 1135014320024813612) (lf 12416393365) (lf 12416393365)) (node (lf 1482805) (lf 8486285992607378423848) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 8117288045344570212364) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 1062977062656868432) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 86441664369572614550765582) (lf 1144019867797536832) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362510381) (lf 7822230230848925761582) (lf 4362510381) (lf 4362510381)) (node (lf 134706081079461) (lf 9445453619753585475598) (lf 134706081079461) (lf 134706081079461)) (lf 3506473)) (node (node (lf 99517145063587) (lf 6862945483724127797272) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007083520135) (lf 9372062992111659581512) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676909) (lf 6493974574551758274586) (lf 15906676909) (lf 15906676909)) (lf 3260783)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 806232303625043980) (lf 1925327) (lf 1925327)) (node (lf 17248936113) (lf 1071941381092147226) (lf 17248936113) (lf 17248936113))) (node (node (lf 1220629) (lf 963857191004717086) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 9150539909450900865052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967255) (lf 120958292295760) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 990888681219424304) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539877081226) (lf 1144021519413788718) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466519) (lf 9298023796645367906344) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 891789696731480076) (lf 6510338141) (lf 6510338141)) (lf 17249050817)) (node (node (lf 8191210140077751713934) (lf 1117009268907638868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 8265006135112823734324) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266164902) (lf 1044913185855406094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871))) (node (node (node (lf 1630343) (lf 1026927927625547800) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 9297915703657241051164) (lf 97318121824421) (lf 97318121824421)) (node (lf 761869) (lf 98415820701710) (lf 761869) (lf 761869)) (node (lf 2007251) (lf 87966299488288) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 954870334661230632) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 9372062967922403770396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12691900407449786056728) (lf 8117206980551277395980) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 8389501021) (lf 122052099571780) (lf 8389501021) (lf 8389501021))) (node (node (lf 6241394717) (lf 878307492936286266) (lf 6241394717) (lf 6241394717)) (node (lf 8120639529) (lf 9297969755648862617644) (lf 8120639529) (lf 8120639529)) (node (lf 123709958095008) (lf 8191345237617185357836) (lf 123709958095008) (lf 123709958095008)) (lf 3490065)) (node (node (lf 106113677910169) (lf 1117015862219309152) (lf 106113677910169) (lf 106113677910169)) (node (lf 8657575985) (lf 9150548933142830039098) (lf 8657575985) (lf 8657575985)) (node (lf 16712016103) (lf 8781695092272004923406) (lf 16712016103) (lf 16712016103)) (lf 3227975))) (node (node (node (lf 1155085) (lf 878304192388087836) (lf 1155085) (lf 1155085)) (node (lf 163831125229612) (lf 8264925057125391384604) (lf 163831125229612) (lf 163831125229612)) (node (lf 14698569875) (lf 98417028759584) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 792723698934480932) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 878307491996762156) (lf 14429642899) (lf 14429642899)) (node (lf 12953460911) (lf 9371954882630858309662) (lf 12953460911) (lf 12953460911)) (node (lf 123709890978005) (lf 6493947545257412608012) (lf 123709890978005) (lf 123709890978005)) (node (lf 70927023726687) (lf 1062958370958999622) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 990879889489084564) (lf 900827140743299136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078618) (lf 9371909854331165917228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 6493947546356924235790) (lf 57731139018789) (lf 57731139018789)) (lf 3178785)) (node (node (lf 1017911383462019235) (lf 1144040762276560998) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027619828400288) (lf 9298167925027583557696) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906726115) (lf 891794094777991188) (lf 15906726115) (lf 15906726115)) (lf 3457381))) (node (node (node (lf 3288604687) (lf 1116999920441557020) (lf 3288604687) (lf 3288604687)) (node (lf 3288702989) (lf 9371783744745506291740) (lf 3288702989) (lf 3288702989)) (node (lf 5839151175) (lf 990890336124108848) (lf 5839151175) (lf 5839151175)) (node (lf 991351) (lf 999889283538616356) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 878304193596047406) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 1576312652513853470) (lf 9445453618654073847820) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70926889590881) (lf 8781713156148537688168) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606352326811) (lf 1008916280780783688) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389140525) (lf 9150422825756193669166) (lf 8389140525) (lf 8389140525)) (node (lf 1099008066820260004) (lf 738668409583337486) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244331)) (node (node (lf 125906229436579) (lf 7822284261949826400280) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 8191075029336124031002) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 878288798956634136) (lf 1597603) (lf 1597603)) (node (lf 11745419399) (lf 9371657643955939688476) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 98415686483980) (lf 1925339) (lf 1925339)) (node (lf 17248886961) (lf 738678304382681120) (lf 17248886961) (lf 17248886961))) (node (node (lf 46732801187861) (lf 1026927928028200990) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026184060943) (lf 9150548916650155622428) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120885273) (lf 129754385449040) (lf 8120885273) (lf 8120885273)) (node (lf 17114833147) (lf 1071953475720052784) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830107) (lf 878307492533633076) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 9150593959243499175976) (lf 1368215) (lf 1368215)) (node (lf 6510321745) (lf 1044912086343778316) (lf 6510321745) (lf 6510321745)) (lf 141303956119745)) (node (node (lf 35736342749209) (lf 1008923977362178134) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 8265006138411358617658) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498697) (lf 891790796914212878) (lf 57731273498697) (lf 57731273498697)) (lf 3309885))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222821) (lf 7084324429206577840156) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893165199) (lf 1062947927880466446) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 1062937480237973536) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250813074) (lf 1026913083346157608) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416622121) (lf 8264916051025648255006) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 9445372553860781031436) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 140746078945348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361933) (lf 954870335869190202) (lf 6241361933) (lf 6241361933)) (node (lf 12416622745) (lf 8264979109117012951084) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652128) (lf 8707863078881247084556) (lf 140752589652128) (lf 140752589652128)) (lf 3277077)) (node (node (lf 123705863938201) (lf 1144037459983581280) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 9298167921729048674362) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608430249) (lf 693635711844433940) (lf 128108608430249) (lf 128108608430249)) (lf 3211609))) (node (node (node (lf 11543879818) (lf 900827138327379996) (lf 11543879818) (lf 11543879818)) (node (lf 3288703013) (lf 6862999529118679597084) (lf 3288703013) (lf 3288703013)) (node (lf 6241820693) (lf 1112516662047604768) (lf 6241820693) (lf 6241820693)) (node (lf 7852433461) (lf 8560081973902582349860) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 963877534184423468) (lf 1253401) (lf 1253401)) (node (lf 12953460905) (lf 6862963506918730334248) (lf 12953460905) (lf 12953460905)) (node (lf 139103322218653) (lf 8191048000041778364428) (lf 139103322218653) (lf 139103322218653)) (node (lf 140204578824415) (lf 1044956066809086032) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 4362559517) (lf 8486529189186280128556) (lf 4362559517) (lf 4362559517)) (node (lf 107598678058756990325784612) (lf 8559982882616152113166) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195173)) (node (node (lf 55528894308389) (lf 1144050657881211000) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 8265105225299742343240) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 1044916484390289428) (lf 1941613) (lf 1941613)) (lf 3424615))) (node (node (node (lf 5436088333) (lf 1144021518205829148) (lf 5436088333) (lf 5436088333)) (node (lf 7315234853) (lf 9298023790048298139676) (lf 7315234853) (lf 7315234853)) (node (lf 118211661586583) (lf 5369266227) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 8560280132286187012132) (lf 2040055) (lf 2040055))) (node (node (lf 1270046982634954770) (lf 954858787842981934) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9002839869819446395028) (lf 7379535391378320605224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025162911) (lf 738667310071709708) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002361)) (node (node (lf 122606352326799) (lf 1117002668079775816) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389042205) (lf 9298023799943902789678) (lf 8389042205) (lf 8389042205)) (node (lf 61029808365639) (lf 792711604306575374) (lf 61029808365639) (lf 61029808365639)) (lf 3359023)) (node (node (lf 125906229502117) (lf 9150485864056349065240) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9298276022413756923988) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943847) (lf 738675006653104154) (lf 16040943847) (lf 16040943847)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28548 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb417580209e033d34780451f9efa3f2c28c851f1de53f2e7be8ee50a2e3bb27bec51b0a4e148476e4f5d849a03bc0264f53809601241a480f29e9b05e40be83248a23083c2c0450d8a2210542864d4981ae12124f0c68107563d72372c6810dc9277635086ca93170b9c059833f05f925be02a835385d20d4a4b3cf5312ce25ac375896e92cf1bcc37c89e092bb259c4ae8f4d136d04a667481291c5520a629884e686a70ea41a946918cfe1a4217dc8291fa600347e8898b0382070c02382fb00a2014c65780551aae3ddc1a8812710a90bee4ec81bb0386070402a80511eee0f3c1898fd51fb600540918d49017602f433982fb03f2277403180f711e927767e5888693b3014c7cb45038cfe140a4c5cfd1105234547e9842113b219fc7be84e713ba03ac6a486910cca262c7f18fde93bb19fc00689dc931701446868d0f1a121494231898a9fc7015403a8e031d2e3a14090846310c13df64ec867f10523f4c00681bd13bb0124281804693b33f444148d1513b23f847be49d99fa220a468a89d9136e1bb44ee8fe1874a0f3a7efc05500a6355c6c281290a4221a27ecc67f0b961e4a34ac67f0d293f5e02a805100a60d447eb48298e423f4c4148f77084201442738fd91fbe049c0958d0e9fbf0d4442a4fdd9fba21541b588489fbb0db41c088d29fb72104031884c9fb3015402880531fad20a602a805100a607040de88291faf355c7eaccd700ea380a414cf7706a220a438e894c90533ddc1a88943096220a27e9cfbb00a6358c0288ce900ea38a27e8c00d1f9f0d147e6c343008d3f2e441825111193f2621084190a1e3f142844f1b8cfe3c6a7e3c34d1e353f1602a80530746036c0c64fb58b9a3ed27e1c3a50e1a0f527e0c05500a63efe187830b03193ef61c58391111a1e344534813902a204a7ddc05100a63edc7dcccaf00fe360a7dbc07100f234324b3c95d12cd3ed633f834b0d1d3ece0b580fa9f630c6c1ea4fad83820f4a6c7c08901f51eae40687aa9a2b014c6c780511f5a3452281c5d10a053ebe22784869f5b01d47504fab80a63de26a4c05300a235246e98075198d3ea603a8d549f4f35947d2c0751c6d3e8e0948dbc9f43347c7cfcd9700ea3ae22ddc5bb04313e7602a8f409d2b3a6c74a83fb1d11086610c85949f2f0e847cb4f9b8a2614ea7cccdc5199204746de45638ac619327adc67f06963d6a7cbc21505a60ab27cac67f0b921a3a7c9c67f1eb53e4633485ed0d913e3e1d78609042a0ada7c6c67f069619842e6868e9ed319a47b44f8b86860e9416f83ce9f1302dc2724f0f860e3c3c3b34f83827a3372489c6f912251e361d58f828e571cac3c64f8780aa01440e081549f0b0b9c19d866d05f91db63fb876c9f070154781c2e91e053e062f886ce9eff1e8c401c80510053df67be89bf0dd626ea7bec6f70de227827bdc20505290c0617383009ef318241584f7780aa3d861748f609eeb1a7c3654f738eda1fdc4034f7185ce0cec17e4f6f8be20a4a7b6c5ef04093dae2f886ca9ed317b4365495d9ed226ec37c895c9ed31bdc37e896a8327033c1d1818c831f063c18d81929bef0d446fb4f678cda1b327b2c35112991e9639587a49ec7150c2b84f61873e0d4a3f0c7f70fc11fe633f866706821a3a396c72d0ff218ba7afc5430b293d7635286e48f1f1cb43c783068ed720143b547db902a1f6a7adc6610d1d1d1632283248e531ca43a24f5985d21a04352864c919f233c0ee81db1251233e47181df119d3d5e17382fa85ff0b9c17f4f5180a23d447aac26904d634427a9c9d913ba1bbc4b34f5180a23d3e730827119f13d3637d89d89e9708cc3ed88150ecd0ace34f86e285630ac418c82b29e93053c0e64f4783a608927a2c7af0e7f1fc439f4f4389820442369c2e906aa18ec19242f985ce0be2367c6d30c661b3a514ca2915ea0d9457e4f4185d21a841ac4f2b8cfe198c5034b0f85d20d4a462c67f1e8122ee33586d0916b22ec46284a311692c3658a8b0d09462c3a2bcc67f1e5515ce341821d0a92164a1ebc5730c6a15e21e9c3d706160f4a7a0c34b0cca1a4a79fc66f0ae13cf60a687e780a201721e3c3c707820c92393c7270fcd3cee028828b00bd1eb63ff87ac9e730c641e74f3782a601723c9c3470d291e0615183070f0220143c943f387b20fca300c67f0a070d2c34a44738d0a180421284530a061a8c242831b0dc911ae235863708e53cd6319864308d13cce142805e9e6308642cb4a0786961a4a502ca05140e282c2468a0c9e5f02dc2374f2d869a1a52795c34d0d2528165018a0909222812501c4970946280a794c05300d53c9e11085430b25202e331868c8ee7202c3b94f2586760f423bdc7270ef53c8e2ea84249e4303ac05d47658f961d923bac80d0ee91cc639887749e3f131c2124f1d853a095278dc6610d213c6601582290aae079a78bc24b00953c561a4824e9e270d141ea4f1190221fea3d9c80b0f651e1e18387871e1f20543c74f0d8482012a785c24700951c0e1d8869f0e051cbe405872e9e1303a4192474790161d1a783c7490e63203439847618ffe1d823e7c7d10f9d1c0e34085010e061b92056c0ad00413c161d58f038d4a0d5a780c44500dd3bfe1a281bd01e53bf611085989df708642c945bf843216fc1f685949df3034c24245818a8216020f6c1ed0041) (q (ReplayFast.packedGroup 6 0x1d2439280fb000a0fa2820c06920823ca2869c33f05f9434623285d8a19f00c47805041875a4102866c0311e19432e22a8486a19305240468114a18f109408a86a706a9431604790c388fa1162860c1f7004142fe1858190a17b059407d4185888a01a20c1c185030542ee1d586a506a942e60779038a16f004410250b58f1e1d9c11950a987b242a2857c461215d42ce0738324a163022405150af81c2028a856c6c708ce13a278fc0551e3d420e841864c8b0f10f42c350ab8516016a854c5d52091429e144805aa14b1cf43a550858cce4212851c47907cd428623c857d17c1427e02580112121427605d86730179426e0bf84431fc94266222806b1e9a3f9284bc53309cd0aa622282a887cf15f41f345d98bb2175c3265095817602f4849c6731ead424610082030ade0bf2053c2ef014d423e23c83e8a077074481d508da05e19342ec8424a11716a451a50898b26421e3238484a10b0d043485083811e1162840c01b040541fe0b9806ea0fb132432650278d8e1afc81790270c9941ee1d387a6a0f304846c750778ef61d0283ac4451fc541ce3e284f687d710fc79440078bf61fac3f687750e4a3c7400383eaa0e300c40d8817d02f241be3ff80468ac715a42b1506d8a86164a835c6ff0d9941a62278484a0cf186c2ba4f0981e23c22832c4f70f731f243dc5063850a016a830c247008d417e22880948dbb1b74284505d81aa0364010505b82ea04541aa87a70c8618cc23784e88e6301943988254a0b3054402d5057801e012282ac1d104a93c7e2208f1ea0a73c1c0325051806e0082827c0950041413681c80468acb07542b2504b87f2012a81dc2a104a920360e98020828305044064ffd81d21ffa7fcc08901fd3f662be83ea9e670fac2fd8f2f8fe61eea780c241008d280e0468110902b0efc81d481181d6011a154c2a91e5103b607280ed0649161621e83f08acb15942c2854c901f10fc01e806e901b023405e45898b120892402c29b04ad161e2c383f28fff08ec12483248ffb10fc01e80688c0f014c78044738c0e11ca3fdc4411ff9144633d85108fef097c7aa47d78ce63cba3eac0511e651f462588a028b0319ec2c045838cf6160a345c6770d151b6e33c86da8db319e436c42f385c60bca3d3c2e91ff11dc63d387708f4320143ea477d8f421df23a8c7a10ea11d0e3d087428e6b1e8439a475f901a1d7a39bc7d10e6d1f4e3fb87d68f9720443fd47c19022203a3dbc8110fa51dfe40a877e8ea720543a9479f8f961e7a005c7ff00151e563ff87c08e4b1ffc3db462f8ffa18ba183c795060d002e392800a831f0154029818e9fab050c3f34fc78cfe3f1a7dec71d1fb1086634182188b771a0c2dd4d4988aa3522159c68105653e561a58f949ebf1a0c7af4f8b8e1a3e2a7a1c0551e85202e33f880a8f2719fc3c94a078cfe281a793c6831e4d3cc63418f3082270154089410f80aa043a08ac0550229045e02a811687ef0f641fb406780a6019a037c05300dd0d6617483588dc71a04371411180aa044222cc3db08b1016e028805a8d2719fc349468f8cfe1a3a346c67f0d191b9e34086e6812b0bb404a42fd85ce0bf22cac6830b293bf63418efc8b331a0c2cc45918d06164277dc6831df5164e34185928b2f1a0c2cb43f587b20fd21f8c3d907e115361ee854c83af0bac0eb45bf8d0a16fa034c05300d1017e028805e9df31a1477c44838d0a120a245c68509151216342848489131a14244406b888a01aa7c6c63f1fa93cae3878f8c8fe30e3c7de45c98b923caa3f7c5fd09f21fbc3e4c7f10f91412621e8424a05f12fc817504782ea05c4192504581e20924023503d81d637d4124823b1e9a40f40e25043854a3d1a820c2a506491fce3e587f2a07f1b5c2fe503d9e9a014c1df82d3064a00e4033503b878a40e6019803506490176028805c9e23092c0274791860e18bc788879080d7014c01d82ab00d540de33486d0a06b0f34819c33b068a02ea818c33d0175060e0c18324a05f12f4326502d868a0cec05f424d849a0c9280bd02d0266405a816cced024e37ca815c25720531dec3a74797860e1e9c3cb4749901a1d22813c3db08494096812812b027a3512812cd4f02463572782c2e91e09386e4af89710de225a266fce1b1a6e04ac66f4e1b824e04fc70d46a38d461b92811cb2716421bc45944df58062011a1abc2e907520d5a66ecdf50266047c09b8cdc9beb37d409f812b19a537d667781271be93cb633f8f2ca0430ba41ab435585d20d52243c685090d1f7e40287dea03f07240e38345079d40761a280468ff71fec317501b819e0eb40c64e1986a2386280cc01104053cde0288f36a02f047c66d50158e8e1e62809c11f025e36fa808ccb500fa359a807c0cf1ea51cee406873aa01b0c6c1e6500b842a0aba804c68501b6121a803c0a90e7b1ffc39e500593e60d9c4fa500380623ca2414c4bb10514006018804a9f5f1a147d745dd8bba176c326406d80a601b27ffcd2700e6367a7fec6e10a1d3fee0788245009d3fe635083549fef0f743264ff596160d6c57d4ff3868a0f327f8c0ef06493fbe1a880fc9fdb03ac024479d8fe21e727f5c0eb01793fa625d850e9fc701447f14fe780aa02347a14fe580a63f8e01880689fbf014c02ec15100b93f5618a86490b251d363f8874c9f970f0c1e483249efb) (ReplayFast.packedGroup 6 0x34328ddc3af0dcd46ce89c896111c646cc0df91baa36725848d9889d036a46ee1ba886ca37309444a351b78dde46d634c86daa36725840af81c5236a46cc1bb86cf139546ce26f91b2a36b1c548d9c377139544e616f88e31232014400b80530406467c7a881bd036e0b5c436889d121201640319138940f46cc4e38667140d46ce2588045106946c68d68051002e46be1498206a35b01447a8829111c53eae02982b905860ac448449d980a20a4a49ac017210a18041024919857a0b1c162890912c2276445f4913922624d2443c16b110d244e48c837312a1095e3b9825690e3169443848f992ce3eac47c8913121d46ae34e86daa3531a7427986daa347199c8d151a787460f428d2c34105f9468e1a08692a3430d043338f56a33f0034023519d80a207e416d828ca3372c3c1ac830b0c663d5a8ccc3a7161d465e02a805102aa06fc0ad80b308420cfc17e910f0ce6138a8cac66d05f9225e27784f3112d21f642688710bf221f28c9c3d907b6451a384c3470e123f828c8c3ad0092012c06c900f01de0854192518f80960364126518d8cca15e2783c16b1f663c1c5fa518b86a203fc814911ca3130c7c157518786920c9282ccf2d008d1ce675d87391d16020404190591a41461602485cf008d460e0e88f1ca30300f4010517f83a209628bec41d0c150e161db8384a2f710fc01e87fd07e2057c23a84f6a2f30cfc17c5173810638fa8b3c1d700413f6601b804a9b3300bc7ec47399d7645cc69087391b3201e482cd1791c7d383e2148ec28e7300c482c91731a42011c06f8ebb0852459c3ea87e71d860b4473581191e6e052c0338de11c1e057c01382f101121ce4050517988520174761517780621f9c0d88066a2eb03e40cf8382a2e710b475d517187520c928b7c26d1a4145b684e846901790046008857307e51fd62fd877d8efa1fd28b5c03707e545a62a18590a0b33aec8b28e3f05b610a42168ec320b234828b2cebb05b601fc8b25167885a459602f8d20a2c700c4124823b1e9a019a1c2c6b5070945863a7877b04b103fe1a8812b01fd05c604881710221457e19e82f8a2bb08e40e98200a2b7022c07380bea2b315bc2b3864c8fdf01a4794815f05321fba8abc33504551e5e17283950f2d455610785838a82160a8a9c41f0bce13a28a8c3a1055d453e06d8484a20712ec2979102a29b006c05f514b874a45223c4c78905e541261ec904893cb0bc44f247918a821e428a4c34507a1451e0698486a28b1dcc1295143817e450600d8204a16f42dc023513f89b619ac3644db58a020ec43734d7b9b6a35cc6bd85531af936d689f85570ab236d289fcd990aaa365a89ec4850fa144ee1ba837b06d22e4289cc26f19792cc6598913714760d6c51f513796620d7c1b28b32a26b10c42138d3098cb09b41378ce2967310cc2168c80966328f4598837116712d0e62082f118c92cde89a8b49166e0d6c5a15135a26a2ce41b38b32a26b0d841b98b3097cf02dc5f3513384221e0261dc0d1019a0082608cc3b182201ec6134c3b80e6020461d50e39b16438a898c1f90ce944be11482f103d5438e6398c3300ea306a6c5cd8b00e6020461c4d8b984a01ec6074d119a3201ec6584d058ec21d2a601c58d07ed2f9e33982fe97c7329c03d8cca97bf2f7c6888cbd00f634c25efcbdf1d3a01d46c54bdf810201cc6d34a0d84ee09f47304a0b81aa0082504cd050ab235024ffc9fb13fb34bc2138d1e93f710cc2168eb8895f12bc4fd8a0913fa125c4ff4a09893e12645f349fb895e2f7c4fd84b117c512be50684af141212b450544af896612bc6014a0d892a126c24e8a0c97eb00bc0324bf380e6364a531ca6314de0d9c5544a058cae438a3e8ca050fa22fcc24c849317ed2fce5fa84a518051f4625587d1093e2fca06cc0d9019e0122740c6a10f7539a6024804b042a3c52711ce231cf1397e08a910d022113e636b84f89c4739a4711807f1a0a020c72f828908563a02734ce691cf141be0a28f429cff11e41f4c02f07d139a6734842d1a0939a602e8e7f085e39a21e2c0eb077e0f1484a9039011641ba82dd05b022144b6208804ea2571114801512980620aa2893c20f0b4208c2892c201040617043fc51238c0a08842c944c7898e044a890c0211efa086c192439b87361b6288fc59d0b01447614e82568b0f103c01b8586a23705442725119873e408288bc1c107a10fae01e83eaa22b1a6436c51138e020ebc30482b2a22318cc31b84fd090a0c6c372510f8cda262a3ddc10506ad1c9e34f86e4888312ec22084248b6315f42d887270f751e263b68788a1bf437c501510d87521e9a885c1452213130427246dd8a5e1b72883c15300b5429e0a890a68dbb110436e5105888605fc03451038d8a138a880c1d103cd43fe29784e6a1fb162c19250fb898e0652879c67121e543e68208189831201a287bc44300d143d60a387e6a1e707fc7ab50f19fc60eb480150ef8886062c7f150ed89023d4a875c1570fcd43a61238204a1cf002412a50e582961f9a871c32d0d151d1e0448029215e1ce639c874701f5438635283ab0dc5437e1d48114a1bb110c0c38fe285130a2402f44b98b5612e2398c2a10e6141ce3a49072a01f403c02450d9806241043ff90d8a1b70c9486cc0ef1be9435e06d8488849b08f412650d5823a059427b87c50f8e))) (q (q (ReplayFast.packedGroup 6 0x10fc1ec803100a644bc6fa8f7d01de436489b91c58d060fda505c24904960fac15382a50ffa10fc1ec91290062014c7be913707ee1a0c2b98a0aa38700c48e0c411009539e61348e78a1f3110c01890f8a37b059407e51b980623c5a8dbc2ed05d204528d9c0d5019e02ea8d6c443030e01a28d5c245008d41f6265907ca35300c47f6417f883e17d2036c44302fe01b28cfc01f0401467629a81c8a337121c2895197888601ba8c5c08d022d45b620b85f4a2cb0e7c3d351578ce23d5a8aac6330c8215d289dc3f7226f1a1406d8324941700c40298a0b0ffd44d633f87d0a25f039c6fa5117819e03ca23fc0d708fd42c6013912ea15f09848c5501ba27644da7fec029215d1d1e08d8746926b202c49a4ff78676445a48cc3a312313f9e1c891b6872f0e5c8d54fd38b424552601c43d18053ebe21991348a23168428847118e223f1a5f3c33f17cd176e0698fae8acb176c2b24d498d0a35227cac6631f293f46260814509cd3f260dc906e88ff034c23f916c9f5719c42b8414181d605027cec175077e07227c3c53109c93dee0a48fe69ea304643f34d7d9afa01247fe804a9afb00d40198f090ffe013a68ac51d08f213da656c0eb1e0127661d682ae939f15ac10149cb869a1a424e3c7610eed270e0578020936311d425b49a1884a263e1ed8ff692f30a2c2fa496f823642c24b0c6650d19251e28086e49253113c2414919836e4522484c08d021d20361ec803f1019238e02a805119b902de33980b721a522fe0599196913b108420c8fc9036e143a436c6530b561e3619b868a8ed70e5c8d441938be20a52090c0550242064c3c689c710da25843b5889d128e2c3c1ac830b0c661864349489d8c1e3eac7eb476b8f1a1dac4e3486d8f1a271c38e876a8f1b048443689cb03261e3448c896111c6251c0298fd1113a18643078721056226c448482c113b222fa44ec05500a60f3c1d283a30742273c44e89090dd6018c1a88d609233238c1b0894691c73ddc8df8961058624223c6c9cb00aa014c17d89610df2345430c860f1fae0ac44a389090f1a25bc5878359139e227418c864100c6164c6c685f9138521b60c9812100aa3d044a385f111c624647eb4835a30a18a23b5c76b0fe31734300476b801a011c656804a8327048421181930ed617d400b820311c601547a089470fe2258419a836312511fc602a8f41128e0d74471476b82420154143876b13960b744b0836106e6251c8cd89288ed717c4090433586760bfe3368f5683371c4c1a38f1a8327048421182db0bea238c16a890900aa3d048dc418f89be14fa090c12103260cd44b0818f0fe21dac090819303360b6c0288017040e339c00b88e3040e0bfa3f8c12103260cd44b08fd3058624240cd91c3002e238c10389191ea11dae0c9833512c201440ec876b052246b416388e28ed7064c12581d900a21dac3f8418f834206a40d681a5113a20d44d8886d031e3f0406784ff01e601144d080b512f2123c4c74d55997a33cc503c0791a611fc614a88e28ed709a4090819304d60cd44b08051236635040d48835008a25e42059164866b014c7cb890900a23ddc4a3833505b20a4a0cdc053033625847cb8f771212251c8ce833584a2238a115c0b301e5066e8ce819b11c50676059815483370ddc1ae89cb1f3a251a0c9c1210326066c4b08335113a1fc45038193033625840ce89cb034222fc19782c900a20a540ec8361128e1e348df89cf12121bbc10683bd0f461dac115419d9f3a251c8cf910f0339281e0908a06995b172c796433580a204840c980170336258419a8f7a940f01440c980171ef50cd67e0896f128e467c06780f3016606761af886c833722fc02a8051002e014c8de81d9040a3ddc149894705720b3c1728909041a0e4c0cd889d1f8a0e8c0c689a1018a033c33e8835066a3c3c8ab419b9eee251c03188cf033a068c0cd8f871069233e02a805306a235520c9c8bf00aa005c0298203233e35f446781931139233e471805500a2014c4678a0719ce32b40b18cd4919f238c46782692366068c0cd8f87936221b40598f869afb238c48c801704063d448cf896105c235f480d889d034209a48d9c051227309ac679501b80aa014c80d4d7d91c6005c101805100a6281c6738cad00f24702503c05305fe01c41388d7c85ff09c4712412180a20bfc090829293b3281c4bc8045106a12c425289d8940f12b425089d9938e23144c74121824226c400b800d13b20904780820501e203ac17e8673238d27668de82ff824226c489c91b311c627644b08a07233e03c407591c517ce0bfc8e3c98f0cce128c4e351c5a38a238a503c9b112c209241258a07238b0dbc49451c180a233fc1358d30940f00345038979009212845f3898ea367005c8d8c241040544e6471891900a2005c0298f5117be081c101824704e23434503844912f12766028805313b2238c89c826f17bd276616e89d8824300348d98121038647040234d5389be1b3a090d1b312c2470c48482c32362003402381b9037e03ac44e886d00c60dc449491c5210a271c09086f30df2273c4e5869f0cda1b2a090c05500a2014c6b08cbf0242354a8e2c05500a614cc81251b180a20b6c14881f92361470e02882d105254706028829304820a528dfc055233146f60288294a367238c48c805100a646cc5ef82710856) (ReplayFast.packedGroup 6 0xc406c861b0822013c2198289198a0a94033927502be05cc0dc81b10e9d331621f80d90c36426c208804f01d212242198289081244a42cb8cc48e9f097401584270f86332c3a78cda8f5341dc12c40d9851210cc06c84270e8633fa0c3cd270f5234b206cc267030e03648018d2905aa470a694c2890866092c897842720060a9c6138c2521b1036614481871e4e34a406c4f27a26e10cc1fc91b9081134a6018805308263df41448433054a0a9c16a90db084e309a06cc61b0062019c0c39137051210cc89491c3082203646948f17884e34ca694c443091244a47988433198b104421389ff1a5a428469347638e7e1d8a204d1d707f610246944187830e0fe40188cc5088600e47a94cc5830e0fe40189129198a400c03482a52372490c8e3923d07e6033c8444cc5830e0fe4018843f1e2e490a0f4c2f103d11f0e213842f1a55061e0c387438c360a1c86684111e4e0faa0c3c289086600c4662842719da332c67f8743200601a414c815f030e415469687770ef21eb43e48029084e118428e8d1507c2349c2ab917b081e27fa3a1c4270e851ea62ab802908c211e43d483e08e870a2421984431a5a10fc6938cff199633b4178812f0052038423084790a3a02ac25a87430f85331614484330062482c034815f2506339c66a874719894a0e018806902be400c14c82890866109c66d8ced1996363c940d02920a949fe8bc804ea4fb047c678520b88660a24221842719b633b4665920b1a592d7e5af8ae50b4a2d8293dc4dd017d49e601891c9219e49547845277a4ee372a8c5c3cb0a6607326e0c127027e370286dd12f21b53c9e120927b0c36495486782a7054a00c489480530822473c21f87fd019e0c9419f82091e4e17941fb92792316114c242527b8c36470a93cc41101e60f6419f84250bca082293bc24b082149d60188067036e0b82939c0e7009149c623c8be08f531ea43d983e6a4df38544b78de88e8b18ec3a2526d86e6293a925c29505c139e61a280f29ce3045c0ad43ff9ce210241ff82691cdd39c673c83fb1ce147ae20391ea811f119404780bc9bf7049c0998dfaa1f743ec08a4a95945a2a542d28a96847f090480c82091e020bbc9254237847e08dc192526b863e0c3407952698ee64152933c07500e2371a932c005211d498e890821f0649498603a80711c911b3633086cca10742b427486bf2105497e8fb80c105da0c927c3c4bb029e3e1a40ac41f09d10f1607588150789497620783f0a48303ac0279241008d496e1348e248c7b18f423444f982d613e285cc04b2172013a92cd0850d22198c102525784963f628e1d1372385495617382eb0401479678d86910cca13a2886cf7b219244348f2522b85ce48aa929c29920a949464e39100899b13342124edb88160ff476d524f8ff20812926c67121a50fd601b83f4a497037c0554815902a3c02924c037008d491e2ac85531c45491684282049e2303ac7885243880e102c1fe8ed4a48300dc208523f880e0ff46cf4fd9881e3f627a4c0eb1e9148f601e83f0a3cb05248f252058ffa05e46a450fda1fa120c31b844f2409352601880f121360f648e791d31a9148ee28e91f29dd310cc774523986a2095a7f4c5311fd148de01880f1213147760a291dca46b00c4785523387ba075401052318982045a917c6690aed48b60a780c2a4570cec19249d987d608844ec5229888a489e0b98fe49dd310c47744fdf83621f9a774cee91f5e109c7ef9206a44b023c23452238a6212ec3fd511d86a244728fec089024603ea3a7c08902460bc407d874f0e96037c8fe52218062019a90fc6850d0214323a7c1230112071c0e6815f076603ec3a7874b0f3e1cf41c380a90d5a116c275458b887e0fcc3fe858b02fa05e4126c24d1e12013a90ec7050565486e05b82fd235719b42754d4980a60f6421f83eb0ffa05f47a69121044235241fb40f181e246aa90cc215049d485e1d083cea17b1d2485e496f88c225ba90ac72107a51a9e3538358a427163c1fb51bd823e0d448de50ff897643fa908c6df0d551f763e587dd0a21483e0a380f2a41b10c474e520987b21042774c4311dd147be07791ee9dd3109c6988e4b24123ba49038f3721ca37a470a920b82ca1d1a904c44321ba3f8c70a815f0e8e37a479b9207885e3b82902cf5722b5462618d9188a4070e8c1e6502ba05603e2900c2e705d608128ffc1f922bd47f639e80a0a3f70a3c02f51db8afa476a8fcc2e705d618e43248571040947de073808b017947d61228239064947ce23c91dea3e3033c19251ef85ea02ea87ec0e7011603722eec5dd0c153d762078f5d21fa0fca8f6c3a7055d478e12291e2a39f10fc8e751eb87fa3b5a6c7c11b1b1d47a6050873d0f353d0e14e85fc8307074c0c14091819e02447a151e78296479626084e8a3c70bd410051e184c2047c1a8911d205246f28efc16509ed4776260811293b31ff44ec83eaa3b70a742fd51d988623b5a8ebcd2f07fe349a8eac4311a61432626090c8a3a7014c0188f7ca317014c1ec803d0ffa0fac2128f270a0a0fda0c4c15d2316056201cc039031147462178e74a08300ec82051cf8d061a1401e83f6a2a7454c2fa51cd827e04e46e451cb889e11a2738c2691ce14726153817d00cd471e505804e9b9703ac6fa413b9ca204ec6e5513794160fac15382a50ffa)) (q (ReplayFast.packedGroup 6 0x49ec05d463f904e2d0c6278309062e0ba44f380f32192311c1dc811f0c7e27d40a98e3493eb29fc1b38a668c7f0c5418983090c7e0b9c26f84db24bd279e17482e7077240144fa89f906ca137c4f34827989e3eec18482eb062e0ba417382ed186601fc60d80311a92008483a87e71236480c48f83510352311c90788269687313c5a18e3580fe306a5a1cb431e6e10a463b4b4386260c241e68c4f1f760b9c61980311efa31b47748f3b1686249c0d6891e9c1f00c46194d8f898246da6a4c053062a0c4c17582ed0062008420982af200530ce6198079189d34a621b84331d6926c62bd85a513620fda690d0e70145331683484e88a8f151c2c94c55886240023e1c4330f851f260e887c88fdf0cfc90d47c981120d44005877722fd1d0e13387428f3b0bc4044835122fe1ddc3bc873d0e9a1e748ba900e8f5311e4696474f82be43da3a1c35122fd036619b822c80731d3c3a191cf0072090406c80312382186c646474f8e8603642158c828e8700e43a18241219a1d3c90085c30f511d3e01c90cf01d2352401891c904823c243a791c08e8700e43ea87ef01b200e43e487431a411fbe21587c9007203643ea8d188f9310b401c80d90e8610e475d47a9a4aa0a1c8fc40398072036464187a90f923084144805d03cd1f2601c80d9085a320a3d4c03901b2320c62a87a918420a242158c8c8f5300e406c807f19050a9e8399078807344a406c8039054e348c1448ed108563af21f3d28120f10a9e89480d9007210b475e40398072036401880531672307c7be841300be0b4480141e78856383a01cc1e700720a2479b80d9054b0b3475a8249886a3aea01cc1e700720a9489b80d91a2e079c01c82a503ce00e489b80d91c6a44dc06c807f1d5d00e601c9137006247246e5903d0ffe092483890fc8073110c01c90f906164362152c2a703ce036468c8ceb00620a9479480670886057c68e83e71a3e186c166c42b0e710a9e0f380d9085a10dc71b8e651d6a074413482a71c0e10b406c8031054a3ca42218eb708f2147486a83f9080a46e44ff42a7806246b47bd90c91d6e057c1a782590ef21f2468a42a5a26e00c415282a721b6092c3ff841124e5079e01881e723921ea41669077008d1f368148ff88f531ea40f387cd085610b484d80d90062347468b8d21087e14643f786d71417187469247cd81b21f341f58eae8f9b00c48e482a51e120b5402347a983ce3c5c1f18411006247246be41e78f52079c14480d91cd61ea406c842b1cc91ea63d481e70512036439c47a99e2e079c6948289006244a402983d70f9a1ea41ec87fd14160a940239117019e0d3466291ad05a2363c13590a09b1f164c2b98647209d33160188a0b008e1ff406787a9054a10fc1ec912900a633146c7802102060b4402d4d8f8ae6075c84383f69a530a2406c8ecb01b210ac75c47cd806210443d491911a51079e06c8d8f03ce33ea1f3c40307cd079e13381e68ea31d443e64d8f81b2363c73280d9200d363e13481e689ef011c1869116896f101485141e781b2079c67d8e1f00fe39920f3c0d900463c5c01884f71b1e10fc1f5842d1992347c675925303a21ddc8bb87610f2a15ec1f983f707f211d429480e1096e16742d281e69b1f13dc78b80d90062363c68f8ceb1a2e100c2be91771e52019c221815f07ce34726c7c42d09ef03648978f17006244a40298ebb1a3238dc6ec917b07b210fc3fe83eb02be0a6415290550ef21d343e484371d6a363c70391ad09823adc21285d70b260fdc23a851d09ed45ee06c8e371e2e3abc8bd80d900623ca42218eb700ce057c75c840507cf11e468a87b907cd45ee06c8eb91d5e15f48bbc2990feb1fd482a516384d609c467d512f81b240062159000a14315545af508991a2077c47250018872346278bc03104963c5c0239001239241de78482a522ed400678b90012087097402f50019e2e0a2406c90010e71403e013812f2085400678b824b1fb240041fc842b201d410e17880a08913034c244500f81b238dc7328dd91d5e04bc8078eb70a3a10d43e38eb521ca381a807c0d90062110c8d68fe32086381c0af877901120d443a680f89e2f3c5c80780d908563462821d2532005403e21c8f16a00f01fc70f4f1781b2186c75d842d1a4105ce0918351004b074413391611ff1008e0118cc9004e33ea011c0250046373206cc43101b205cc79b8f168f8f11e40b291df023e1f143e387490e4a499407d42cda2c60b3402f474f8482433401885b9208503663a780d902e6109c3ea84311cf53c9e81480f88e9f10c40b9874f00ba3c5e06c8427240d1d3e218874e9a87110c01c474f8e9e05cc06c87a91a52057c213842f1bd2392c770874721ca3852694c0310ffa104402f82cd009533163d482a70062403c0c88411019e282c02347a980620fac0338411201d1d3e21881730062092c02380df00560364213842f00be392c770825d03a2439470a926f06a21ea20c3c4311a8505ce7d780d9886603640b98427051233fc61390cf04820a1c93c82a524e905ce01880d902e644dc93b8fec82e70a2421991291e2e03640b9824b1416426c14484330812109c4ff8187199505ce06c874f1fca05cc801829900560a2421984271996336c1338461011241541788123182b401c3bb4c13982a304c192474f851210cc8948f17087e) (ReplayFast.packedGroup 6 0x4847ab863723420b7c05980b70996238c0e188b50b5616b44db899512fe123473f89a6899721d42d5884484270cfc7ab86350c6245e405983352342455c2cd810b042648ac1d084cb04ba0b7c40785930c22016c136900114e1203e592880f17860da4556480f901e1694582825115d9203e5e282511715132e16f917901660e8c1df83a1067e3d5c31a83352342455c2cd84cb0b2a164c40783d901660b74308805b0a92270c1f78a4b16c22b942d78b4c9497166c8008b5d00e235ea265c2dd09962d7a501ca4d0b3a292a109d17901660cfc8ab91a1015e0b9c08583351eae18c431a8a030426087416e8a9d164a132e5e6859d0b56132a5e6cb67149a0db45a04bc79566168451a4a7794de29cc3788a76964b2c941b58381144e16ac5394b25964a0da451b85ab15692c965e685a116152a7616e8b5f14e31d141c08369178d292687d810e8e8b2ac4538836b1491087610e874494070c643ff801f0026280c16b82249407007c00983d90b3608842c4859082170cfc1cf810b1e463d5a3a2c22313851b4e03c8d2e82170e7c19f82e706aa18ec81c810a899728cc57383811649042e61e8f77067e0e7c1aa874514060f3454e84cb161e042c40682e70c7608dc8a486d3044a0b7430f861722d2080a61ec33f073e280c16b83cc9857219c431849110ed2a869218c83081a322254ecf231315285e2788a16943f287c60c81371851287e09f813318b5285e62e8c2b00e230f2501c1b7037a132e7a7839f0996280c58744cb882a106c26544f1942e13c454e84f5155513c627984f11541285e50c8a1709de287a7a7c33f073e0bf4791c63306a93a86687807b196d34467508bf39a2202045f94ea19a123a14747c0751afd163e01d80668b1308942c4858f238139fe1f684869c4b1adc09e846315312f8619f82fd0ce246c2369c1d30da5085e86091568427085c109459787c615f423c84050b2e12245f047958c120aba25ac79509691ee628e87b89bfb1114018806b0092012c09880d1230d30be12092408427084c010479b83a20d446f68383058230bc3cd41eb842a0ad20f2c053088a3c8a001c1eb000607925ebc351237a07448b047c5854241423dcc165080a47cc3dc87c5000a42f25cec3511c192e561a88dfc959b2b345eb81a115a92b360d681a315992e465ce835b17ad152e27f90d6899b007c0eb86470c82152c2664b5d96ba38942ab8e3e96bb154c2aa8e1e8a9308742a481d696af16b44d0c1df1c45132e5878355011a132c83245e78d7e179c36389a096ab05ec0c091f495870e8c1e749bf937e3a3a153c16b054d26fe2138ea084a70ff473f40fd81fa40a412949ad841a0b04119499d867a0bfa453c707209d0dee453836306fa0dec53a48a7914e297c1c08b94914f0dac1b48a6491330df41b58b90912f225c4df899d09ea226244bc897135a13c44534abf9eaa3d3a55ecabd16aa2afc27a8b5c957b2d5c55e84ef15852d5e27884f316ad41de1ae837706de2e52839c1b3240541c612f91828207159c0814d39868e34e2533c08d21bd197e32f8a6683cf109c0f3506f89864312694c42d1a5141a60c0922281af035c8654c578a5e315a64fcc37193d419602a90c68e8f058c3a34f5d806e3d7282fc2471fb1163601b8f0a83ab3cec774410383aa1634081505585ce0cf47a650519b323cbc2be85fa9a8b05ac6a2504f8c120ebc371503d801e012a506c2831419406e6d68ea300e634da31fc131055d18f631e863f23e909ee13d8738a01f0b54805500787420eb40e55005875a0ad27fcc2d30686485a504cd17005e32c2140cff9141109ee140827b1cad09d639c8d0904ea33ea800cff90e72155467d4ff98aa6155c6834d1585aa48623dcd08f0f72345278bc6c5212d3b460bb906e9d9700c48cb4ded86a2095c3cc83829a8b11e483283e89a731c742e0868e999f034c1f690cb0b2a010c10e802096631c7c3484a678656027417947dd8cf615043ee427784ee09f472b463d8c6218f22a6c127027704e46a241359662406c09a8a5f06ba298209ac36f06c6299a068c0cf01a201a2081c5d70a99035606a81030162417a098cf29075a01a2096c12d027633c2096c1311a7204b46f64131826204d4667445588aa035c04a4e6b8cca1a4271ac52f1901383e1cf86aa9b1f10cc6c74c37884e30da645c4131e5131ee01e843f07e5312679b814d18f5310e04481d100161d2c07f4c378a5e0ba41738c8b1c1e31b4040807b183e30dc0288f3b1faa00c46338c491efa310c1a8891a9c1f0a2401c8c1f1b1f01d461b4c439e7a0bc46214c7b8c72192c17382ed08d20302630c05305d60bb41ec918098a717542204c4f81d611ba623c2eb05ce15ac8744c3f849e011a60bc10702b114be2978083084e314a607c37115e514be61f8c0f00f2314c61f8c0f00f214bc03a8c17051210c46304c3f807214ba617c76103c5303e2978c2f00fe303c1448c3f188310c461b4c3380a2209a60dc28513f12d0e0e881e9804e07a24fcc24124a914be6278e35186614bc18983171a9231b483a842f0322439463b49e78296363a413c3d905d60bb4828452f8a5e31dc189830913ce0f346278fbb104e0ba47078f7d18da117449f835b12b1279e297863f8c72192c234452f9686313c189830905ce0bb429783d518f618fc06f80e11882)))) (q (q (q (ReplayFast.packedGroup 6 0x70c50380eb14d1281e08c87ef1329269e16e81190996042c12585c30c3e246402d8ac1134e2a34075861f02320b7402d810b0496132c2e189191582186c5034ae58266049c6f84a0798aa281a546c33f15192b06484810f210245e253bc1d3040529065208433027e3212520c321063a30a40958c129427106c2724a079bf62c922a2c33f01e60464085833f05ce02bc3f38b61143e151491549a799ba03ac4ca44cb867e132c17e80af02163d5c4c58213016e290416e906305be00e478682232032242469c8a130c362b0457389a718ca29dc572826f140d29de53b8cbc95cf405c572811f00f232a2572ccd314ee33ca560c26d134e049c80b81331f51284e5348a13134e09b4476ccbb11da3382520c33f09962a224d3cac114811ffe5a8922b0d0a487c6528c2d04da2af2265c2dd0426042c05b82e70c6219b4333867115ce269c05982f700b61ffc5b084ca8a8b242408a81b70a8a088a265c4cb15ca2b04571861b04da347a4d3c2df05ba269a573c67105be0b7457389a7934e45e2573c671016e199c336863505be0b74109810b01660bdc8648f3722a613ac0e1872122920c645738a690c2a174c7ec859895cf132c5608ae315cb1d141ef8aa495c7458c39c4ac19486129c5264aa5948629ac1b58a98952b0e8c1d283c11f351ffe3ff90b8951b1fbc0e180f2951303ac17e48e99c1a38f46cb8b9d11d10fd61fa83f1087a15ca53bc35104de2cf459d84a709422d045988b3e94d329a493e8ce094d3049c0998df8949338340938d1e94570f64921885e942f1ad43598ec2942737e4678856786a2159a4a8cf7301b123b61a888e982c6284a2b3c26d1479084e2cd91a30425151620a904089972a34534836b1481088e1d18b6484272b94109810b016e0cfc47484cb0ce20bf44c590630a8a088c48c89090ace254447680eb19b925462758f69097e1392476ca9509462a942d28a2e8acf19c419f82fd0b3603ac2b346419fba23b44a8836910f1159e2a1914906322d72111c4cb0ce2166c30e8f63099619c44c58545016e1c5c275870d07960f04111821320c60cfc17e80af05ae2b940858039008629247a38cdd031a48ac342921f142d088e26586711316042c16b82dd11d22b9411185668bcb19042d185af1465088e26582130b36150c7868223006e16522b3c5670b4616bc5778ae704a22c1a2b3c5670bca0da4320ca2b0b4a2a222f2cba30b4a2bfa2b3cae30b4a2d3a2a2c213099619c44c5833f05fa02bc08580b705ce2b0439081c322920c642cd80371ebe1514243864308a63da45ac4545874a0c74390859b0a8a15c42f285ed08b240bc29f45458e42166c32085450ace1b2c53b841516b313a429f445988b21aac3264b058bda15c2560c721038645241d28919067e19c417e80af1316084c2cd80b71e1a14fc29e84bb08220f6421d82170a26108c1f684e90bda29da265c10b04260b5c16e88e915ca132c2cd80b705ce048480c9081160a02cc17b82032466418c00f81d316a22d7c56081c30e4224642ee8f0c95830b745ac8ac109462eaa560c6f11582128c5494ac185ba2d8c48c806712120da45968ac101ee018c6b04b6387960f1c38b84eb143d2d665ac8bb904a22e1a5afcb8d179209445b14b518d020e949154b4d867e0bf431882e712320f1c0e98be0960b0cfc17e863105ba084c8d881d324560efc07948e985ae23a2574c3a10d06088491548e995ca132c109859b02160cfc16e8b050ce20bf405788e9129a253c58490c100862e942d38b5f179523a619f810b0426132c16e8b050ce20bf40578ae5169a23a457488eb16a243025b2ca4903192d861d183bf121233725afc543043a2d7683686110ae12d462cd8035008600dc5a88f5f0b4e2d925a6ca9d04a20da452d4b23951628d42d38ab2845706f41154b05978a2e2c1288b6095cb090410944cb842609042654a7785ae0e941e08a7689970b742654a4b867e03ca501c9b71aca01fc6c949b780e23e9245acceb1a3201e465844cb8a9e084c8409019136e22d4265859b016e0cfc17382032466007c50180f305ee1c848a483a51232177616b8721229214fc29e8411063a40bc837843b211a144c3108ccf0bb9280e109854f0406074c4db88b50996042c525891922920c741d283a114062a760598efe94e3057491881549407153c80c8067210248cc10180b705ce418c0878a71140646ac54e4a71803e166c2b98ccf0c2214345388b0515ca2af45918553164b338c08f8cf2964709bc39c4b058a1a10cc6fd8b0504e22af2582c1331c7529c628684f115ca10cc7648a711c152b9668e85531a7d2a76501902f09c929de305862094073374501826d14ee34d45388cda94ef29dc03c8cd314e233da53bccbf195229c61a88a76949722d4109810b016e0b9c1e386830c62262c38b906309d6287c5928a02936f153c10982dd134f40647864995932a269c660812b1999269e0918f82932b04e46e0480f867e0b9c17e8631101e3c2245ac213077e153c19f82dd01d622d24bfc6eb1645238e51585ab151522d617e86312456203e0e991b08b270bf431b80948997153c109801705ba080a109c0b7067e0b9c8bc91571eae468419a80b30c62084c006801708420484274859305be132c47182d7077e08940764593816e0cd4109917901661084274833f22ae) (ReplayFast.packedGroup 6 0x193c30c824f09d60a8c2e986470a52285454d8a9702ce28b2323ca19154e28bc0b38aaa8a53134472885291dbd174e4208a9880db21240498861033a02dc0b484eb027e08dc1d1822316a204b4085833f01e60f0c03643c7816e0c740f9819d078e02bc075803707a607e40f9819d067e43cc1d184f10ba6143432386190525191e69e84331d8d174e1d1831d016e451c244864708a6227476587fb015e166402185d305ed13c6276848909e1212619f86670e3a1a4231aca5514ae128c52d871d210905a6096821282cf0b9433b820d066e1e3440088130f1e46d488a816702d20a746f74567812621840ce813f044604b40858849042602dc552886909d618d443e84d11a1e159c702487d94ea094452748498216088c09f809310c2067443482bd016e042c09f809310c206740968223154a21243ff84a30426291a424d1a1067e199c17e8849109628e41608a2103de01044e1486994a229741b58a3890cb195432d8ab4833b06f40ce4861953a1f9a426c337041a08c2036c2a3109a01b4420cab509462aa2036d08500da2aac52b8aa7094e1bac54289bf06d60b045238841145d01b625184d1143a2adc2c986ed09e636c40368ef2909b42145488a5515322a6c54b86ed095a26fc5418aa5058228b4420c1f90b9e093a407c6f70dda2ada3a2c3511aad17962f28b228b2728740318a5a845708ac2d6908a84572abc2d78a30812708dc1d1810b067e024c20f822b02250bde2c982f68da736142148d828b27164c03b807b1c91164e6d280831ad5024e19f822b01250bde7178d8900f23a6a049c13f046e0e8c18e8223025a042c05b833f05ce2424087811322f20bf47c2800f082a1304338806f01261f9c6888f0b009607e42fa862b17be3f2c17b85530e8915164718a868127088c08582370746044c20a810f001e01bc19f890905fa199c049917909823e14263813f16a204b477c8593215603cc1d181c3078613c480d85450d6a2ad43bf8aa88b7b2a9c55185ab145d164e0858237074604b419f890905fa19c402287e705262b0217bcbdf1a221b4c6a88e251b5d04fe096813f0427070c90a413f823208dc1d1812d021602dc09f83d30b2624247a8821319b902be17b80af05ce270c919841b083a464c22c4593827e292a20cc4191d4234aa02dc1190fde45e42638155132a016c0f980210826106c287413f846e0e8c111812d02160f0c07581190fce04fa1e5c3cb099640942c9807b1bc9164e812812300f6384a265cdd5024638121e5c3cb204a01ec09e812b1b750f2e09e812b1b7d04fe08c87ef016e281c0878113098e003c20a907f0b2604fc1e584cb027a329a265c13d1992334422e85210995164e20c8ccd1a6e343c69d8d1b196e118428d84cb85362e0a20cc41900e604e46ea44198272353a1e5c13d198d0b3e6ea81391a1d08de19f812d079a48ac3188a8884472d44096810b016e0cfc1d09217079a48ac0e181b7037a1a14318867f243e0bf44848213044613c42de8c4c84471f9c52042138e2e13aa0c2c2ad030a0aba0b0c3a30321055619f80af0b2504b60b0880f015e05543f38237025a084c0858419079600e411182ce8833058440781550fce08dc09682130216246407582ce878f0f1c43a416182aa0584265812d101e0b7c30f84188fff29cc5468ab48eff1bc455c463594de2aa41b58a4688330cfc7ab86350c6e02dc19a91a1015e010c0758fd92292451c18c84191856459a38fcaa7155217763758aaa883310642108875078e13a454a42cf807223a421988ec807f00fc21e921282c302dc085812d02aa0b3c842816105460b7416b85dd148e094452b45dd85ae0b742ee84a31486094452a45dd90ca29322dec351054729ac53984a314dd0586167908512320cfc05b812d02aa203c17b89a703b202bc3f382370996084c15c810b05ce070c02191490072011418e8389074a0e840b09233138607cc2ee853f1fb2186c81784e90d96190c24382a306a216f453942a398ca0a8c5088063147116f6535849114d90a8e01c8ca9086635620b0c85510ea2114420884d1fb60b9433b8337041a233c11a87670efe1e3c151816110fa16e46af42cf8e42203c167833f016e04b40aa82f7134e132c1e58043021602bc01c822307821f9c10983c7138607cc0e9861f0ffd0f1e43084a310d10b3e265833f008a010c16780b7025a055417b89a70e3e2b9a167c2e70cfe468c2e383c70b7a074c1678a7695cf0cfc17b89a705ce2a5c43a8aa7138612340e98a9f0d0a0f1a38fc4cb00860554096810b0e3e1c6443a8a73156a270c0f98a8d86d629324d3c8632326219c248848d10ee2cc443548ed91da33c2167c2cf044921961288a5a901f08dc19f82fd0c6e025433886670c62132c0aa9179025a02dc1738045008603cc1df880f1e120b3c0f98f471cfe30ac010886110ea12444324155846e06f405981550faa45e211bc10b046e02bc0598909036e00e41114237867e08dc07946d3934e49843694a69807232ec2198d96934f35ac9308cf0846f0cfc17e86710c6245e408582e7077e06dc0de823705ba2b022a2c42f1d9104b6109810b067e0b9c08c82dd134e29a4573854522f20bf45a68a8d025a18c433883bf046e2b022a2ca690232042c48490c9036e1512573c2dd0232016a534c2dd0232016c10989a714d2)) (q (ReplayFast.packedGroup 6 0xc5418983090c4e177c61b8ca118e6328c157829d079e0edc57544d1986e31ca175c5df186e0bac1738227045231ac7b682008997159c2688c9f099613c42a88d8f0b1f10c460f44f1807213c2265cd8b09960204296456789a2177c61b855196723092268c4d10c9218e418a8313061230cc2ca85430bbe0a243078f3b186e017c34783cf049e31ac6398ca3193617bc1db8229162a2c442ce8b128a87150c64f45458b4627222a1c42b08623202296cee9190113c67748c6c89a3183430a84d109e23ba401890751c6a3f7c8c244f189e2327c6208c9f00f601dc62b805d086a325a278cc9f085631ca268c60d193e185421c90e309973ba460f4459853630e2115c5070762036c37286430915044e1158112889701e4657442380720b3c1ea44198832330c9338d4688331064653807919951066933807f1a991056355898e87ff419c2bb43c79b5632fc03f8d6e86d30e8416b83d4824b336468d8125199108ae1158c5101023162167c3a307424882151ce61248e395a11bc5551d1101b60368d0f19de020c695406d80da38ac0408e44845701f403f8c74844710cc501421f80fe359210ed13919cd06761328abe82d3490c75c84011d6504fe2048d1e825b098c55f4113983230740418c26821f108c2fa406d80fa01b2085c41d0be9024e03f808100ea358a036c07f1d2d00ee01d806880b7070c39083d480870ffc2044041867e04b40208319079a010c075823922f1010e19f812d00820c641e68093067e04b40208319079a01b419f812d00820c641e681bd038602dc275810b027e043c0218bbf09462f3a021c043067e04b40208319079e0f340de81b70386042c26a8113177a253c4a68b0902d20b045bb870d043e086c4e182fd091a18dc5db805b1df1044e021833f025a010418c83cd0386042c08984a31605044e26a833f025a010418c83cf0dd20f340de81b70386082c0858113094625144a18169058a0b0459f8b7521e61c34574821f04362ee45e08bbb138616ac436839d05fa200431b87db1026016c2c191b507c613d42458bb482d305a407a80eb0995044e2518aca821f010c1b682e5027e0cfc096804106320f3c37483cd036e070c105810f18162c844de8ad5137619dc32a8337072a044c10e8c090b4a1e3440088070fb61e3c3b680cb180a06747ab81d90461067631b8671090e301c1f1858282270cdc19f917905fa07643388c070b5621b4403876d0461043e09f833f025a010418c83cd036e043c2518ad8821f010c09f80f7025a0cfc0208319079a03ac085812d067e010418c83cd036e06f40e180b709d6134c8bc810f140e3cec7048ee90795043e269810f0226003c20a80690fce10620b4ce0512121f9c167413f80860cfc096804106320f3c37483cd036e070c08580b7027e2fe45ff8bb115a22c741b48b5321e62fec436880110261dac3868c00827f0cfc096804106320f340e180b70086042c09f836d175104fe021810b016e04fc1b68bae827f010c19f812d00820c641e783cd021602dc09f81690b5616941b680b7067e24fc49e8bab175a19c410e82fc82d3194437481b70f1a2004409836d15921c345d9816789e60e748da413f86da2c02021c33f025a010418c83cf0dd20f340de81b70386042c05b8043027e059c0b48a6b142a2a4454b8a2d0ca21e3440088130ed61c3454d4169867e04b40208319079a06f40e18167027e010c1e781b702161c3437480b705461ab443281990d3605a450c8aa7155628bc1ca83370f1a200440388130eda1b6c88a85f709e21ff415889ad14ad05a634d82e50d5a219405b84eb067e13442518a1d156e28d433c84f30ed6205c40c881b0f821f7c3e786b9091a14b43ff8a9f094243cc5458169033a088c243844b08a61f2c28785510fce110c688422387c60fb47e98ab2833b3a8c244807b0ffa36b20b3c13f067e04b40208319079a06f40e183cf016e1c5c2e9413f867e04b40208319079a01b63338a888087166c8d18043067e04b40208319079a06f40db81c3016e085c574858f00da024e0758f8480db16f42758459078e059a021c33f025a010418c83cd0ce22a22020c06d0b36468c036809310c206740aa813f025a010c2cd833f049e010402281fd03de019c05785a910ee21d401040af90de0484010406790ba217c01040438ace01b40498861033a04fc11b83a3063a088c09680b705ce084c27580af045616f42a2804300ce11641e38a23146e283c51686f709a2018c0d18db11f9635a21e3c5ab1562296450d8a9309a2018c1e34459952e2ad452d8593146a13441e3c2c11b09085e10b8bc7155d085e10b8a310b3a28ca10bc5a50b562ab2057c09310c206742b380b700da166c0aa813f046e0c745a8810b067e0f1c10b845900860cfc33882fd22ae07dc05b80ae88b321d4438884487df104c8be42178ce20b9c7af854320da0f641f783ed0bfe085c2108458878f0cfc33882fd025a01b42cd809310c2067409f85e51ec641b430783c68acf04b47c28717078d01b60368717025a01b41e38f848a53070c38c83d2878f03ac1e9416995262abc2518aa280db21240b4809310c2067409f8b51016e01b42e9880f0bba2a9a0b3c4a3145901b642480b702162d44111823707120e8c09f809310c2067419f856702d218d4096806d078e03ac7ab829707a6) (ReplayFast.packedGroup 6 0x1d4e0d180631acd11b6079831b07a10e3e0fd83d6816711b45e88bef01662fc41c78a8f06be0dc45d38b9b0d4219b438a8f6a871f2fbc5e8846d01662fc426f87151f01067e2f9903682db1ba47c040b386661be41bc837306c22a3c5cd8ba7016628040b68b19129a47fa0b6c16d17d619c40ff894d060105b6199886d100220243a987a5109a0c3418588c5170226845678b0f071e031c0cf80f5077a05b415c8061055923161c682bf077a067c0828ace909b21b440487a5100e1db42d58333109a2e041c682bf0ed60ef40ec819f1eae2b3c31987ba909b0e9c1aa8633134d02ce1738987130a0cfc059878921e647fc0ec81f317d62c6461d886d0b56201c3b69127109a2fb45c083a71189268683d810517e20de4547446d97de11b44d08b9a934f253417e49a197d226842588a0093432fa425180b717b911b65f78bd117d20dc41b98a8f08da2fc245dc4e1117511b625884a314022f7424b80b509c219ac236494d817212ac5ee49438ca61a2a49ec2c3071a0ef216cc34305b20f3a487c1bd1fe524261a182d9079911b6236844f17c9240e19d83cc91ff083c11948ed8cc634e2474c0150175238e7cc813919d6046c66c4797818e1e5a467c33b079d03960728040918b1a0c1108324904b170c208462d904a23fc481849f118a243a2b0c38d041a0cbc85a455d8aba18b42b0489d85363a2243ec02b24a241c23fbc19d025b04b43fb8d0690e3018c6bd486986ce28ea432c5f91d59217659782c31695212642e8848875b08541d64815883e2052430c05916d1063e0df818e8bd317a4212485d90ba2d243758b4690bb1bcc3778b6690932dac5a586f916d121161e68ff31f99210619d83430409206e6b38817884e35923ffc66b08d11aee35d86c1131d14b614591a1217614b44b447fb873e3c923e7c3b712d9192612f86488f9728441a98a3c8f83155c88045058a0a453a3c7c2110bf216023c4c0b322f11dae10682bf04591b961688f288d7304444ca42719f72358a10ec27104391a8e71f86a31dd235b2351c07b1c951a6e1a18368883f107c85690d08d2704c40c84655a4d21d72325c57d0c930a743fa46479be2109c6f94639987603ca31bd19100d118d6774809284e309c492d45ff873e1c641e845e5868e1a3a2eec3a50d450eb61d691f08647080c8d0431f8cca272a076c2e700820c7c191917901da3fca2e9c6672349041608283528b2730ec020458f8cba077c3c48230849b163c01a80330499163e024804b047a3c222b3cc371901154626d84688a871774640452f984a163c61b44d1984a30cc64844cb8eba078a135c1bb00d106360c6826b04c609fe2a1827f0bbe1342135c54304d6177c61b8551184909ae13f818d04d6177c61b825f18e509fe0c684cb04fe177c61b826718d509ae0c6826b193d09fe64f84cb031a09fc1358c6a84ff327c265818d084e09fc63344cb831a09744fc42b7986e32420c6c18d00720ada174c5a113410ade2ee852f031a191431c82e905ce30e459c8c251866306c1448c9118d6327c15b82d105ba0a843fa857d1936187c65186cb0d66159a15bc18d0bba2ce46128289193e306c6358c390a5e132c3248639062a0c4c1ff8c810ab20adc1508b2c8acf2dfc5b9835b16f1154679d8c6a8a5f132c6508c370862323a296c6eb12e113c6328884d0dd60bae3b888090f1906362658639062a0c4c32582e7031a17746508c7305d60ad461c90e3053e01dc62b805d192e13c41238c6b19023124622847108c60bc45b744f1862a0c243128f3b049d0bae2658d4883d317c4375896c831b177426584f10a5e0bac0c68c39062632842a88315055e0a740f4852c831b132c2978ca10aa20c541898061056a159c64b829f00c2025c1898309062e164c02e89e718ae03cc625818d01c2058c4f5459380c2438a0f4c4cb1942311c6408c6b03a23c743bb876108c2074404b86390c960b9c0f481df08de2dba2b3c3150626132c03082b5194214bc14f84f105d6154404b86390c960b9c2678567188e32042388c6b08c62cac5b785ef03be2e122b3c435193d154629785dd188a154464b842f19010bae31282eb1935154679b8c2521c601f46e58c5685db0b9c1768f208a5f177463944f1899615446398c370bbe18942cd84f10c8a18e42c985ff0a5e31dc36886b70acd14be6398c370bbe14bc0a882928aa317742a845678ace17942e98b168bff0ba41738adf15ba0d6c1b38ae10bca174a2eec42b186d164e17482e70c6a28a438e85d30b260d9c1b68a248b270ba41738af306fe289a2a8c5510b2617742ff863585d20b9c31a835f181d18d617482e7144a0d6c51345ff993e191431c85670da2054421c8c248bbb164c1da8c568b2713c42c985dd0bcb1c743878b168bbb13c42a884cb0c4a164c2cd86450c720ba417385d314522c5c38a86d109c22c322e9c6e906260c2417482e70e1a1c5c39083cd16522c2c57d8b2716420d945028a37100206cc409876b1575164e18983090b261c7439083cd05d20b9c2e98af315ee2be41b68a25096206f44f645d386ce0dfc5818b09144e06f425889ee8b270ba41738af506ce2bf22a8c4cb194213c430c85511935159e17482e71fea0ba4173836106e62bca2a8c4cb0c323e3431c831506260c2414e82af15b62bbc2f78aed0b3a1a4c57844f18996))) (q (q (ReplayFast.packedGroup 6 0x16bc2c886050b2a089c00f80130b1116be1ec89d30b5616bc4e2882512f92ab654f82d30b360f1c55689d314de275446186eb1f16275a556c3dd07b22ab42c84aaf87ba0f644e2821911812ab61ee83d90432180c46388c90dd6232a54fc59b07ba0f6454f8595061a1a52552c8c90dde232a551c3b706e6395c4e681df11912a7e2cd87f905a624b454f85f10cc2239c2f2836f12c92a7e2cd82d3078e275454f89d70dde1e4c4b24a9f85a627542cd813f153e1c244b24a9f8ff20dcc4964a9d89fa120a54ac6810d3e263a34dc9690b3a258a169c2d30b360f6434d84110a89167e2cf837312412a4e7fc8f8b07dd167e4e6859f13052a2620e8413118a0d0c1b4860a8a8b2a242a2897a9513167c544469b8fe21a6a547c9730b3e264234dc2d30b360f6434d85a1151d1a6e2cd80131182167482c88c685a7166c09f83c70026104c2f785ed05a62a3402f869b1192231c37588cb0c5234443048f288d37166c1ec84110d3529ae04e8dcc8d3716942d3898085a72a545358f950bda17bc09f801308263cec549818d0c120b4c1228d0918de3a14688807f2132389a169c3c70026104c16989db11d6277c5f982c70dda01a44b489b903761a6a169c3c70026104c1228a9d11de278c5f982c70de201a44b689bd03760b4a54ec3c70026104c37586f90dee27044b88bf304d60b4a201c40311b12a5609f8a6b1f2a17b42f7857b078e10742098a950c163fe44248a9b80be09de13b8a999a1209cc67d4a958026104c304805f15273ca46884a919302260c375898694d7166c4f7c13f0c5109a629d88fa827f004c209861b0c2229ac2f78a9104d23e5416a824105123ca409f8a7514d109a653585ed0bde186c30883c7151a09a452189ef1526235c37c88ee95270f741ed8a9512a625b41b786f312622a4c4f14a9587ba0f6c1be83770dd6247c49b8971152719c47ac49ef93de23aa539ca73119127be4ed837712d109a62f783d907ba1644009841305ae0a247948a6914ee099c1368cfb13de09a2548ca6b0bda17bc1ec861b07ba18442c8801308262a4c4868a9515222a5e7948a82952b0f1c7ca82df14dd2a461ec88c3151a274c2d78a90951b0f7400f8a8c95270f1c1ee801f05aa0b5c5378a8da24a2a2e331857494d70f6430d83dd0c2216445458a6b138a2a341ec82db118616b4548c41112f92a3630d83d907ba18442c88a8b14d60a244e280130826042c4738a8d05aa3d6c79489d30b5209b41344a8d91ce271400f88c3040607741368cfa95170a245344a6b8c22186c20e828914d617d416d86e5151a29d42d388c094d70a2430885f1151629aa547c5a7082225ea546c3d90b3e168420888b29517007c8d84a898b3a2602535ca8911ca09b45354a898b3e00e453a4a87803e1fe47ca8200950b09444884a839d9a0a846cb4a7587b209a453a857d1d5e01d46c84a759d7a01d46cd4a6f94de2752134c3d91a2e348c53a8cb0827f017c1ec83dd0b2204fc5418269080723ac2d188e6827f017c1ec8f9f027d09a61348d1708063462541c3d91cca100c7314a7791d6239c2d288a894eb2824150857d1e6529a675c8d1f00ea29a24f7c3d90512345c68c840313dd29ce45886f9118d29be4e986f912c929b64ab89810df2260a535c26719f5297620d801d036239c252dc0eb017d28e649386f5126528b651684ad092a26a2516c981092e25d2289c41b0826464c289479b90e60f9443343c7945a1e6c1e38a38948f19b410246e58026104c37243c7948e0f1c01c89bf0106020467b4a4780ea01e467b4a39945a1e6c69a8e4f00fa01c44df8039078d28b651c8a2d1de210c45234a2d94721e6c7278a470026104c3f3828914b226fc1da80771b5601a408289371c3243945164a5985120f4a52ac673060129361b389369497137405a846a948f3afc51cca39137e0a2451c89bf0f36291c52584311ca9292e03c8039086236e2523ce4100f200e46ce4a4394860d741b088ee9487235c1b5896c948328fc46b8363123d28fe1ae835b11a128ee415835d104528e63cd8083084e390251bc41d082628d6341831d06421a04156860a9453208c425809911a11e6e3cd8a35145226fc3cd80391b3a01d475f479b884e1e6a518c67308dd1e6e51884331a69095e1a881d10f360b2416181e304ae1d72519c0731b5528a65148a33146b3afc692805d08523b12519c4271a6a28c602e8a2d885e3b92514c43301023afa513c35b12a528964c6899714470f6c1ec84b1092e20bc8a38988944319a42b84a1d892212ac4184a1b88ba218a50ac85b126e0db44b64a119f5e315439c4a0f83e60082019c0370066121a503c30f1f61281601b925c93eb27d41ad837314e9280e51d926d147d280602a84c1215127e62988f4893df15ac4fe47c78a3a1f1a4f6c0c3244a02ea4f5c1391f46376a09ec13d026604dc0978ccc8bcb1c4c2f249e788c237924ddce8d135b0a6c6cd49a7a34202fa4d0c575050e15c24c2cfbf234d25362f8870f0d9d0eb61a483ac8dff1a7c33086ff0d9523161a182df1f85213638b833b0f170b5c90b413da39a330c09e8cee8e531a84368453b922a1be4488432ba3c6006c8f742b38e020aca182c0cf076214040c889e1219214ea069c0d3019e144a071c32b0cba077c2d682f30b1e1e2c182872901c50b4e1d082d307a9) (ReplayFast.packedGroup 6 0x26f454d8db52176254c08b8ad186a23802567c07500d235fa565c3c70df20d845648abfa176253a552c3c712621bbc1b089332176246a4f7c6fb0eaa468449847a18f42278c37a89bc8f431bec37789c08eab1bec37e89da89ff27bc4ed86fd13790bfe164816e84ef0aec09f83c704ee0edc7444277827e0f1c27f827705ce19b417f898f0d3e1a84366835d129e1bcc4aa46cd8d9a17c447546cd8de62a6c47842ff876e31ba13bc13f078e09dc0b7822705a613fc09f83c7083a0f7400c84130b120edc6378e57204e3a1c1ed852105fe1ffc1ed801d07b202fc0609147037e26e4512853f8922267a17fce8708d60bfc6e844ff82de089c09f83c7083a0f741ed80190826007433f86611e3642147e3830905a6409c23480bf076e3a1c6e88e5705ff117c178892285a7007c2b5820483d307a445e4277876e31b20f4c6f52226232a0b7c1e902de0b4c78d908506120d2c45686cd06b622ba0b7c1e904ee444c0b7422186b624ba0b7c3c70bbe0aec11082d3154a07a42f883dd04ee0f643068efd1596231c2e7898113a604fc27f8abf07ca26a447589c907b605bc3aa87a10aba0dbc24381d9125e0c3c17f44ff87b21a1463e83e5135105be1e3822105a607a42f883dd04ee0f643068efd1596277c37a89b9118e173c4c08391042a274c0c6813f08360f6c00c84130bce14fc29a8abf033213b41f289a9090e13fc062831b11460ad4030816e95970f6c37988cb11e2173c4c3836f096624cc41f84a70fae266a552c5ed03d10b4e1698221116216562e6896907b60f642e78957096620ac8a38aca8aa319ac2a841e984ee0b4c11083c7154a1f3c2e6860d0b9e29b42ca896903d225b48dd86f712be13f4565c49b12b516561e38221154a17343e7859515362b264ef86ef13b5165609f8277154a08843068594957f0f641db8e82954b09dc1698221078e22c44648a73154a1bec45e860d0b96413c8dd88b30c6613f44e588b9093a208213bc2d3044204fc1e38013082609dc45888ab1592232455286fb117a18346da8abe95930f1c09f822105a609dc4588ac9003e17c42f688a906460dbc4564ac9915622c4009841314e6231c37e86f3117a232c381860d157f01bc3d346cd8cfe10741ee801908261a8481386cc83d325a40f4897095371be437985f113c52a5e1e3896d12d21bac37b89711b6a257a13bc2d3044204fc1e382770c1a1734134868f0f4d26ee009841311f63ca43d3c9bb05420a746bf43a9883600740a5811084ef0f1c09f822105a62a5c13b83dd0026104c1ec8a9b21761e9c7a083a900de3f542c488fb12e218342dd89bb0bf2259254dca9705a62a6a55dc5f100bd2a6e4ce85f115352a7e0318d7e95372a6c520893706de246a13bc28d04ee17343e788d711d6267437988f121762a6e52088d4952f091c11049ad9afe3a3470082a106a223da2c4c3b70772389a169c221027e0b4c2c487cf07a6173c1238013051a229e3f3889d837a01223e7c5c5021516261698343044204fc1e7813f074a0e8400983a3082601bc1ee83d90c1a17c42dd858911ce23c446685f9137516261238a9a85a7088409f83dd003e0f6416987cf0c1a17c42f688a91182080c19a88ad03c2395c1e783190b3216223e7c01320390b4e110813f078e232430682d3118e1bac37b88cb117a0e9437384fd11723f841a2849f10410b4e110813f0c1a16dc1a388c3079e485c38485891156232c2fc8e8c84430aec09f8e89078e0b4c11085f1113a0edc46b422185a61f3c08582211f2a2a32110c3c7057604fc7448221114e29cc19e89ad123e0df446b49ad8df20b1c47548a792da0b1c47747cf85a60aec09f8e89078e1f3c11082d3114e0d2c1e389ad13de25a4541c6f712bd27be37c86fb137126b61e382d3044217bc453834b067a0aec09f8e8907ba0f6c1db86b512d2247c76086eb06fe0d9c4b8885b126e137433a8f58914f0aec09f8e89078e0edc45842d38442004c7e7422184420aec09f8e89078e0b4c1db85f1113a22a446b88e715263fe47c58ecd119a17e4478489d857604fc1308e888c0f12444ad42d393de0b4c30482bb027e3a2475c86070d1f004c64542d385760b4c4f78eb9044204fc7448c8719120fbc68a868f246e020c71e468f9d12181e03d8d968b5f245448b86eb122116561d7900a85a7088415d813f078e004c20982d30b5e29cc458868f154a18cc45388ab0b2a2a5a2d7c221057604fc7448589079d16566438c89003e004c45582250c0e22746cb45899186004c20983a1074a0e8c45588cb07de01bc2fc89ac85a7088415d813f1d120f1c00984131c7a0eec45883d51f860da41d183ef115601bc541422187ba0f6410c8595044222ac15d813f0026104c44e8f291b2d0aee09f859b05a62a7c2c485f10bda16bc1ee801f07b2274c4e488eb0b22086430288c7040624440ee82bb1cad16be2c485ed0be20634169859b027e10741ee801f0032104c1ec85af0b562aec340869f204e3d9c1038abf1583180c2c84abf9536239a55dc5ed0be20f1c55886f3155a2aec461884d07de18a2426c343003e21341038d1495770f741ec859515670c3479c4ab187ba0f644eb821911952ab61ee83d912ca086445845af8bda0f1c1ee83d9138a16442ca8603061a0c644e883cf0de6258a2c4c3d90b360f741698a9f155a)) (q (ReplayFast.packedGroup 6 0xacc29cc68f11dd0ace1e389db0de6278c3aa89bd0026104c0ca82db05660ebc30482151b6a01a415a42b3878e065416d89db0de6278c3aa89bd0026104c29d82b3036a3ca445282c3153d0ace4e786ab114a140429c4195878e276c37989e30eaa26f401d89ad107a06fc4e782b30a761aac45283b1019e14040ca42b385a20aca4e7c013082601a479486091b6926b606f8524934f1e2429291ff05b60a5c79e85888ba31b7c3d391a10f4e24c44e7834b0ba21a4204ec09d07ca375a2e8c03b0e12273400e8665133227ac41e89ad134e02746f085551bbe1744254898293d719944cc83db07b2451c28189ab091e260a4e7c93100761c244e683db07b223240ef89cf069a0c7c4cc8695228e26ac24785cb1305273e1ed89ad1377199423449ad907a00744cc89a714d51c261ee87088f4f00ec1ee87a7116b198c2e0857090833d6451347a7803e42143f882048e13198c2bb46df80761b3a347c05f15c515a634785688d6b00ec50b83c68d570684031881a8d1f086442d83c7083600742d7868f10ee1bf4379886b10fe1a04381869f031a04444c78f050cda215c1ad88528d1f086442d85af00760f1c347886b0dea1bfc43f468f8432216c2d78711103a136c431841b07b60f648f2830f090e124c43345af878e106c1ed801d10f613a437c8877063e4214332856d817611ba2b4c03b078e1b3c50b887a8ac719ac1ed846e8abb007c3348a468a4b004c02342ff8026012213dc5130a79051e0a3814907a2469c1cf81888433086413a821904f60f4a159c6090c4d09ee009841305ae3ca4111c223116909d602f826b85ba0f4a10cc219007609ac1a385b704ea0b74384921707de189a13ac21904d6172c33f818d04ea0efc6be42758076086413585cd00be007c89285b7068e09d438492170d1e23341f787a684d709ec02f803b078e09ac347813f05ae0e847fc92170676467c13a88eb11c21bc4159860911e109ae13d805f043200ec1e380130a4a0b7c30a83bf04d623ac15982ff11c10ace37886f711e20acc477452584f6017c688427b80760b7413d86cf00ba0a4a181c7e7052509ee16e818d043200ec1e3801f07b6189c13d81850d020e947c583cf119e0c3c1a282931e7a017414782050ada263c23886df227909ee0e0813f0fce344213bc50113c109d613d8274843300ec1e3873904ee0b7402f826b04320d1c7c986b311dd086613b82dd00be0b5c00984131e5200ec1358fa1043223ac53b830311e20ea61ee83d915810c0e01d821904ee0b7402f826b11520f1c20d83dd003a1bac37888ef11c2354c72f884b149216ac51088e485a70f4c1e387e700ba3eb4367818484ef00ec315421987ba0f6410c8a9305be188a135c26f22dd05be4648983139a2d5c498412593d6049201dc03b02de08d611382ba830b061411a89c10dd626f211ac6f10dee278a0c2c9db13be1bb44dc413f8026104c135403b830a0c0c306803b027e0f1c11a833b079e485c1d2868f0f4e16ba11ac03b030a063411a8277083a106c1ed831d074a0e7c355856284ef08d42e1816f044e04fc01d8013079e0d14026423582de089c169860d027e00ec559823504ee4544347427785621e9c48588f303be399403d8d72830b18340c6803b046a05bc113813f078e106c00c84130be217b413b833503b631a47328e6d0bce0f4c5598e670a4a004c130829d11c223340dd83a103090c0e306803b046a04fc1a383030be2485c34787a704c22332181c03b068e05bc113801f031a19fc1d4898f24b2199c476860d027e106c00e83cf242e0e8c1cf868f022e1e9c48588f3060623da1d4c03b027e0d1c20e841b0e12383c1e742bb80260f648e04277803e273a01dc277046a00ec13088d6807704fc01d828d04ee08d40b782bb058223ea15dc52d04ee0ea40ff896302de0aec0ec85df0aba25943ec8771210a25a419b91268a5b0f741ec86051df90ea60b78227003e3db401d813f05190c0e0ef8b94807709dc0b782bb027e00ec181891e85170d44703403b8bde258c2f8896d0516104c0ef8e230c1a26ec1b3837f056224dc42d91ed020a00ea181c2770be225b4145816f044e0f1c2968a1500261e24023423584ee05bc15d813f078e3a242b489ef02161834742823503b20c0c4b6896303be247c8d086b5152e3a1c4208d090a5a0ea456889369083004c2098ace860704fc15d8e890c1a106c00e830307420e8c1cf868f13590c0e2b4813f05763a2411a816f0c1a233c1e7830d055e1a3c3d3890b03be23ca11ac13f083a15a44f78e8502de089c00f80130826395c4bc82051a1208d442088cf242e0e8c0378e8e846b15a415d827702de177c4b1855d0fb21dc4117c235060608ba4f7c569027e09dc0b789ef0be2258c113801f0406235c0ee8e5693df15a40b78227027e007c2f882031cae0cd40edd08903b6077449549ad822e26b22b4c5ed0ad204fc5514569827e0aec7448569078e0f741ed89ef130617042f78a9111b23d641b5893a93df04fc15d85c31d110bfe0e1804684ef0aec09f83c7076609dc17f8e8913de2a6c551ce8507b210047414a9b8b86170453649ef82de089c00f89ef040a076417f827705760cbc2ef82350ed242143db8acb0aba27324f7c2ff027e0f1c13b810b05763a24306816f044e106c00e8aa313de2a948d08acb13b6) (ReplayFast.packedGroup 6 0x25a41e389710dd625b432e809d0232007426d80c10265090e1e382190d6a1f644b489710dd625b437282428fb33d4404e46b5878e02741b286b5013a0a141b2c09d0232086401d83c7003a1f6432e83650e121a840ff913f0182128414a4365878e08643ec865d013a046401d801d12d225c4375896d0d4207fc89f891f01820d9232ec65d1c351f6610c83c707ba0f6c7ac87d90fd213fc4b48a8312d91fa604e81190076106c33584e50d9d1f6604e81190e563c123d3c35f12a51cae20d801d022a09dc088470995921be437989e2848708641e382e70cda2a544b886f112be007404e8119083600ec0ff811507b60f6409288e30486136c298882b12b2120c249895a8dcb00ec0ff809d04320f1c36782e70cda2a5400e81190836045437289710de2257c26d80bd02321f9c0758ae519d6047c66c46e585ce19b454a86b58de60d7c4aa4569813a046410c83c7003a0f642b480c1017619ac2ed85e309b6191432e86b38d021a7c347c18d131d19164ad849712bd178e04e8119003a03042c4c66b07b611a22b4c2190076128448f836582661b3a1abd19312b504ce1e38219013a063408c856912e21bc44af84db12b2027c1b2893720f61a841ab85891b8a04cc3f38cc88b13007420d811107b60f640dc8171090e28721abc013082636f41ab811f112201bc6e28d4b0a6205ac6ee45698d3e1a0408c841b003a263c33584e50e0604441b28f05126d12861e383db0de61284335846e894300ec367809d02320f1c20d84e509420ee41b8835f1b8a24cc48d853113c1128608c841b003a0acc38181111e0a0d7c48d809f127d0ace4cd809f12650a561b8892e850b0d7c4a742438cda434a0ffc66d13b9027610c803b078e106c00f856905660a5404e864503fe0a1425084df09c21974340869f031a263c7b4855d040e090c2c444a1803e13fc39c84dd0d1e081454d85e309411a3e2e78a6d0d1e178e37c84a713310a160ff8645052a00ec1ee82850ae219a42f1868f925e0dcc4ed467184a22afa2f1c03b078e191410c828507ba15c43348739052a13fc79f854f013a0f6437c86f313d626644f1825d03f60ea42f18a73139e29bc3f485a50f663acc6cb84a709220fa22c4c58922360a4a142c09d03fe007c102820700760b6c31541ff80760f1c39c86b303fd088e1ee8faa83ff088c1e38645043200ec2b482b3052a06543d38a7309fe02744ed868f0de607fc39589e3139a16244e785ab050a3e82111c7a7078e0a54322803b0ad20acc0ca809d003e1c2433882030d6a1cac2c482850dca088a3d3c03b078e19142b482b3052a065439c809d03fa07e44f586f91392178447547098ad20274009898b20c119163d3809c8a7349140a8c3dd1169027604e91a1013a0a54159856900760f1c0a886f9032a269c29c4195832a0f1a0a8c09d052a0acc2b4803b078e05440cac4df0cda3dd432e4151878e00ec2508738813b00ec1e3819502a21ce42508195013a153c0a8856905660f1c14a84ff09ba19d41ee83db0df21bcc498884113c505461e38295032a15a415984df09c2027401d86cb0dfa24bc38481df03c2191447582db052e05442c447098cba0ee41ad8e1f129e442c78246cb931a26e425584911066464c4cf465d8cba270437989b88cbb1bf437a89de8c8b22f437e88c68ba322f437a88ca832b065433085690566137c14a803b078e174432286ca8ba3198433f898f0dfe1a8451c835b128a16b637a8954832b02742a78295078e1ad449883270cba26b44c187f1119205bc0ef85ad0b6e275410785410abe1f643b883b70459027614a82b30ad2086401d83c707ba00741ec85d1032a288438489cd1256230437d86ef136627442dd85cd09ba26b417989c51e5a26444bd89a3106e02fc04e4a2194e627bc4e686f9139127be2e283d68ba30f7426f85d1245e26cc37e89c88ba31c244d986f50dfe27420cac295078e06544e686f9139226b42e8897a935b0f643aac5cb0821174611380132095065601d83c70e121ce40ca84a18d66276a0cac3c700760a5438482270ad21be4498819506de23ba14ac21900760f1c1ee84a1052a15dc1eb87090cd219bc54d8969094e256214ac2b30ad2086435a896d09be13844af8959052a22c479589ac852b08644b182190ad20acc35a896d09c2256426f895f135a128410c86b512da15a415984df12be174448f81df0076198436586a1126e290414a90e51729174610c803b078e19b48d086cb12d21a7c37889708943086401d83c7094217444b644a18eaa0acc2b4821909be13844af89590432007c25084a312d23d6c92744a1843212844d6c4a312d112862e584a112ad1d561598569043200ec1e383dd0eaa137c33486cb12be15c434f89710de217044b44755843225b435ac03b078e174635987388567086401d82b30d6a1b3c4b6430585e6256a159c03b078e285c15942f387b60f6454e42b380761b3c2e8856904320f1c20d801d0eaa276c4de86f313c60acc4f582f30e56162414289ad02b2057485d883d060a045a395c755137a06fc4d6883c85e707644ed833307ba0f640fc81fb0b760b6c49889cd14de195c2ce85410abe1f6439582f3076e025c743846b08be26624f5c03b0e7209bc477468f878e276c37989e304320f7400f83db040608043388f590a77290c4a942b38076))))) (q (q (q (ReplayFast.packedGroup 6 0x26641ce82e90b9e0d92174c3c7045a1b541ec83291332276c009920915220ba4024439d857623241948999045a276c4988657065a01bc4b683c70daa166c1ce89cd03be0ea42dc89d50a82449c3b387690fb61edc3c785110ab624542fb85df05ae189a1d4c9db06cb0d94548439d8652266411689db078e1b540c283db003a0f642e1866f152211bc23484dd05d202ea194c22d13b600ec1ee801307b20ca42dd839d104a012a1cec3dd07b216ec4648931003e273410283df0b56077c4c185b91c450ca601d83d906520e744e683df1306173c208439d845a276c1e386d507b220942538a9086530f1c11686d500760f641948825152208b425389da86532754464820f13b61694498832d139a11842c7422d87523ef4057822d139a0ea41a3803b13060f7c7358998845b02bc1d483c70dda08b44d9816f135a26444bd83292326123c4d14329935a004c3c985cd009908b61d48fbd078e1bb41d48347045a0ca41ce8e6b13190e761d483470daa007c1ec816f210a248c1ce81c31e5a0da43f8919324b216dc1f78901116e26244c985f903be0f94739439d80261fc4026432992ee05bc4b9422d878e1bb41d483470cf200ec1ed83d907be25dc3c9859b0b6e17344be88b3041e421449082e30652077c1168975090e464c2a580c5105a224c32f839d0f0d08b60ef8329041e0f1c376803b07be25dc2598771092608b441682b9042512ce3f1878f0f1623f21d4c6d500de00ec1e386b502de256415fc0af135a258c064c3df12ad01be01d83c7076601bc36a86ef0d6a1c244d6816f015e260c4cc83df139901be1d983c700de278c06489db057e2734259859b0b3a0ea453744b380de278c1e380c909fe0ecc4ed8333057e27342818a6d05e626ac1ed83d90a76182425982690fc61dc424f8491082220f44cc85cf0fae29cc49881df0ed514ee03789e3078e032427f89db05e626ac1ed90e112a6127c248883d13321f5c1ad89308a07276c01d83df06ca2662259c5f70c12180c1348a6f042216021b2c3d9096620f4174c49b0bb626aa15fc3b3019201bc4f182bf05d20cbe009804a861316d41d442e993b60f1c53684a7133217141ee83db0cde3cfc7ac85ef0a750afe1ec8824819302bc064416f87b6007418f86651cd60d941a0856c819301bc4f189cd00760f741ed816f0b96260c1ef89990cca3d64064895282df01bc4f182bf13aa1fe40b789830a0624c44e6801f11920814174416f8ff2273401d801f07f20f7c4cc86651f6a08140b742bf8b6e0ea213bc5cb12c103261ad90851261027633280c880df0f1c37d806f013a1e8482786a506c22512064c34101720bf204ec06f06f22b2c01d8309015e26b4296822b05e6413c31986970d4a272c7da809d019220bc24e898881930f7c41b849313450276459897312f620b44ba893b12fa0cbc107865b019219f422682e507161e42037c379159600ec037809d0612160c13b89ad015e08aa13bc03b05e609dc6da81250c661a5c4e589ad015e17dc15f88b312e625ec4ba893b0c06196c22682e50fba25f215fc6030b5e0f7c48588c1138a20dc4d18949057e19ec2d385608b5f240445b8993105e2a3c4c4893f057e19ec2b0c0c90ac1160e01d8f950a0608ac09286331f6908ae4c389d107be266a04ec3c70df60f643d089070456267c3f883c70f4222f42d7832f041a0afc2cd85b70b82172c4da89b312ee0f947a5858280df2b2c1e386fb00de1e84483889b0fe222f404e85af8b5e26cc057c6b1015d027615f83c70f420f741ed859b0b6e172c4da89770cf6027418f866510663d6406389450ac30b942b045af8a9e22f400f87f90752081449382e9136901be1bb806e86130f6c33283650b5e11a2057cf950b822a32037c379159600ec00f83db002600744d6806f0b5e212c42f86b1015e0f7c4dd886280df2b2c4d6830900dd1ac62f7815086cb0f6c26e89ba80df004c1b2804b0026104c037803b1f2a0d2c73585690d56166648583df120115a644f83df11290d96009841300de23f4355889286132b2c4d68013037e0122142c3dd07b225f42dd88b284870944134421980d20ac2099c20b078e0f741ec859914de0844107826914e60ebc80741258762251a04ec03b131a17041ef89b2813319cc238403b878e00ec04e8119024a0a140998365061215a439c809913c61ac46ed846b056502661e383090132027409986ef0485026604e8119024a0c241b285690266086401d83c712da247c39c86b11bb6026404f882b063e256235ac7a112e225b4376895e86131b7c092866106ca19fc04e8119083600748f287e70612263c35081150bc7178c09c812319b1178e6de812719910d960998125013a046400e8364850b04cc092809d02320074142836581820c7c05d428584320d94142896d024a027408c803b078e15a450b4365824a027408c803b0836198434f8a950d920c248f2428586ca0a122b4c41b07b613a4250c66508dd0d961bc809c850b0274099824386e224c2099d085024b02741b28243050a090c092856902661284173866d152915a612183c70df2090c04e83650f4d090e04e811906ca086450a821912d204940c68a950cda15a2099c6e50ad1049600e809d0232106c1b2811504320f1c35a896912e21bac4b687d9048604cc2f181248267086435a8243123e) (q (ReplayFast.packedGroup 6 0xb5c4b642e985da0f12171c3af0f290afe1d2839c85531c2c4e742778946288a135c261223909a601b83f484870ddc44c410b81c2042a0b3c6ed02cd05560668154845b1c646a941db8cc217920ddc4530a0906161d2921c80b71ab402d416f8b4e26c209fc2670f91049608d879c821700a44b7409d84e642c204cc05b00de25b416f86150575016e1e3801307b2027404c812500b6061446281bb068a3f0c08586152381042e04c83c7024a016c0c2809d03760d141b4810b21c204fc37b80cb928a032c470413f878e049402d8099013a06140dd83451f860d944a7410b81320274135405b813202740dd83450a7a042c16e8fc300b60e8c289410b813202740dd8345027e0f6413a8423104a034c01d810b2296274447885e102dd06ee09f81b580260f648c2841082df10cc6aa413f824a026404e80d3078e106c1ed841307b20cbc1a182df118a281c1ea89df15220e8c8cd848b093626ba099c2d707a5049604c8347013a034c1e883a5073e4214499836712a9038e0ed88c1115a078445440cb84a2241a063c20d041e243204cc0d300de00ec1ee83db12e2026448f80c7015e258c06583df12b219947ac8a4c819701bc06380cb12be06cc41580990836255c13b84e30356038a065c0c700de03260b78959057e00ea063c3c700de02744b486f712be14f403783c712d21bdc4af8099123e0cb417180d312e213f4280895b11222934065806f12d219dc1e380d312e20f741ed86a51eb2438482785f70c0609a4537839904220c1c3f0911f0922258c33789588133034c0378971078e0f741ed908512d21bdc4af8099018e3d6450a40c780de02748428969078e1bdc4af8099083619cc5ac409980de034c4b8809912b225a4179860681330f6c05c84dd01310276037841b0332031c092813312be06cc04e84e7210a038a04ec06f024a031c0578963007604fc3fc809d0b9603244ac413f80de031c092813312be06cc0cc891f027e038a0d9c0af12c600ec1a6831f12b20f7c4ab85cb0d29038e48f882b01c612944ac40e3815e258c1ed866504ee11c47da8957012e038c458413f80de04940698971028a3c14526413381a601bc0928971018e0bcc4ad813f02de25640df8132827f049403780c702de256401d841b003a216c27484d5210a247c06087e7013e10cc6664133892620aa092c0c701a6106c092816f038213a40e0801d038602f43f3841b037604444ca85d310fe214c782836710ad049606380d3024a0c4c1d2839f073a255433383671265049609280c7068e0f3a092c0c7068e034c20d801f003a02bc16e82df00be0c8c0928133036604fc85d81171cd602fc271815a827f23c41be8932826706d485d88f1070221fa092c2dd077e06dc0de841b003a08b2063c3c705d21bdc09f80c7024a0efc20d801d05ba04cc0e0822d82222c3c0dac1b510960db446a41b587020dac42b4133830a238485d836b128904960dd81b310d60b741c088e0818f04fc1e382e90dee19dc069806f07ba004c4b8895f045a20ac19c8305126e0b940638a97036a0ec428081250bee182430186150c220aa439581970c6609a45378571018a0e4c1088963060e1f8488f40c780de0ba41e386f712be08b44158305126e0b9419c80d312e204fc15c86771122031c1ca837f02660e5406382e506720ae433b83070eda0e3c45882db05aa090c46b438f86721a24119437f8bee1824301826914de018c899430581a601bc4b889e109fa127c4ad422d878e0ba437b806f12be034c4b881bf0e563c14116413f878e0ba437b80d300de04fc4b8895f060a0eac35289e109fa256c24f882b037e1cac810430580de04fc1e382e90dee257c0698971045a06fc415849f060908b60378a14827f0f1c17486f70836004c209801d06fe08b409f818510d606cc44d8069022e3de44a2890700c61d141608f8b117904fe33b80d3037607040e1884310fe215c40e8395094e04fc1728339018e17dc301884f10e6018c10887970f021f8c15e82c1223e212c423886f0b8a17bc1c7422d81a6106c00e84b303760704088822d10fd12ce1e390bb03090dfe1e382e90dee12cc28184ff06fe249a27fc1bb09fd140e1cf88ce89ff046400e841b02223d82259c0d306da25541d288cf06fe246a253c1c3002620d209fc3a5027e070c0098609056a0854023413b81ee018c09d8ca885d3034c037896913be0e94174833b079e01bc4b480d313be0b7416b88eb0ce22442174c06f12d224bc253806f12d2034c4ef83a500263e2c80e83ce845b0e9478140d380de0f1c36a822d030a034c375896905d224bc25981c106fe21da259c3c70dd624bc1e984a785ba0df447543a991d609444a7436585ba0b5c54288ea85d308b403783c701a61bac4b486d5030a0cec17483690ff60f1c375894f12220f4c16e825111d50ba61e386eb083600740dd81c1022221dc1b68f61129d034e1e3822d0daa0614037841b003a25b4174836501a60ea40dd81c10fce0444274887b08df02f44ca43a9878e08b436a818500de25b4174833b06d224541d48ff71f5a0e7c20ac2dd12a6094447743a9878e08b436a818506ca106c5ac40d38836104c0e1804101a614f21b2c2e900260ca41b2920900910e7620e841b063a0e7c20a436585d20ca4009918486530f6c3eb42e9845a276c1e386d50652) (ReplayFast.packedGroup 6 0x257a059c3d9016626e448884490586490c74240b387b2168c74a82c3120e464c059890483d70f644c08977094625cc2ed8a2c835302640c680430026104c7948215033a0b8c209801300d23ca41ec898700922a841d6419d81324822069c0d3035206ac4af40d3905606b441940b38b4611241f28ed481330264069805b0e1a1c843098619041a0e7c2e783430b8a0f741ec85bb008602cc0f5819d00b61864009824d1e160a5a126c39f079a004c45340b381a6016c30c80430165034e04c85cf0b9a260c4ed80d30e420932106c5cf013217340698721041a260c4ed824d895a26f2106c5cf0b9a026412680d30e421864021820d05da24ec4a784ad12890bb6009836d06ce22743f3885303f20a5a106c0990e42186412685cf0686010c0098413079a0e8c1d08131051e07e4106830506ce248447982ed124d0c1649d894511ee0bb6224875281a7026402d80d31f16278a126c09900861f3c0598f970b8a173c1ee83d90b76093431387210e1a067602f80131a222f7c785819d11b2239447388f1119a23842ac85f9089239f2126c0991f2e173c1ee83d90b760634021841d0826184c51b860b15120e9412640b38026104c79481312016184c774803a813317142e6859b0086004c209806f0dd2186430982470166017c3fb88e511d6235c32983330d1620243d28099042a088e31f82b08133017c00984131e5223346888bdf0ab20262059c06f0c26010c009841301663ca4098900a816702cc2ca824700de184c2e6804307b60f6416182ed04460c9c1998331125e244441d8be7042a3e3c15a83090a26265c18d848b091e26a2179c9db12862732111c0b30b2a0b0c03786130b9a010c18380b30b2a0b0c03786130dd217142cd80430446273448a8653042a3e3c15a83a706121a2c4f1838912a6229440082f30d3a204c4d584f50db5088e021859501660b0c176806f0c26088c182830909362412184c2152009088e2cd806f0dd2091c2e6861904461a2c40088130086165405982c305da184c18483231f1e1c2c256890686470ac448b430981661654161806f0c26010c7f382b1111213d4179890485db01bc30985cf056223f2059c2ed0b2a091c03786130c321ba42e285cd0b9e166c113804306120a144c1898112f619ec11183330a821a2c40088090f4a0c8c0d681a1034a06a44bb889310be20b43858a4b065e0c14059897300f225d434c844d18621cb2197ce850ab23a72191c333068224f41c481eb11f90c2602183d906123a0c2038e9086131654123806f0c26186437485cd0b360f741ec85bb00860c2419189d513a6088c199868b10121e9419782b112190cbe4e9833313aa01bc3748063127a22841bc837303520c143cd892d0f1220e2191c04306120f9403786e90b8a17342cd8323071a0cbc031830511460ce41a0c333077a1e8c401868b0ca2194c4e64339834206a48c9881e865f0e3437489a91356268c32883330d16200440487db0f4a1e3c1de89af035a1c2c4cf432380de184c02182f31356241410a82b5074e0d844a0431f9efe0ef2184cd7f07f6360a182c3db07b24022179c01323264612176c24700de18642e783dd07b216ec0c6804300260bcc176896512ae0c148c2830907ca0d5a184cd7500f639ba179c01308263ba4034813118d2463a176c2ed048e01bc30986190dd217342e7804305e6260418282c3060f0ac4488430587b2396c72c83fb1cad0bce2e682230b360ccc34588090f4a201c3e983730b8a173c1ee83d90b76026415888f3121a242c47e833d0a82157c1ef909312010bb6123806f0c26186437485c50b9a166c1ee83d90b76010c4ea89db139a150419986530d16201c40487d30f4a157c77480990562245204cc2c3127a396c03c8d708087026416f806f0c3e0264120809905be01bc30e82db00be010c534843308623502037c06f00b625b2062c05b01a6278a021c09905b6017c16a841300263ca416f83dd07b216ec11392090092031420182ed13de18741e3803b008629b2176c0c5083a17d42a282ed14de0f1a062c41d018a17d4176806f03650bb61ec82ed12f623940218ae285db0f648008d7b00ea0bb492184051d5d0bb630b8285086629d2172cecd0482491a111c3dd0c9e19643288577139108364478367111503664ef89af0922266a04cc2bb0132187c02d40c587ba2a2a04cc3dd07b2232406c89cd041a088c0628e230b4227542c886170131031611180d9139a03144ed88c903be468c4984223818a276c2e5832e841b036406289db003e08141a08667041a187c348420d818a276c00f80d92346081206cc0c513b60f7433180d9041a26842b8861d150d083606c80c513b6004c2e38f0a81b303144ed866307ba004c2ba85c70095031646482ed018a036448a820d0dd20ae41ee83d90c2e187430f91690ae20f5c4ea864f03b216944a8878c81b30314176801f0c3a0b4430f822304020f5a062c06f12da0b5c037896d01a6278c1d2868105da232419b867705720f7400f8013122a026410690e10dc6254c31982e507260ffc16e830903b2467c11289d5245616940628f0f01b10bb6176891505e601bc04c80d312da278c870841485e723241768915041a27342d582f285db2324176820f0a5a2752176c9cd119216ac17682f38dd221b4403876d066e0ae411942ed80de))) (q (q (ReplayFast.packedGroup 6 0x26e43ed88130e421c2c7e9896913be11e47f3404381da150402d80c7118e168406286590026011c8c989a90cf6012c0378111008606840dc81dd051e23aa0dcc3d91cc208bc72c8c630ee211dc357862e8343016c06388c70026012c0378111008e010c16282c1059223ac488896905c60a5a0b3c05b00860b04164891112d20e84111890281db031c02d8013009601bc0f581110086007c46189d30e3a0bb42e58965138a468c1648237040a0a8a063c05b0026012c03781eb008e464c06286e90ca2031c0768167037206820f5c3d90b7210420dcc337041e16941758232834326d424b89a482cf031c02d8013008e464c0b340ed818e016c0098047232603b40b3c8b9092e22f2088c3d90c321042076c2c9066e031c062865100de1ba402d8013008e012c02181110576166c2dc85c30f1a201c3b682c50582059c4da89b30372449c0ef83a103b203b4493416780de1ba406286510576166c3c688070eda016c009804b0b8616e430c80c7008e044419b80430582059c107823103b2068417181eb052223920f5c1d900de1c3434380c50dd2010c0ef82f9052623420d0c1d9051e23320b3c0c500de059c4864111818e016c009804723261912082c49712b5031e062865100b6004c023919300de1ba402583d90e421c2c41284110b36186430985b9018e041419b878d100e1db4164895b12c6259489381df123e0ca42488958820b0314328806f0dd2016c02188c3117222c446582c306661a641c888ab0d1620044098fe70db20ac4774873908560c0a063c0c500de1ba402d80c71162232c1c88341034a0684423888106c2041445740c7818a194403786e900860cdc3c688070eda08cc10580c6818b01bc374805b0026012c1ec88c9018a1c6c39089db12da104441283370592166c2dc830705e5031602d8013008e0f6c4de80c501d6464c4d58497091a276c2508998818b26f402d806f0026011c062870713b6464c24b89aa818b26f4062896d035a016c46482c90086106c20989e3064606fc2848e2c818b016c009804700860d1406283cd137a01bc38689e30646016c46480430836004c20983a102620e8c48a850f114a0b040318d86818b26f4037870d13c60c8c02d8013008e010c20d8413003a06dc1e181bd0a1e04440f5887b09ce337a037c05b0026011c021806f068a0312181c67b07b23abc63f857f08f61cb20dcc9070e4223ea0b3c6e9008614b44b288e70e1a1c744eb89d30ca21e34400881302ce22840dc83971296041418141b989da13bc0dc89a4864713b427984ef114a06e44d542f9851e238447588f110da2004409816705f2221211bc323046e1ce2191c5570ab23aaa17cc3a3003a0cec7ab82f9079a41cc33980e501790c8674584271d390c264ac81a510c503167f080c48447004c02380e90081031e11180c6860f201c4ea876d11fd0c160e18f1285ff24444b486ab11450aee02d82ba85db198c009804b008e171c2bc42238026104c11142e3874207aa142cbdf1dd2323464f8013082601a47748f4d1d1645cc75d427780ee01cc676424d9a1a01c4714419d85420a746c14099885e3a5a02dc19d00b602644c1824d1356127424d848f107a276c8c68998849b004c8c980488433257c48386ab113508465128211095612944dc4211906609dc41d40b3842220c4059882e842308440598499131908464cf84a5131105a61088169133e12c44d44211906620ec24b8830837f106c1ed841307b2120c24380db0a1d06e61ed83d901b6122a0d4c41b082605dc2874169893e12644dc40b389261234419405b81320f6420881a901661b5402d809907ba0f642dd82270086106c009801d02d20c44190867f049e1c8c024821105c607ec02f811303723fb429981bf0d720932108c3d918f2325464e8c8907f6020c10c81b918bd05a604c80b30352010c108816905090afe31b8f2882d30f640b44285831a0f741ec85bb044e004c1428957057e01241d68218857f1b5420e84130c1623f4161886484331b541ed8013082601a428988931df225d427a8ee71d5201ec6d94211831a026405982270086004c2098211050a0afc2fb85f911fa0bfc1d68218857f004c02480b30352010c1ee83d90b76026410889570daa1074009841306920afc1768f290c1623f46c68e9f00c601e403a88931c663f7c68942ed869234541b9892103f20ddc46c42bf844e0a1416382c311b223f468a81fb03f2167a108c40507b2490c1ec840d1d5d083603b8d928353067400980430092063420981a9074207ac7cb8069036e044c1d641a9833a004c021809901661b541a1804907ba0f642dd8227083a104c794860b0c4a0bb478a8f3b1a22490c02d87210e3a1a64374818d050a260447e82110bf206a440c87df223e25ec106856f057d0bb602180990826004c794819d0686012402d8721063207ac1068d1085c71514557897d0b52274a126c87710e6168c42f420d8086004c02481eb083600741e6890f036e3fb451584e70d7107ae48787e6835317e41cd40b380b602641ec80b30e3a1c8438689df138210442568986816706a404c83d9044e02cc55884110086004c1ec89870092464c92189af07ca3a0c6c8807b1d5d02ce04c83d908223e3c02d870b0e0e02641ee83d90b76010c009804903d602cc4e984ad136902ce0598969095a) (ReplayFast.packedGroup 6 0x1a0432e406f80de0074021841b1cbd01be021806f01d6464c2c4899510ce218c246886a80df01bc02280410086337442d886b108e0b240d6805b1c4e162450d406f8082007c0098413003a01bc66e885b10d6019c08981ad0892315c71482c304ee213c31b881a80df007c009801d01d6464c4ca886b00ce125443340418086107420d83dd003e0064209801d00de1f9c06581a106360c74189839f074604540d383c3007603dc14682930be6409c07481c7008208140758045048e265451540e980320f7420e81a1063a0c4c209804300de1f9c1cf80cb01ee0a4c813801d083604540748529038103de00980cb008603dc29481b5009107062c4801d08de218a07bc1a1034e0e7c1d18013082604c418d80cb00de1f9c074804307b6071c02080f70cd6313a0d3c06f003a106c0d0839f022a0e941d1841306160c64189831d0636032c3f3804307b60f641e9871904461aec2878285091609bc46a884b157a23840d38df681ef007420d811510c62254060893f11b604ec07b80591202335c7cb82c5116d068606580430026068438c83051f9a0f3a0d0c0cb0026211406580e9008606844c681c11336077438b83ce83bb0f241a383c70de2265a0e0c06f0342284c07488630196010c00987050e4e0f3c80f910502ee082c1e541a1834207040ee420b803a40ca0e0c04300de004c00e83d901d602ec0238335048e10420d0c5630085066e20d801d0d421af408a8cdc8197010c38b80ca822310cc4db40cb8572010c13f81a10cd62a5416e82d722ca032c478891704a22552065c0cb00860f1c378819b00860b7416b91650221032e02182dd05ae45940e080ca83d7010c0e1c3db0aa1070602183db0aa2068602182dd05ae4594074893f11b6094448041478b12010a037c04307b600740e081c30572051c13f806f09be08b40d08a5904623fdc8a487ff017d01be0e182b9028e09fc03781c1008603a4009898d09c2076c3678a5904623f341e8414780de010c07483db028d070e03781c1008603a41ed83d3028f1c640e1898c80df0704021806f0e2e0f4a037c22f0086070410582b904fe051c11881eb00de0f42118c41d08360f7400c8413063a0e7c1d190270311051e0a3804301d208dc11883c1074a1b3c270899a846f07ac0374231828e070402180e907b60f4438281c31335051e02183db0386010c074822f028e0f1a117c717008507ae28a81c1008603a40ed822f03d6266c28a841b0826007448c91490a1e22541cf81a309e6045c6fb893e845f1c148a541db816a076a111c31d06261aec149420b80860f6c1118f370ffe14540e0804301d2082a111c515038203a402181db041709d40f5c713144907060e0804283b719ac07641c1837a07041ed819b0422070e33584e108d1051e378819b132d03b61ed84e108e103a60768227002603a40218147030b443c0234147808603a47c2845b003a02f4099c0e7008103a60c280ed08b6010c00e81470fce284c06080e9026604f438b803b08c6089c00f81c2826703a422d801d028e03043f380430e2e04cc20c41c39f0208040ed884b04da3402074c1c3030a03b411383db00260f64025804701d23ef4243853f1371070e021871708b6051c0c28a1301da089c20d83db0026104c1ec8047036e03a4243850b0a3d051e0218717028e00740e18345037a24641e88275073e29c20e1c0ed044e14920a3c04308b6007405f81bd0e2e09d400e845b017e06f41a2804301da106c01d891907a2051c1e983a50a260b740ed80ed044e007c00983d90402012c1fc843319aa33f467387c71a05061622d80430836007438c81850382137c11681a114b205648168146830b116c021801d03863e140c280bd063601020e1c0ed044e116c009801d0182011c0218719068a070c23641db844e007c10083dd01c7038c33481b98bda15da0d0c0430e32070426f822d14b205720c2cf850e3200747fb8f25038602f20b3c4ab107e12448c989ae82230ea448840ed822203b4374803b00860f741ec85bb05be3cac0d089d302ce06140dc89df13920f7c4c085cf0c4617c402f88eb109a24442fc82bd04da344a0d0c11107ba0f642dd80ed0dd22a4c02180ed0222076c16f86e908b606840dcc5c50bda188a0d0c18d00862a5479582df06861ba400f801d079e068418d81b9040e01047b880bd1f5a08420eec0131fd906e60dc804283b7010c79582df0dd2116c00f86690cda3e2c0d08207037317c416982928343007420d82df0dd20d0c1e783a3073e045c2098013242e3ca455983d30076093c8c285cf038603ac0de822b14261bc41e5886a82cf0f741ec85bb1525044602183dd07b6059c46586810d3e068445e818d0c9a198408841a182ce232c1d280ed0dd2004c02381c32291059e07686e90086068445e8167118e1b540dc81c3095620820dcc043002600740998047068a063c2ff827b0746033c5b241338026104c0998f2882cf00ec05789ad02ce23020d0c6e900761bc446380af03b623042e5816787be22ca088c4a3118d03b60218717078d031e6088c35183a01d463a40c58026104c8058f2880df0d0c292405b859206b4715404380b6004c02583d90eaa016c009804b07b22094063805b0026011c8c989a9118e03b4062806f003e0f6c4e485a10086076410287d702ce265c117848d0ece)) (q (ReplayFast.packedGroup 6 0x1f9c0718971025225a434f812c82531a7c330906a81c71b5402080b912be06fc4ad80e3092e25a2071c04300b6253402f40b98086016c02f87e7017204a44a689b901c604b645d813c81c702e40218147124d02e6021805b00be05b402183c70e02010c059812901c602e2094c0431576016a071c04300b6017c3f3894d01c604b411040e380861a8407140b98086016c3f380410026104c3688661017224bc1ad894f1d0241ec03482ff02863d0205cc0430cc2016c09687e680b7016c02180b9025219840cd8187078d066e113804100861ba432e91131f020b82094c0b9031a016c0218a95030e04a402083c70d1a19720c3c61f046902e60c6805b0082010c00983d901722a540c288b10ba20f1c30f91c0830b06340218a9500820f741ec82db05aa3cac2dd865d07de0f1c30e861f0ae209040c288e511d6233447388f10b3a17e41728ef6830b0fbc5718433050227444e2890b0bf2061a05cc05b0082010c1ee801f07b219a4330866d0172258c458891f05b616ec46b820712ca078434d8e230c3e04a630d86ce8173010c33686610cd602e40948923094624ba094c01302520614023805b0026010c336866b003a02fc318818d008205740ad90450476411c0e54185808619ac00e866d025202fc05c81ad0cc219a402d8041003e004c2098185039a0b6c16a82071e5203dc37e83c70c3a106410e8a28830b0dc442341298172010c330866b00b604a446384a3116d04a6021866d0cc219ac16d809b01ed034e1b788d481730104021895f017204a406981a510d63a048878945124e01041ad895e8253016c0218129124e045c33586610d95045e020895f031a010c1ee83db152a27041c881170c9a051e35081a68253063402d8041008619b454a81290c3a186c1e387f90cb904a6021866d0082257c02d86cf031a2a544e0839105720f741ec86e90c2e187c38785710b2226e44d9819b1369045e4af82b907ba1a0c33f80cb136a26e41e383330c3a187c1de85710f4626cc40181a08173010402d80430026104c03480b9022e41ec10c411780861a84020895f1136104c0098069003e07240e5910f124e0dbc47082db05a23e042f8819f040a241c30f8871136502e600e841b022e02e466e818910d502e64a2804112be010c0e480b90395038e0df85891282123449f40c59c6e10cc67640b3837e162405940b9a21e0d6c493406f86a2380a02dc129078e016c037804307ba0f643878701018a082c07185bb017203dc0968589042104b60ed809a8173066402080430cda443c4ce80b9039607f47408147025a06144a789491296066e199831f034106161ae8a3b044623aa0a3c39107162552096c2c7045a23aa071c04300de004c0c2820b00860f7400f820101c601bc02d81290416051c0d9801f04020f1c02187010e1e01041ed815b037206a431986c1036a1eec0e58ef9038228340cd812c838323ac46d849111bd06e6094814703660f1c021801307b206d43948619238106d6037805b0026297402341b380b6007452d40ed87ba06e205cc0b901d903160218f6f02520f1c02183dd002606cc06285ed0ae217142e1804a818b063409483c70086004c1ec81b50d76183c30c831d018e03148e041b582520f1c0d9804111ae016c0378043003e1ca436889370c761fdc101820704a2443c47d81cb200e085482a82ac8367010446b8043003e19a433686c112c6247c103812d141a07840cdc27919f104a60208043003e1ba4057865d0d3e3d9c7c091131f22081c074896311ae247c47d81e1057a09b467c40e981d21bf407bc92f06de23aa074c8e106de249a057c0431e56010c33086e9002603a4023405b8082010c09480f70dd2063454a865d00b63f1c069405b80861ba4020818d152a19740e08f2b0336174405781b30a42016a0d9c043136606cc0da41c19e56007c7c09124836b38740ef91a1124d06ce16182c903d222aa0cdc0431e56010400981b3008d03de1e380f700860634387819b03823dbc47540f780de04a407b83c7036a315c02181dd07ba0f6c0e0820b045e235435081130c9908be0ae8043147e443c05c822d9046088e25588da84173dbc02141dd80860f1c02081c11ede235a0e0c1c118a233a435d82831c6107061318c190d7609e435140f78d0e03da0dac04300de010406981db0d0e026a0d3c35b1289066e0208969035a26e209ec211013728948c9809a8253010c33686610cd601bc00e815d017e28948c9809b022b26e424689a88137128c29f406f808601bc04d866b0cc2084204dc129008201bc06981cd18ae010c54a809b103a06fc24c88668137026c020806f01a6073462b804302260f741ed81148253026c020806f01a6073462b804307ba0f6c4358a1f022b066c326409b808201bc06981cd18ae010c20d83dd07b600741e380cb0136257c435813d01ee19343508f2b022a22f432382c9025104f64358041039a007484e813c81370f1c020806f039a034c021801d0136051c05e81b50cc219b40d3865c836b1bd462b804301ee2a542e9887f13360acc0da409b808201bc0e680d300861624415885b003a02f44ac84d3013637220dac4d31b91069e00e80c10dfa444c4cb8877125e2444269809f058637520d0c6530b3a1a2a074c04100860f1c0748fc7008503de020804301d31acc32e40cb8cfe) (ReplayFast.packedGroup 6 0x109c0e1c4291a350706658909b1a3906a60a281a8837f022409180a88373053c17489f8836b361c09d8d8c82fb05f491041b38982416a0d4ced10a6205dc26380d721761432003c57d000d069e7538f3b1cb90696017813e83430a746f6414780a243bc2218f370062400c157900b061a086c0a38046833f36248388db6833712ec22180fc832b17ac40a4193859e24220c8c027027d063e3be903e830f35cc01c8e56830b00c4734912a81db00bc07640138026283a0b6c0130bd105a6009905c82cf004c93141518026164a0a3c0130c71050e00989c2827b004c0f2413b8026314a09ac01323a504b60098f7c8253004c22041178026448208ac0131e3d0416009847281fb004c21240ad802602b207bc01303d90086009802081db0a84799400784c20a7400340e984ce40ea071d15f24fd010602080e3084e33ac01c8fa681c701042138ceb0102389a06cc09319d201ec65540418856010414484271c7d01060208817014b01ec05240d3a3ea4132020c0390081032e793825881930d440e880fc8183022481540b98026439422290f1006241d403580511e76314c0c8830f01a2183461f40b3802641d40f281070fcd027e3548358808310ac020809f014b109c713409f8fce046402f825d013e029479b90e50c8e109c6e280ab804e02aa057c02b01570bc412b40a5884e10a471c409f9e76109c70f409b85e20216091825680cf1cf4000405b84ce2d0a021c4bb0db901067748e3e807700ec74384611ba900ee22e845f1ba1000605580010149007e00f803b010201cc71b8ee91acd00ee00f8e290c6a389a00fc07100fe01f46c18ee91d09007603a8d8080330c3c80640138032007402189ad00261c44024401d8136027c02d803b078e0104057801d04561bcc0598996803b026c020805b0086006404284df0fce063400f8013003a1c0c88982a9152a1cac3368f05018202e444988fd00ce04ec49d40b980320aa402191130e06026c02d803b017202be04d80410086004c05740858136010402d803b0086004c0428997016602be33480ed1e1602ba042c09b013e016c1e386f3010a059c4cd4085813601040c6805b0032010c34f870322260aa454a91111f22021404d805b007602e61ec85690172018c91f40b98136016c2cc803a810b25cc24889748083006402d804307b210440099185031e464c04f83c7010a010405c80d90de621dc1af8375129e1b340ff40b98032016c02183d90822004c8c2818f013e0f1c06586f302cd010605c80410191032e14a88768193010c0c68a950cda0064381805b07b210440099185031e027c4218371111502e6021818d152a19b4889801900b60f642088013230a063c04f88f306e2213a020c09f00860f6400c84110b9e063454a855d0cda16e4009801f22260894154868100b646140c787e700821aac78483ab032604d2042c01900b6010c1ec8411002646140c785b90b9e166c04f818d078e010400e8997116e264c431830906661bcc164820f133608cc381911305522a54395876f112a2404336873700c603042a68084816726041ef89c8813f00640208043017219ac4ac805b007619a44b183df12ae03244b4866d123e0cb4059801307b210442e785b9230a22c44b2818f041e216c04f858e8173010402d8019019225a40218013019646148c9895b092202e2065d209008202bc4b1805b00760064021895707be02e60e189588167010402d80190192010c1ee859b016619a458240b38b3625a434d89630b562ab2057c04307ba2c1204dc1eb0031016e021871500330104021801901360f1c38789690082006404d83c70086016c35e86c312be0f741ed818d0c9a1a14082409b80820064021818d015e19744b48a950cd604f200cc05b0082010c20e841b07ba0f6c00c841301361ba406583b704fe409c05987e709ca19ac54a864d0cba1a84842813501c60a4a059c01907ba107402d80410136032c2098043076e09fc81380b300ba052c1dc86471e820d444a286f50dfa255437f894e816700641ee841d00b6010404d80cb0826010c1db827f204e1ba400f80b30172034c0ca865d0d3e3da48d740d38086007c0098f2b02a2081488791850ff102e6059801907ba107402d80410136032c2098043076e09fc81386e907b60a5c05c80e91482198437f864d14721a8406940b380320f7420e805b0082026c065841300860edc13f90270dd202cc05c80e30cba045416d80f7148242ec37e8944822b010c88980412495038e00c83dd083a016c020809b0196104c02183b9076e09fc81383db0cc21bfc3268a390d420d6c2d68116817346840ca40b380320f7420e805b0082026c065841300860edc13f90270dd2007c059855d152a14e432e40b380320f7420e805b0082026c065841300860edc13f90270dd2007c16d8f2b030a065433482068137016c02183dd07b60f1c36186bd01660634326809b09c219fc34280b901c60dc44928497125d038e43b849710cd02e6493837110d5026e1e380b90cfe1a1404d8115144902e605c80e30d0a44d2071c04300b61af4361868e817302cc02d80430d860f6c00e84e10ad902ce021805b0d7a1b0c1ee83db05ce193434283110cfe46540b4841b221e3e2202dc04300b61f9c05c82e70cda443c54a80b28173010c02d805f0be2010405c804300b6)))) (q (q (q (ReplayFast.packedGroup 6 0x8740948111008604fc028813b018a02745008587000605d414482f71e6e155c04d807704623a641088d0500b505d61448d5b00ee380a094c04302220a240ed80c4824334bc3448d34808706d4062809d027e28040888587000605d40948433027634bc65a8cdb0aae058c090915502760d641a8826711a622342f98fc121e6244c7e28043130905d6062811102ea085467f4175836a044411d809d022204fc0628a0100e2336c696826717ad031604e813f140204442c380031c92359c7108647018a0a24714822904e638dc015855703a2440414d8351228a1d7209fc111027e083414481eb02ea368a10ec2351aed08560388d7683d710bc0f5420d8f8607ae09f8111036a0a240edc20d1d0906d608880030456364a09fc11100060852062c003018a04462138111000604fc1448d65010635fa09fc111000601e4144807b1c4d0446213813f0222000c10f413f996204462138079022104ae2a483f68223000c03a8cea813b044400180ab013a367c74880771c85027605580030082044404e80831b010076055801c82230a2400180ab0222367c69380711c8504461448041013a01fc659409d80f20102001c0030fce046479e805d1faa0a2404e85870c1e044409591d1085e3b7c7098de51d2e155c0448461027d04ae6c9828b1d0a3afc75a8e07053604aa088c42701fe10a403d8d9481ff10a4743409d80061f9c08c8f3d00ba3f54055809d1cde38447698de305e20224013845f01fd0276001805d051202ac04e807b0852368204ec4291d25000e08881b503d6161c308860f1a2210cc67f8d2f1a1a34d40158557081609cc11486890b661f943af87ab013a000c1f08ccb05de116c075922c836b07ac694822e830b10b40ed411380f632e2088c0ab022202ac21684271a2d044669380c788663aba00ec01d1ffe3a4200ec01d196601ec685401d81020072055c1111e76031c22280ab0c1a0f8c01c81350062044c0da411182220f8c063860d082206120dac411057d03460188131061e0344127904c822300e4063c0ab018e3cec088861102e1031e05580c7022218440b890e50fce017c79b811904ba026c0178235046208b417880270465044606380ab0c1a17dc020808300f2044417b8fbb04a206d487287e71aae04643dc41118156010403f80790512095a063c0ab018e044410e821500ee3a5c2178e84842b39142178e368223031c0558289022104a60948cfe82230444111417580ee3a5a0b8c22504a104a66bb80711c41031e0558041010601e406384291b09031e055804100fe0a240ed40ab81563cec10a80c7026a48dc6418433184d031e06380ab1e76184411b40c7842a02ac79d8129199632d412c86111a1a0a6c30683e3018e336c1a8812301123c1c696813b20d2003458791c111ea08e415640c7842a04a40558f3b196a09643088d0d0536183487180c707c605142608f171a6a0edc0a284c102e206cc130800f2382089c8fa82cb02ea1e148ee8775069e2012094c0ab1e76085465a82590c22343414d802f21c6031c0698cdb025234b4110816b0f7a1cd4032425981563cec3088d1101563cec3e1421581563cec2ef8c37042a48dc2168427184108de2198d1081a7053c07584c1011a05c453391ef01a508560558f3b03d7184411b412b84c204ac1c292390f3102be70383e71bb102ae05780ab00ba3cf40ab40ab815e48a413d860d07c6098c141821504de083c0f58259015609d210acd191a5e085467f42839d0a09c62198d0c84c709ec05792290c1a0f8c131826f882246a2131c2830102098c1378271084e178a138c081015609c2141c42d0503109c684427b807202be30880ae84f3102468c42778512088c216825684eb10cc73241b3828a06ca138c42719b109be2138cfa84c7109c664425999b610cc70341eb9bb210cc66540af8bbe07ac7ea87e71e7a017c08c825d015d08b672d8dd30322380a09fc02705e202743b180a8815f017409f809b0da610a40578d94827f00bc116807b0852375409f80291d0d08b612c842f0459096673a8e971bca02ac70941eb846e34443e1860d1a220f8c0f580eb029e10440279057206242520f5c3e30866343465a8cff1a5e1024665855700560274114875d0eca1d7c3d987b10fca0fa41f084910b65021613982f1004e0212055c25f0155026e6bb8d4d03d6009c6bb8d831ab6026c6a64257884e32c210ec21d1b4509461389011049b020c02040af9a9e35e40578d5c847710cc65a413f9c0a04fc0d34237884e344211ace5b00ee3882119c07704ae191a118cdd300ee371a116cdd91cca009c1164111822208be695842f1a3108b675a8e651bb2310c703422b936e3462112c2770499069601381a4844732d42198d928253336c6128c2707c617540948f87029e41a468c846708ca20a458783fd0d7e0d4449c864d0aca1042110cc25184e48dc65a8d2d04a6346210ec42f1b2508661fe87c68173017405c4215805608a422280311e520a6412f86550f81084602e91bd1c51083e09c81271b7d082e6ad8f651b4a1a246d540ff8152429407f415782ae04f20ffc15903db0154046802082af1114029803122563f8c3f382ab020e055c84d8179099a008422b809483d709846c141e981d644b20f2c46721a10786232814f1fd5077e60e9237195d07760918ca883b7) (ReplayFast.packedGroup 6 0x80c19e81e12329027e23280bc80d3183c009805100a6184400185d5013e01a42fa80b903f20314064c9bf02ae031e5198d34818b000c49a861112ce23e485d89131fae0b0c48e836712d502e6001803f0026014c0288421013e01a400b8037040a011c45f80b709d1027e308809280d3004c2f780030ade1a3400b8611006e00fc500806903fa031c02880531e0a0d641a991bf161e259c321831b137e04fc0ab848510ba220c77684f511b901a607888112121004e308843d006e0354001803f1402040c2ea90272092004c04f809d061e01a204fc4bf006e035425e915912f2024a009c03f0baa10f401b80d50006040c8139049097e12f48ac85f50c1e40bc50080f10d2a027c0fc801302aa011a04fc03f1402000c2ea809f12f2183c33a84d909ae119c06e8101009702e402581270246334205cc527041e146c69640b18ff21804104408b95ae2b543758ad2808710f423e84c30a164124284800d0085012e67281391b8500fe0018f3b0006040c308804b0ade00dc05880c50c1e17bc2f6808b02b6265406480f105fa00fc1e7839f01a100fe001856f006e032407882fd0206022c4ca815b0bda17bc307818d087a03542ea80b9007e01142c28455021100fe0bc81c5007e14d2064c003020615bc04585ed0bde183c01b83d3019a493406480b98006080400b80b8819b00dc02380c9848a0332062c579006e172402340bf986e13442198566816300dc001804b017e02c409981fd008d02c605f843d006e0354001804b0ade184408185d50c1e17bc2f688ed07a603ac088881101e23fb44f68f9703e23e2c1e78fad0c160e7c2df80c50a3e1f44058802102e2036415e82fa817f00dc001804b0c2202fc0fe81f7008e20440a18053012502fe01b8003009615bc08180c901ee17b4045815901d602e400a80bf1e6a0d6406340f783f607d440881fe819300dc001804b0ade18442f7832b019203360348092819303ac4f6408b887a00dc06a8055104e022a05cd0a9013e031a045c0550171012e00185d5011600dc025815d02b603c406680c9232a17d2064c60f000600dc045804b02ba03c434a846b0c22056c06680550baa082410390a9022a13240838535020a072c1e7831b2279012e0018611006e03dc001804b0c2200dc10482450191042606890bb161e0e7c0c08189109104160228ef904d1012e01b80030c22012c07bc1db019301a409e404b811603344ca85f1000600dc307804b00d701ac428887902fe3ddc1b3885480d742a407b8457013e025406e831b05b101a621e8069026201aa025c08b019a26542f880030c2200dc30781d9008e012c10280171e5a0414854809f01ba0f4c1a29217036e084c0ba80c902f503362f8818d087a00dc06a80030c1e022c0818055019a42a483e810908d61fc433a4109887a00dc06a804708d63cb40e640cd800600dc0ed85d503f207cc00990a9008e05440aa80cd021a042408a919d01e5041601b843d0c0604141fb41db848a0cfc02341d7803239e2084c0550baa004c0849048839b01540c681030baa19d483e9048836b1154010418983120ddc55a86f3157106265408a7f0dd629f20bdc17b14c6085c28f83ed0a19060609f817f01ee280a0bfc87910a20dcc42c417b9d9e10bc77a410f806e011c0f781f9021e00820bcc1c71586073205ad02312fe2c7a01fc353030205ec05a83250c9a11f401f4175945e2aa45538aab0b7a13c452b417196b62cd41b38b3e827f09844df408b8006022c2ea8611027e044409e4157937e01ec0408cbe829b1c7c064c80f0efe2ad205ac4c52421010e21e86030085022e05a808b0c2203243fe809281ab1a148e240c980060bd401b806b0125022e04580b58c2200dc21e81310125022e2ea8611000604fc01b818d0116056402a808d03da203406480b5029a492407b91f501aa3cd4335835502fe06220a6c0030baa184409f808b02b2015460b9048827f10f48e78a3480d7063421e83eb00d6181489d413d8f863442094c29b0c5904466309236820304045c88bbe820304041b98367173d04065c98361172d03665ba8b8906ce2dc2049c17101b2024c041844a8117040411c824524be18f401b808a82034804102801b03a602ec8f790b281bb27d45308a6506c2297a045c08b08fe039c8d980dc81ab472c06e40d186f6293c4348a3c818f031c59b824317320d8c5d040c9a29a456c7f840c7876641dc59b40c583021b8428640b9a0fa42a2059c351051a2c3c56f409b8202019600280648087141c1fb40038156000c01c8043013602cc05c87e700be04f40ab825d0c1a031473a842f1cc9031622290f122560aac01c829920ea057c0a6811900ae13440188053018e473c86d80c503760eb4127834b09f6300c0eb802101aa1f42063c0c91c2103160188039088a01ac068809c8137031404d8002818b010c0558d27008602ac063409b80a6161c01884451fca026c79440438006010c21380390172055c79e8041010600e405c80fe813b1a4c034409ba15206ec0624043885a109c021800301060272021c00300a6026c84d813b008633aa04dc09b0006109c2148ceb0b0e00c422280531fca3ca40bc8d1b215212f424280c59806448c1fb409d8072342204dc0030156109c01c8d1701023a0a03fc07f1a11010e2178cee8007000c08880430512)) (q (ReplayFast.packedGroup 6 0x2c01f8e85006a3424021c05d01fd00fe213800b006a0264686403580ae08da005c09500ba002c01a8049240a00fc68c8c211a2e010c2008081240a017468b8061038200c423c909b008a122461080431a4603c404580b101363492045c6190599020669180071a3d00fe04080350016012464180431d7a4814757909b1d6e00c401f8479008a12240788095011602c475f809b813e0edc36b8bd481170174063403f8102002c02492050062470411c909b006a320c75b8eaf1d72010c75e8411007e0312024c111006b109c01a8ee90006002c902909b0866025402e8d2d1a4e34cc0249235008a043c30c83f901be332c69a846108f20a7481f851b096a1fb2024c09500ba00d47748003086634cc024800a806b109c01a8433012a017465a829b0016417c69381151a66022c30c8d3507fa026c69681a919b609ac3bb877b0eea1c9439987eb07d22fd47a1847502be1b54298850c8137094c797903e8117025402e843300970374698403588660254005818d021a14cc02e8cb50536309c0818037086234c400186c51a663f4466d835104d61de43bd87750e9a1ccc3f58f430daa00d469684bb087643fc28781b1009500d60b5809a8017025402e818d001600dc01a808b1532346467d80bb07d6039421f8d1f244e04c4114842b19b202cc39c80032015022e01a800b012a017404583eb087e1ff414c922702be0a34040826d1cca0a2c70380af024e053c3e5408b822200d6005809508660174045842719fe32d40e8825f086234c40018d33207619243bb857b0ec23c64697840f0c3245ac21d8034811700dc0c6909b1dd20fac072843f0ffa000c8c4810d13b214cc36283f7090a06ec22784e28017025402e80cd001602fc68c8cfb00f6070408a8d23053a022c36b8d25018f186450840bf8102025402e800b17e6426c0668eb7018e000c30c8ebd1d7e1b5c05f40c7812a0174508400b819a025402e84330016426c77480030c32109c01accff1a5a34cc05c8d348017109c21980cd012a017465a8cff1a4e0a6c01784311a62000c30c80c700160edc01a40cd812a0174066811319f6345c68f80691a4604560018a108227033404a805d17e602047578eb90226399403480031d79033604a805d0866045484d8ee90006109c0664115884e040e2048cb51a4e34bc21881031a62000c69940cd9a5a346467f8d331a4e09e4697855704520332089c0951dd2037439c4111812a02ee02e8bf2809f013c81e8fc8806b0174075814f011e46140078035006602ec84a830b06760ad44fc87a916f9040e14f9050812b025403581110206044c7338f3b03cd044e088806b1faa040c7048f3d010a376a062c031230a10440624111884e0252081c429012b01ac08180031faa3cec3f38f3d02320252087c03101d6461205cc6d70171043631580030c51012684d8d2d1a5e00c490284112382349c0248239007d02c634080430161042679690850c02202c85b4107a41a3a1206cc0d913cd00461f880110369040e08181059dc210c475a4103885e092206cc45f08ba3762037cc551a61009672d8e031ba601bc0124095812a040c75a8e131bca39d406c802908c241c40448c148207041421781031c0d04162178dd8820702248574095812a3af207bc2811a190396018840f239e162a041c08300f6359206ec05d18a9036673a82f11bc90346167890e819b16c425b40c9825e2792062c031009102fe73280b9853a022a05ac7f3207d02c637391bb02f902ae80a8382813f0b3c1e7409980ba026204ac42f1dc5022e0459070810f0a840c780e88017332c68c802b000634cc0e88267032240ec66d87770366021c005408b8efa17f2035cd290f86061468c40038c1a000a034c25f0c95018e40580b0808b00c48304043826a48da01fc5f70b2d00760c685e68027099c09240038bbe02ac00982b7000500560208e428007000c79d8611002602ac00a801d184631c40408c92803b10446fe40158c220074009c5870156177c05f85d5087a004c01b80d5007e011435f86c70006040c32684bb0276005486184db0085012e5aa8046808b00fc009813b00a618440288093007e000c009803701e2183c83485310006184409d805100a624d41e7895d0191004e01f8a010bbe1844009831706260c5461b827f026a209c64c8c4b187211640cb82ad110d004e308843d006e0354001803f0206175400980450d8e1b1435f90270c9a0f4c00a80170bda17c41038f7101ca053c04f404580261844022860f07a501163078003087a00dc06a8111007e017400986111402175402290a905f63ddc0788793079e485c18d83a50c16012c1098fad008e13a4662845b0c8207e4474806b00c604a41054063810201ec0ee8be2809700dc07883cf07460e9417d843d01aa044402e84e7037a012468883ed112e10cc0898d2c808b004c308843d006e0354001803f0206175425f84bd205e45642fa8793008a084c26b9131008d0116001803f1402004c081843d006e035481784bf097a45643c9861101e20f3c18d8069090a0fc41d1921722321774088805d09d6071c3398467008a03240a6804b011602d406c8063058215340ef4069897a053c0de84d9012a043c33a40138c22004c0298051012610f401b80d5007e01a4363800302061afc3268013002e00542f685f1040e) (ReplayFast.packedGroup 6 0x4ce00b8de48257005c6654129802e371a093c0171ba5048e00b8ebc822b005c7754113802e3b8a088c0171c51043e00b8e44820f005c7034105802e36fa081c0171ab503fe00b8e1481f7005c70b40ed802e37fa072c0171c25037600b8e0281b7005c76c40d7802e349a06ac0171cc9034600b8e76819b005c72d40c5802e388205fc0171b9d02ee00b8cfe816b005c73e40b1802e309a057c0171a9902b600b8da8814f005c6d240a3802e35da050c0171b45021600b8cb480ff005c6d3404b802e360a019c01700ba03340254005802e0014019807f1a563cf4722407f802e3cdc03f8ced010a32d204cc0371959021600b8f371a3202140a7861d024234d461385f701d601440dc8037208a0ba402381c51a5a1a5416a8db50dae0a845c74085802e3cdc8ea4005802e001415c80ad00fe01746e38e3721ca191c2188e4b1e76021471040058066001400b8e971a5601e614480170209007602a84c1003a3f42002c017000a01747148dc71ace39243ea8e2100f2392c063809880f3005c3ea8e2100b7155402d4069802e041a002c017007632d46978ced1a1a332c13f85f7006e3464205802908c20a8403c8d2d000a01a466d84c11e2e34d409086d70a36028405183e10a9e155c67f8241050e3c048408fc8814702d43d840a189823c5c7ce91090dce25846064069802e00a4044816b23fa1d2c39e87ad07c2153c2ab8cff04820a1c780820901be029a002c017023205140348cdb000a3ecc3a5873d037e028c17880df1e0233fa03cc017184e346401b8d2f196a332c21d84bb0a62022c66d8123018e33fc12082871e02187403781090fde0484414887502da0822037c241050e3c040de81b101423c2417083af1fd101a600b8119028a336c044816b20a63eca01dc01700dd00ce019803b015a0ae479b807e8067005c0198e45006600ec00b8f3d1a5500ce019803a80a3053c0284033802e3cdc2fb8ced1a1a34bc693857d002e104479b8d2f1a4e10140a78c2703d206e40758fed1e62023c696803324e100ee01d807900d202b600b82b900163912034c0b1015e02b402e80171e7601a471040b1857201fa057c05d002902b615c805d05ed01fe00b800b19d900ee00b8079015e01fc769807f1db6177c05282891b0a3754752803b034e366401480ac80ff005c03f80b11d22429c00a40b1802e349c03fc0b1051201fa058c0171a5e005c2be840901da32d2057c079015e346c1448e86815f01e403d80171d0a026600b90a71c6d01e600b80791da6005c03c8edf013201e42fb857d015d02b63da8557015902be00b846b1db63b8420880d90aa62f648b48bda80f301e404c40ad8f560f8203cc01724863ebc8ec801700ba01e2052c0171a55026604c80a48153005c75a40a59d823654758809f880a1f1204cc0171a32017471b4095802e3afa041c0171d5d01fe00b800b1c5101ee00b8d1880f3359c3e28e4880eb005c69787c51969018e144800a8047059c05680d72105005e0588427004603fc0118063002e01fc79d80be802f005c0c3807f1e6e439404a4063815e008e213802280a30ba47a44041829e03ac01c8f49038e0efc0cb40238072005c05f8289085a32c200bc075004602fc79d80bf002e000c04f401780f201d421484270046010401b80bf1e7601ec6758d091a3632b407880171a3a146430e8d25199202fc01182870482424400d81b319b2178c01f4017817e008c1438241006e03c46568f3b20be347c29884bb0876424430e808b002e018c6928cd901fa149c34483510d4e2ef2020c023017e3cec030804101520904143861b248210447fd909e804701e403a802300a202940118051017e0a242138cea80a302fc00582890006027c21380bf00160a2468e8cfb010e282a011c0bf0006031401b843b0046103c1f980d100a2020c04c84291ca5026605f8289017615ec21486491c550146062802301a210ec01b840f140a120406a80bf0bbe30dc25d80db00a203f404c8f5281b7031421d80370046103c1f9857b01a202fc0018ce719ea0a8413387f481a302fc066c61b0015020e2148cee804703140118061084e02fc67582890105008e05f800b051201ac05f800b051200dc21d80d50372022c2138022818f155c02d4023817e000c6918cfb1a3e33240118cd904ce0a843fa81d105e2016c91c85a1099503160628040801f03ac0dc814f10220c440079094818b109c00580bf0512018467d8a090386002c05f8289184206e4664808b0322336205fc427059902ee03d8e1c8107020c71340b3a1ca191a041c2b90016020a058c2b900160932057c00b008102a600580928143074c8d8924d22b9027e2138d22813b00c487b844303163ca480584f7055d016e02d80e881371d0c02dc9c700b502660a98195220d00f601e843f0ffa027406d812b02d1025670081731ba1022e0a2853102ee131c414916503910206044802705e2048c7d9874b0e7a02a425480a080cf0bc44f8404982ee4772022c0670eed010e018819301a2011a01acda91aee155c114887c804b110c018805321ba43bc80187e721d60abc8058df5043602b2005c00b004a3a14021800b004a3a142168d08804b00d400580451faa3cec79e87e70232109c0124045884e002c1384035806a3ba40058e8508563a2a01fc16b011213e43a880fa806b))) (q (q (ReplayFast.packedGroup 6 0x140b6400d802a004c006807902e100567db800d8026003400a80050faa3cdc872805f04ba02d409d812501f50076038800503150036009800d002a1f5479b90e5086205d400e80370b0e47aa01bc74701fe03b42ac8074803b00742058064803b1d1c07f80ed248e01d200acfaf001b004c0068f37002600343ea87e721ca017c08c825d02860354083818f03a2058c04480ca80270074152400d80e201ea002c005001a004c0308037002a01cc088403780260014019c42f02a1004e03b8037007a00340308071006605ac79d8012806f10bc01b403d80ee00341908431006f00340224035861603ca006c00d00e2003400280908037117c0a1400d806a1f54006842f006a003403080130512006a01ac00d00c210bc019401d885e006e2188168801b003400d80610faa00ca006c00d003700f403d400d80c2004c0544005803610dc005801b099e0124006819900c2007422e8289000a056c28b861b0c3a0484084853517ee00d4235401d80920a2403d401b8332018400a843300a20664030801500ae0014024800d0bee02a42a1800b0082090430d81430c3a025428d801d006e03c40058241050e18740a190910272006c0d9803e803b04fc030844701361044027801c80a300340ab4049942201840cc8057002a10bc03081991422015c01d8014808304fc0698051013230bc78881070a2a020c1fc8d44801b01040308199001a015c217801480830664030800d0016015c00a803d851200ee21a8738805b014c01e402585120092006c00d00e6003401684330016186c052402d801a10dc0068005086600b201acc2f001500b613f800b02aa04fc0548c2f005a10ec01b803508721ce4143806f0c3a042404a8829031e1a247a0826d168100d6024817721763fa2016c155013e020a007c4cf00d500160068437000a003421980a8801b00cc217807a800b00340a884cf08660012006c00b001a020426780050c3600ec0a7824b01d62044219802d027e0ba401a81c4801b133c00280910102002c2678005057209fc0a780eb2316022c00780a70bee00344fd80371022053c075918b010e17dc02c814123ee010404786890dae0b7c16d81c51b6a021202cc0371022053c075918b010e17dc05986890dae0b7c16d8f49038a136c6da884900b22ada059c14f01d6462c047c433012900360a780eb2316021c0478411088e120c7f69057095e003405e84d701fa107c219813e814f10cc0ab400f93f20b7c007408b8bee1882043c7f912c2030a042c861156d00d60af8ae3006902060428081099e00140538091028a130478b8433012a022c0438156814f133c0028433014b10e439c403f82ae025401f81068137055c083808308f20a9a042c081099e0214002409188660542042c1970866050c083827d031e1f3481d4081899e001401dc43301a9005e0a58199002e00ec09782f1076a0204530403b8296005c0644013802a004c0194017860219b433991e68027005c009804500ee00ea040c0911cf100ee0668f370076049a022c07702e1004e14492571e6e4394009817d02ea05ec0d280fe802710c406a81430026041a00bc017008a01a60a684311e7601fa022c7d500ee05c403490ab0296054c02240799e6e4394022c1270e8e037200bc04500f217dc00b8e231b2e439479b8d5f1aa2042c3a0877b033d005e2fb804b01460534139801680f301140cc82f700ee03340b88557081601d479b812680eb00ac070812f05e211841f08f4500010116144804521ca3cdc053807f020602bc05185550135019e070806680b72b1c1b38ac4808b3cdc022805b00cb10c40bf405b886205f40638174808b05540a180d500b61ce2019c033014900ee0708044806700540cc8093002a00cc30d803a808b118409782f1008a03a2019c199012600cc0428075007600dc03d852f01623c0406f807901ce03bc150861d030214ac04083b900c902060f68f7b2192074c8b84065833206140c6816306a206bc3ac87570e921cbc03280f880f304ac0148461006e3c0406f8287048227f420585f7025e0a8400483e10a9e46c430e8209047e15cc0c081210212076c8ca80b70e7614ac8b68bfd16361efc0b74009825e11843d887af0ef61cfc7fe8001001209541b1825a80eb035c4fe807b081601d2019c0bb00f6021401589fd0aae102c0cc80c701d204ac3bb87790f5a1d341f0845b221a06140c681631fdd00560028015021e01e4005402f886202a200ac0a5000b00140198187002a3cdc017881b0252038c82f8159018a020405940e3806e103c21d90ed140900be92b840f1036044414f85f7006e3cdc2c68fd91ea604a406280e3047a0c6c17882b516d900560c3881b002a00bc0bc90e51e6e3cec0c8417982f210c40a841918252191c0c880c4806700cc002403583a21cc200bc0170069036600b80d8832f005c1074121802e04820cac0170339064e00b9012831f005c145418d802e405a0c5c0171a65062600b8e4c830f005c6764185802e336a0c0c0171a6905fe00b8eee82fb005c73d417b802e3b5a0bcc0171c9505d600b8de882e3005c742416d802e3a7a0b5c0171d2d05a600b8ee082cf005c76e415b802e34b20acc0171c8d055e00b8eb682ab005c75c4151802e38da0a6c0171b25050e00b8dd8827f005c641413d802e379a09dc0171bd5) (ReplayFast.packedGroup 6 0x9c21980b0804f06640078005012e000c00f8019002a04d401881e5004a10cc0c5815b23c2061401381ed011a3dec8f78182803f006400a803901ee066400f402b9dd20012011c015006200e4066826100463cdc87280bf01da064c02f835101120a3c00180b5053a4784815874f01a1008e00a80390065006e0cc8015000a01147744019802a06640ea8004801b09b413080f6800306640068049002a000c000400d83b2066400a800f0072003479b90e50fce1374270805f008600640a38003051d00660ec800f14aa00540cc8019020206b40d5801b00460bc44f99117019e42fa011c51d0279006e08081a3035a016c566401986a64664910400d802a014c0188039001e07640cc8267001a119c2328005025a3ba400d83b5004602c42ec802502b6006408c818d003a3dec21f90d701ae11e401b828d1689006600a8199001e0014774803908ca119c0188053025a02c42ec802502b61474015843f01fa007426c84d7030a29ec0b2801902c22862015c0150332003c0028ee908ca119c0188053025a02c42ec802502b600e404b80d7125211e410c8027051a2912012c0530335008e0cc800500fa006e00a8039003500360ec800f14aa005401c8199051a003400fc433000900067748000801b099c0cc812b01ee0bc403383b503ae2cca002c00d0092000406a801f00f600340918151000a1f540258170803f00140a8803900fa05c2006c00101aa003401d807a801b001401c8003003d00060028001007205c2000c001028600b40068f37015100360168023099e05440028435001a1ce40918025007d008e000814321ea00b2000c151001e116c07082f1025e09cc1da80010e821dec3cf8383070e01f403d80230d6e02a4872818e804700348388122800b00140a6400f802a00e400b80031dd205c40078022804f04ac0a481848047002c0164017802a00e400b8171001e006e21980f6802f005c00a80390016024403e8017801e005403d8ee9031600e400581870092005c4fe810d053a440c0ad802b2206056c28e86c50816130488684e90256046401480e108c2002413083b5005e0f843c287bf09720b2a00bc015001e01ec7748619002a00e400780230176062c14e807b0016061c024801704c2006c886812b07a6038423089f716f649ac8c48035055d006e0078185002a00e40058187030214ac00b829d00f600c4023812b004e042c07087410e7a1fcc3ad903f003606ba023c00f030a005401c800b030e005c03d8ee90ad6091c058803100a606340d091e105de056c8ad91432282110c794813101de045a011c049002a003c03d8ee903160a7405880390016061c297803100a6074412f90710eee1dcc39e87610f063c644fe804702b6110c25d910301fa005c2eb82cb044e46b46a18f2902620614157810b061a086c0958f5d004637d2023c00f04be074403d90710eee1d8478c89fd002a3ba405c8619030100ae8f08184801f0014027800f009a013c01580b5002a00e4066800b018a439402b80ed23c20342015c015007200ac0288f3721ca049c0b980dc80570014027800f002a00e4005804f005606241da87e70232017c12e8f3721ca015c09d80fb022a0bc41a880ab237900ae00a8055009e00e400581d120e21ddc39e876100a23cdc8728057005604a408291e1027900ae01580150fce046402f825d00620bc40f18227008e037c230800080af00e40a34055809e013400a8039001605440b880d50246410c02887e71e6e439408c8143020e0bc41da81a080a30014007804f809a005401c800323f5013600a803903aa05c400581510076048c024804b9e6e439404e803e8077005401c81d502e23cec39c826522560a6483a815f0016054401d80a921ca3cdc0838193031e03040a1403b802a075479d803a806700cc0664027804e061408d812a804f04e408e8104802f03dc1dd8180802b01340058093000a013400580150142013c0138103000a028c40d804b1e6e02bc0708016804f0014026800b10360054050804f000a047c02580a304e60ed407a835100a202bc070802705e202248f4838280a300140a99107051e000c05682b1032a294c7b08a50809f00140344015800a0052026c005009a01fc0028276809b0014218814c809300140074045800a000c0074041a4d60aba01ec5d70a8e3bec935804c802b10bc0a6400f801e053421780a0801f00e4005800f007a01b4087816b015211ac77480d9004a017c3f38537002a010c1da8bd2807b01b40b5803d021e044c01290f502ce4784072400f8016003a016c02d02a100ce03e80ba805b01f403d401b82be43dc0ad400f801e3ba401d400f801e10bc0b8400f886e00cc29183b5001e00b402f80250fce010c29b846b17a6036400d402d876a04dc0ae812b08be038423589e903ae29e2007c033001e009479d90f5005a010408a80fb01b648ec3a891bc808343d4217803f82ae4784083403d9dd202a2017c73b0eea3482006c0030e7100160178005024600340178005085e044a006c00d005e00140918433031500be001802f007a05a42178738805f00f421a802e807b2844006c05d000a00340c4800d000605e200ec055098203f2009c433030d0036006801d051200f403b8012803b007401ec003001b01dc0064037898202345339034802b147429181668027)) (q (ReplayFast.packedGroup 3 0x112003c039002900060008199002a006c0158023003200540188199004e001c1fc800500123c2c1fc8003002a014c0188409087e004463d803d00390026011807d003d001e0048199000e0012004c019002a00e40064007804e0064007845b086604ac014812f0006062c00f83b5002a066414e8007082e038401780090f0a1fac1f0802113fa00c401c81311e52010483040218bf616841654007804e006400784330006062c00f801500a600c4012815b23c2061400e843f01ae00b478e81cf00421144019800713f900ce2b5824714620812016c00303160a743ba87eb23b627fc30c903f0301009e00c8199000a) (ReplayFast.packedGroup 2 0xb00060024003800108660012005c00b000900060008186800b001c0024003800e0004002800b0006012479b801280173ba400a4007800e002a004cf3b0012000c000800d00c6001432380c500521d0c17887770e7a06fc22d8016801b0004094814300ba10bc0994009a1ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28548 : (runProg 6 (evenMask 217) (s28548,get4 s28548 0) p28548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h44 h66 h68 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28548 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z930 u66 66),Z5020,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u44 Z1823 44),Z5816,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2834 120),(R Z7333 u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4192,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨Z2214,(R (R Z6538 u98 98) u104 104),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7561,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4388,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1358 u94 94),Z5354,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2418,Z6953,Z2418,Z2418⟩,(R u120 Z3292 120)⟩,⟨⟨Z760,Z4580,Z760,Z760⟩,⟨(R u30 Z1520 30),Z5550,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2616,Z7109,Z2616,Z2616⟩,Z3539⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4060,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z980 91),Z5073,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),(R Z6064 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7403 u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z480,Z4236,Z480,Z480⟩,⟨(R u21 Z1164 21),Z5171,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2234 44),(R Z6622 u104 104),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z3138 121),(R Z7666 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z676,Z4432,Z676,Z676⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2447 44),(R Z6998 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u8 Z785 8),Z4626,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1584 91),Z5661,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2651,Z7139,Z2651,Z2651⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4122,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z1027 68),Z5092,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1998 101),Z6186,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),(R Z7452 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z510 u66 66),Z4292,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u8 Z1207 8),Z5216,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2311 101),Z6901,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3195,(R Z7755 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z698,Z4484,Z698,Z698⟩,⟨(R u91 Z1424 91),Z5451,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2490 57),Z7031,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3418⟩,⟨⟨Z819,Z4672,Z819,Z819⟩,⟨Z1641,Z5692,Z1641,Z1641⟩,⟨(R u120 Z2684 120),Z7182,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3727⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5116,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u44 Z2132 44),Z6338,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u121 Z2973 121),Z7509,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4344,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1248 u72 72),Z5316,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2374,Z6928,Z2374,Z2374⟩,⟨Z3257,(R Z7805 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z725,Z4530,Z725,Z725⟩,⟨(R u30 Z1504 30),Z5496,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2567,Z7067,Z2567,Z2567⟩,Z3491⟩,⟨⟨Z901,Z4730,Z901,Z901⟩,⟨(R Z1736 u33 33),Z5763,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2771,(R Z7254 u98 98),Z2771,Z2771⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z935 u66 66),Z5029,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1830,Z5845,Z1830,Z1830⟩,⟨(R u120 Z2841 120),(R Z7356 u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4200,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1137,Z5152,Z1137,Z1137⟩,⟨(R Z2221 u108 108),(R Z6556 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u44 Z3069 44),(R Z7648 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z651,Z4398,Z651,Z651⟩,⟨(R u91 Z1378 91),Z5360,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,(R Z6972 u98 98),Z2429,Z2429⟩,Z3297⟩,⟨⟨Z768,Z4592,Z768,Z768⟩,⟨Z1553,Z5570,Z1553,Z1553⟩,⟨Z2627,Z7114,Z2627,Z2627⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z5077,Z1002,Z1002⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6080,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7426 u104 104),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z484,Z4256,Z484,Z484⟩,⟨Z1184,Z5176,Z1184,Z1184⟩,⟨(R u44 Z2238 44),Z6885,(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u121 Z3150 121),Z7678,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,Z4446,Z680,Z680⟩,⟨(R u27 Z1396 27),Z5417,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2453 44),Z7005,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3337⟩,⟨⟨(R u8 Z794 8),Z4640,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1591 91),Z5673,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2661,(R Z7150 u104 104),Z2661,Z2661⟩,Z3632⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4130,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u68 Z1032 68),Z5096,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u8 Z2029 8),(R Z6254 u98 98),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2943 121),(R Z7464 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1218 8),Z5249,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2320 101),(R Z6907 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3205,(R Z7762 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z704,Z4492,Z704,Z704⟩,⟨(R u91 Z1428 91),Z5462,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),Z7041,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨(R Z827 u72 72),Z4684,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1651,Z5697,Z1651,Z1651⟩,⟨Z2688,Z7196,Z2688,Z2688⟩,Z3754⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4162,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1101 21),Z5128,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6364 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),(R Z7527 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4358,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5324,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2380 u102 102),Z6934,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3264,(R Z7809 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z737,Z4544,Z737,Z737⟩,⟨(R u30 Z1508 30),Z5507,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2578,Z7076,Z2578,Z2578⟩,Z3509⟩,⟨⟨Z908,Z4912,Z908,Z908⟩,⟨(R (R Z1787 u33 33) u39 39),Z5773,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2784,(R Z7269 u104 104),Z2784,Z2784⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z5058,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6032,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u120 Z2889 120),(R Z7362 u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4212,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1144 u85 85),Z5158,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2226 44),(R Z6570 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3101 u108 108),(R Z7652 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z666,Z4412,Z666,Z666⟩,⟨(R u91 Z1382 91),Z5367,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,Z6979,Z2433,Z2433⟩,Z3302⟩,⟨⟨Z773,Z4600,Z773,Z773⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,(R Z7128 u98 98),Z2641,Z2641⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4092,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1013 u4 4),Z5082,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u38 (R u37 Z1911 37) 38),Z6121,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u121 Z2930 121),Z7431,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z492,Z4272,Z492,Z492⟩,⟨(R Z1197 u85 85),Z5181,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2242 44),(R Z6891 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3172,(R Z7735 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z684,Z4464,Z684,Z684⟩,⟨(R u27 Z1400 27),Z5431,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,(R Z7013 u104 104),Z2465,Z2465⟩,Z3384⟩,⟨⟨Z804,Z4650,Z804,Z804⟩,⟨(R u91 Z1598 91),Z5678,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2670 u56 56),Z7162,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4138,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),Z5103,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2100 121),Z6304,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z7475,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4320,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u120 Z1231 120),Z5283,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2341,Z6916,Z2341,Z2341⟩,⟨(R Z3209 u94 94),(R Z7766 u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z712,Z4506,Z712,Z712⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5470,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2547,Z7049,Z2547,Z2547⟩,Z3449⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4692,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1655 u94 94),Z5716,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2693,(R Z7228 u98 98),Z2693,Z2693⟩,Z3763⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4170,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1105 21),Z5132,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2168 u98 98),Z6460,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2981 121),Z7535,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z608 68),Z4368,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u30 Z1324 30),Z5337,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2389,Z6942,Z2389,Z2389⟩,⟨Z3270,(R Z7816 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z751,Z4552,Z751,Z751⟩,⟨(R u30 Z1512 30),Z5514,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2588 u98 98),Z7083,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3515⟩,⟨⟨Z913,Z4953,Z913,Z913⟩,⟨Z1813,Z5788,Z1813,Z1813⟩,⟨(R u120 Z2794 120),(R Z7297 u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1897 101),Z6044,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2896 120),(R Z7376 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z471,Z4226,Z471,Z471⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R u44 Z2230 44),(R Z6610 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),(R Z7662 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨(R u91 Z1387 91),Z5381,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2440 44),(R (R Z6993 u98 98) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3306⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨(R u27 Z1570 27),Z5606,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,(R Z7134 u98 98),Z2646,Z2646⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u68 Z1018 68),Z5088,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6138 u104 104),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2934 121),(R Z7447 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z504,Z4284,Z504,Z504⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨(R u44 Z2249 44),Z6896,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3179,(R (R Z7744 u98 98) u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u30 Z688 30),Z4474,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1404 27),Z5443,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2484 u108 108),Z7023,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3412⟩,⟨⟨Z810,Z4664,Z810,Z810⟩,⟨(R u30 Z1622 30),Z5687,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u120 Z2679 120),Z7171,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4146,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5109,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z2112,(R Z6320 u104 104),Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z7503,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4332,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,Z5310,Z1238,Z1238⟩,⟨Z2362,(R Z6922 u98 98),Z2362,Z2362⟩,⟨Z3233,(R Z7774 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z721 u94 94),Z4520,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5488,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2560,(R Z7058 u98 98),Z2560,Z2560⟩,Z3470⟩,⟨⟨Z883,Z4722,Z883,Z883⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5755,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2734 101),(R (R Z7249 u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3783⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4182,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u30 Z1110 30),Z5139,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u44 Z2175 44),Z6480,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7542 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4378,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1354 u94 94),Z5349,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6947,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3277⟩,⟨⟨Z755,Z4566,Z755,Z755⟩,⟨(R u30 Z1516 30),Z5530,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2593 u98 98),Z7089,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3522⟩,⟨⟨Z920,Z5010,Z920,Z920⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨Z2824,Z7303,Z2824,Z2824⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z932 u66 66),Z5021,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1824,Z5820,Z1824,Z1824⟩,⟨(R u120 Z2837 120),(R Z7335 u104 104),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u8 Z373 8),Z4194,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u30 Z1115 30),Z5148,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2217 u108 108),(R (R Z6540 u98 98) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7643 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z645,Z4390,Z645,Z645⟩,⟨(R u27 Z1364 27),Z5356,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2420,Z6954,Z2420,Z2420⟩,Z3293⟩,⟨⟨Z761,Z4584,Z761,Z761⟩,⟨(R u30 Z1521 30),Z5552,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2618,(R Z7110 u104 104),Z2618,Z2618⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z982 91),Z5074,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),Z6068,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2907 120),Z7407,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z481,Z4244,Z481,Z481⟩,⟨Z1173,Z5172,Z1173,Z1173⟩,⟨(R u44 Z2235 44),(R Z6626 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3143 121),Z7673,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4436,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1392 91),Z5402,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2448 44),(R Z6999 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3313⟩,⟨⟨(R u8 Z786 8),Z4628,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1585 91),Z5667,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2655,(R Z7146 u104 104),Z2655,Z2655⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4124,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1028,Z5093,Z1028,Z1028⟩,⟨(R u101 Z1999 101),(R Z6194 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),(R Z7453 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4296,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u8 Z1209 8),Z5221,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2313 101),Z6902,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,(R Z7756 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z699,Z4486,Z699,Z699⟩,⟨(R u91 Z1425 91),Z5452,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z7034,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩,⟨⟨Z822,Z4674,Z822,Z822⟩,⟨Z1642,Z5693,Z1642,Z1642⟩,⟨(R u120 Z2685 120),Z7187,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4156,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1098 21),Z5120,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2135,Z6353,Z2135,Z2135⟩,⟨(R u121 Z2974 121),(R Z7522 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4346,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5317,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2376 u102 102),Z6929,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3259,(R Z7806 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z726,Z4532,Z726,Z726⟩,⟨(R u30 Z1505 30),Z5498,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2568,Z7070,Z2568,Z2568⟩,Z3493⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨(R (R Z2775 u53 53) u56 56),(R Z7257 u104 104),(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3866,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z936,Z5033,Z936,Z936⟩,⟨(R u44 Z1832 44),Z5850,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2858,(R Z7357 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z434 65),Z4204,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,Z5154,Z1140,Z1140⟩,⟨Z2222,(R Z6558 u98 98),Z2222,Z2222⟩,⟨Z3074,(R Z7649 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z656,Z4400,Z656,Z656⟩,⟨(R u91 Z1379 91),Z5361,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,Z6973,Z2430,Z2430⟩,(R u120 Z3298 120)⟩,⟨⟨Z770,Z4594,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5574,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2630,Z7115,Z2630,Z2630⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1010 u4 4),Z5078,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6084,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u120 (R Z2911 u104 104) 120),Z7428,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z485,Z4260,Z485,Z485⟩,⟨Z1193,Z5177,Z1193,Z1193⟩,⟨(R u44 Z2239 44),Z6886,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3155,Z7682,Z3155,Z3155⟩⟩,⟨⟨(R u30 Z681 30),Z4448,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1397 27),Z5422,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2454 44),(R Z7010 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3339⟩,⟨⟨(R u8 Z795 8),Z4644,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1592 91),Z5674,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,(R Z7151 u104 104),Z2662,Z2662⟩,Z3633⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4132,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u68 Z1034 68),Z5097,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2064,(R Z6262 u104 104),Z2064,Z2064⟩,⟨(R u121 Z2944 121),(R Z7465 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1223 u56 56),Z5251,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2322 101),(R Z6909 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3206 u94 94),(R Z7763 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z706,Z4496,Z706,Z706⟩,⟨(R u91 Z1429 91),Z5463,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2532 121),(R Z7043 u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3445⟩,⟨⟨(R Z828 u72 72),Z4686,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,Z5699,Z1652,Z1652⟩,⟨(R u120 Z2690 120),Z7198,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3756⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4164,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1102 21),Z5129,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6370 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R Z7528 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z602 68),Z4360,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5329,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2381 u102 102),(R Z6936 u98 98),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3265,(R Z7810 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z739,Z4546,Z739,Z739⟩,⟨(R u30 Z1509 30),Z5508,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2580,Z7078,Z2580,Z2580⟩,Z3510⟩,⟨⟨Z909,Z4923,Z909,Z909⟩,⟨(R (R Z1788 u33 33) u39 39),Z5778,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2788,(R Z7270 u104 104),Z2788,Z2788⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z5061,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1894 101),Z6038,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2890 120),(R Z7371 u104 104),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4216,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5159,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u44 Z2227 44),(R Z6572 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3102 u108 108),Z7654,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z668,Z4414,Z668,Z668⟩,⟨(R u91 Z1383 91),Z5368,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,Z6980,Z2434,Z2434⟩,Z3303⟩,⟨⟨Z774,Z4604,Z774,Z774⟩,⟨(R u27 Z1564 27),Z5591,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2642,(R (R Z7129 u98 98) u104 104),Z2642,Z2642⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4096,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1014 u4 4),Z5083,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u38 (R u37 Z1912 37) 38),Z6122,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R u121 Z2931 121),Z7432,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z497,Z4276,Z497,Z497⟩,⟨(R Z1198 u85 85),Z5184,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2243 44),Z6892,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u30 Z3173 30),(R Z7737 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u30 Z685 30),Z4468,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1401 27),Z5432,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2477,(R Z7014 u104 104),Z2477,Z2477⟩,Z3388⟩,⟨⟨Z806,Z4652,Z806,Z806⟩,⟨Z1606,Z5679,Z1606,Z1606⟩,⟨(R Z2673 u56 56),Z7163,(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4140,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5104,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R Z6310 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z7477,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4322,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,Z5295,Z1232,Z1232⟩,⟨Z2342,Z6917,Z2342,Z2342⟩,⟨(R Z3210 u94 94),(R Z7770 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z715,Z4508,Z715,Z715⟩,⟨(R (R Z1494 u85 85) u94 94),Z5479,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2553,Z7052,Z2553,Z2553⟩,Z3460⟩,⟨⟨(R u65 Z859 65),Z4700,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u94 94),Z5718,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2697,(R Z7230 u104 104),Z2697,Z2697⟩,Z3776⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4172,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u30 Z1106 30),Z5135,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6462 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7537,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4372,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1331,Z5340,Z1331,Z1331⟩,⟨Z2392,Z6943,Z2392,Z2392⟩,⟨Z3271,Z7836,Z3271,Z3271⟩⟩,⟨⟨Z752,Z4556,Z752,Z752⟩,⟨(R u30 Z1513 30),Z5519,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2590 u98 98),(R Z7085 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3517⟩,⟨⟨Z914,Z4980,Z914,Z914⟩,⟨Z1814,Z5789,Z1814,Z1814⟩,⟨Z2797,(R Z7299 u104 104),Z2797,Z2797⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z5067,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z6054,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2898 120),Z7383,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z472,Z4228,Z472,Z472⟩,⟨(R u21 Z1151 21),Z5164,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2231 44),(R Z6614 u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u57 Z3112 57),(R Z7663 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z672,Z4424,Z672,Z672⟩,⟨(R u91 Z1388 91),Z5387,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2441 44),(R Z6995 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u120 Z3307 120)⟩,⟨⟨(R u8 Z779 8),Z4620,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1571 27),Z5616,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2647,(R Z7135 u98 98),Z2647,Z2647⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1021 68),Z5089,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1995 101),(R Z6140 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2935 121),(R Z7448 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z506 u66 66),Z4286,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1202,Z5206,Z1202,Z1202⟩,⟨(R u101 Z2304 101),Z6897,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3186,(R (R Z7745 u98 98) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z689,Z4476,Z689,Z689⟩,⟨(R u91 Z1421 91),Z5444,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2485 u104 104),Z7026,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3413⟩,⟨⟨Z813,Z4666,Z813,Z813⟩,⟨Z1626,Z5688,Z1626,Z1626⟩,⟨(R u120 Z2680 120),Z7176,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4148,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5112,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨Z2117,Z6328,Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R Z7504 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4336,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u120 Z1240 120),Z5313,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2367,(R Z6924 u104 104),Z2367,Z2367⟩,⟨Z3234,Z7783,Z3234,Z3234⟩⟩,⟨⟨(R Z722 u94 94),Z4524,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1501 30),Z5492,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2563,(R Z7060 u104 104),Z2563,Z2563⟩,Z3471⟩,⟨⟨Z894,Z4724,Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5756,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),(R Z7251 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3784⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4184,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1111,Z5141,Z1111,Z1111⟩,⟨Z2181,Z6490,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7543 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4380,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1355 u94 94),Z5350,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2412,(R Z6949 u98 98),Z2412,Z2412⟩,Z3280⟩,⟨⟨Z757,Z4568,Z757,Z757⟩,⟨(R u30 Z1517 30),Z5533,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2594,Z7091,Z2594,Z2594⟩,Z3524⟩,⟨⟨Z922,Z5013,Z922,Z922⟩,⟨Z1819,Z5805,Z1819,Z1819⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7304,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z933 u66 66),Z5022,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u44 Z1826 44),Z5821,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2839 120),Z7337,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4196,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨(R Z2219 u108 108),(R Z6548 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7644 u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z647,Z4392,Z647,Z647⟩,⟨(R u27 Z1374 27),Z5357,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2421,Z6955,Z2421,Z2421⟩,Z3294⟩,⟨⟨Z764,Z4586,Z764,Z764⟩,⟨(R u30 Z1524 30),Z5553,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2621,Z7112,Z2621,Z2621⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4066,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z5075,Z985,Z985⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6070 u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7408,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z482,Z4248,Z482,Z482⟩,⟨Z1180,Z5173,Z1180,Z1180⟩,⟨(R u44 Z2236 44),Z6676,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3144 121),Z7674,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z678,Z4440,Z678,Z678⟩,⟨(R u91 Z1393 91),Z5410,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,(R Z7000 u98 98),Z2449,Z2449⟩,Z3321⟩,⟨⟨(R u8 Z791 8),Z4632,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1586 91),Z5669,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R Z7148 u104 104),Z2656,Z2656⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4126,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u68 Z1029 68),Z5094,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z2000 101),(R Z6202 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),(R Z7462 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,Z4302,Z512,Z512⟩,⟨(R u8 Z1213 8),Z5236,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2316 101),Z6903,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,(R Z7758 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z701,Z4488,Z701,Z701⟩,⟨(R u91 Z1426 91),Z5456,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2519 121),Z7037,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩,⟨⟨(R Z824 u72 72),Z4676,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,Z5695,Z1649,Z1649⟩,⟨(R u120 Z2686 120),(R Z7192 u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z4158,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u21 Z1099 21),Z5125,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2150,Z6354,Z2150,Z2150⟩,⟨(R u121 Z2975 121),(R (R Z7523 u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z592,Z4348,Z592,Z592⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5321,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2377 u102 102),Z6931,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3260,(R Z7807 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z728,Z4536,Z728,Z728⟩,⟨(R u30 Z1506 30),Z5500,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2571,(R Z7072 u98 98),Z2571,Z2571⟩,Z3495⟩,⟨⟨Z905,Z4908,Z905,Z905⟩,⟨Z1773,Z5767,Z1773,Z1773⟩,⟨(R u120 Z2780 120),(R Z7266 u104 104),(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z5039,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z1835 44),Z5851,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2886 120),(R Z7358 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5155,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u44 Z2224 44),(R Z6560 u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3099 u108 108),(R Z7650 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z657,Z4404,Z657,Z657⟩,⟨(R u91 Z1380 91),Z5364,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,(R Z6974 u104 104),Z2431,Z2431⟩,(R u120 Z3299 120)⟩,⟨⟨Z771,Z4596,Z771,Z771⟩,⟨(R u27 Z1558 27),Z5576,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z7116,Z2632,Z2632⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨Z1011,Z5079,Z1011,Z1011⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6088,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u57 Z2916 57),Z7429,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z486,Z4264,Z486,Z486⟩,⟨(R Z1195 u85 85),Z5178,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2240 44),Z6887,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨Z3158,Z7683,Z3158,Z3158⟩⟩,⟨⟨Z682,Z4452,Z682,Z682⟩,⟨(R u27 Z1398 27),Z5425,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2459,(R Z7011 u104 104),Z2459,Z2459⟩,Z3341⟩,⟨⟨(R u8 Z797 8),Z4646,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1596 91),Z5675,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2663,Z7158,Z2663,Z2663⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4134,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1035 68),Z5099,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u57 Z2067 57),Z6276,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),(R Z7466 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4316,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1228,Z5266,Z1228,Z1228⟩,⟨Z2325,Z6911,Z2325,Z2325⟩,⟨(R Z3207 u94 94),(R Z7764 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z708,Z4502,Z708,Z708⟩,⟨(R u91 Z1430 91),Z5467,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2537,(R Z7045 u104 104),Z2537,Z2537⟩,Z3446⟩,⟨⟨(R Z829 u72 72),Z4688,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1653 u94 94),Z5700,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u120 Z2691 120),(R Z7205 u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3757⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4166,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5130,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R Z2166 u108 108),(R Z6454 u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7529 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z603,Z4362,Z603,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5334,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,(R Z6938 u104 104),Z2382,Z2382⟩,⟨Z3267,(R Z7811 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z745,Z4548,Z745,Z745⟩,⟨(R u30 Z1510 30),Z5511,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2582,Z7079,Z2582,Z2582⟩,Z3512⟩,⟨⟨Z910,Z4939,Z910,Z910⟩,⟨Z1799,Z5782,Z1799,Z1799⟩,⟨(R u120 Z2790 120),Z7279,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),Z5064,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),Z6040,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2892 120),(R Z7374 u104 104),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z455,Z4220,Z455,Z455⟩,⟨(R (R Z1146 u85 85) u94 94),Z5160,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u44 Z2228 44),Z6588,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R Z3103 u108 108),Z7656,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z669,Z4416,Z669,Z669⟩,⟨(R u91 Z1384 91),Z5370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z6981,Z2435,Z2435⟩,(R u120 Z3304 120)⟩,⟨⟨Z775,Z4610,Z775,Z775⟩,⟨(R u27 Z1565 27),Z5596,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2644,(R Z7131 u98 98),Z2644,Z2644⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4098,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1015 u4 4),Z5085,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6124,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2932 121),(R Z7444 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z498,Z4278,Z498,Z498⟩,⟨Z1199,Z5190,Z1199,Z1199⟩,⟨(R u44 Z2245 44),(R Z6893 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u30 Z3174 30),(R (R Z7742 u98 98) u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z686,Z4470,Z686,Z686⟩,⟨(R u27 Z1402 27),Z5436,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7015 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3390⟩,⟨⟨Z807,Z4656,Z807,Z807⟩,⟨(R u30 Z1620 30),Z5680,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u120 Z2674 120),Z7167,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4142,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5106,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u121 Z2106 121),(R Z6312 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z7487,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4324,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u120 Z1234 120),Z5296,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2348,Z6918,Z2348,Z2348⟩,⟨Z3211,(R Z7772 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z718 u94 94),Z4512,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5481,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2554,Z7053,Z2554,Z2554⟩,Z3463⟩,⟨⟨(R u65 Z866 65),Z4704,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,Z5731,Z1657,Z1657⟩,⟨(R u101 Z2729 101),Z7232,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3778⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4178,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨Z2170,(R Z6464 u104 104),Z2170,Z2170⟩,⟨Z2998,(R Z7540 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z618,Z4374,Z618,Z618⟩,⟨Z1347,Z5341,Z1347,Z1347⟩,⟨Z2401,Z6944,Z2401,Z2401⟩,⟨Z3274,Z7839,Z3274,Z3274⟩⟩,⟨⟨Z753,Z4560,Z753,Z753⟩,⟨(R u30 Z1514 30),Z5525,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2591 u98 98),Z7086,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3519⟩,⟨⟨Z916,Z4991,Z916,Z916⟩,⟨Z1815,Z5793,Z1815,Z1815⟩,⟨(R Z2804 u102 102),Z7301,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z5070,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),Z6056,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2900 120),Z7399,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z475,Z4230,Z475,Z475⟩,⟨(R u21 Z1152 21),Z5165,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2232 44),(R Z6616 u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z3118 57),(R Z7664 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,Z4426,Z673,Z673⟩,⟨(R u91 Z1389 91),Z5388,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2442 44),(R Z6996 u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u120 Z3308 120)⟩,⟨⟨(R u8 Z782 8),Z4622,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1572 27),Z5636,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,(R Z7136 u98 98),Z2649,Z2649⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u68 Z1025 68),Z5090,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1996 101),Z6152,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),(R Z7449 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z507 u66 66),Z4288,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u8 Z1204 8),Z5214,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z2307 101),Z6898,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3187,(R (R Z7746 u98 98) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u30 Z690 30),Z4478,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1422 91),Z5445,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7027,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3415⟩,⟨⟨Z815,Z4668,Z815,Z815⟩,⟨Z1631,Z5690,Z1631,Z1631⟩,⟨Z2681,(R Z7178 u98 98),Z2681,Z2681⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z4150,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1095,Z5113,Z1095,Z1095⟩,⟨(R u44 Z2128 44),Z6332,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2955 57),Z7506,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z560,Z4338,Z560,Z560⟩,⟨(R u120 Z1242 120),Z5314,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2368,Z6926,Z2368,Z2368⟩,⟨Z3245,(R Z7803 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z723 u94 94),Z4526,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1502 30),Z5493,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2564,Z7062,Z2564,Z2564⟩,Z3488⟩,⟨⟨Z896,Z4726,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5760,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),(R Z7252 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3786⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4186,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u30 Z1112 30),Z5145,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2207,(R Z6536 u98 98),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7544 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4384,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1356 u94 94),Z5352,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2414,Z6950,Z2414,Z2414⟩,Z3283⟩,⟨⟨Z758,Z4572,Z758,Z758⟩,⟨(R u30 Z1518 30),Z5534,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2600,Z7092,Z2600,Z2600⟩,Z3525⟩,⟨⟨Z924,Z5014,Z924,Z924⟩,⟨(R u44 Z1820 44),Z5808,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7310 u98 98),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z934 u66 66),Z5026,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u44 Z1829 44),Z5841,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2840 120),(R (R Z7354 u98 98) u104 104),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z406,Z4198,Z406,Z406⟩,⟨Z1134,Z5151,Z1134,Z1134⟩,⟨(R Z2220 u108 108),(R Z6554 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3052,(R Z7646 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z648,Z4396,Z648,Z648⟩,⟨(R u27 Z1377 27),Z5358,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,Z6956,Z2427,Z2427⟩,(R u120 Z3295 120)⟩,⟨⟨Z765,Z4588,Z765,Z765⟩,⟨(R u30 Z1526 30),Z5566,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2626,Z7113,Z2626,Z2626⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5076,Z989,Z989⟩,⟨(R u38 (R u37 Z1906 37) 38),(R Z6072 u104 104),(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7424 u98 98),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z483,Z4250,Z483,Z483⟩,⟨Z1182,Z5175,Z1182,Z1182⟩,⟨(R u44 Z2237 44),Z6884,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z3149 121),Z7675,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4444,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1395 27),Z5415,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2452 44),(R Z7001 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3326⟩,⟨⟨(R u8 Z792 8),Z4638,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1590 91),Z5671,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2657,(R Z7149 u104 104),Z2657,Z2657⟩,Z3620⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4128,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u68 Z1031 68),Z5095,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z2009 u104 104),Z6246,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2942 121),(R Z7463 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4304,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1215 8),Z5247,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2317 101),Z6905,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3201,(R Z7759 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z702,Z4490,Z702,Z702⟩,⟨(R u91 Z1427 91),Z5461,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),Z7038,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3441⟩,⟨⟨(R Z825 u72 72),Z4682,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1650,Z5696,Z1650,Z1650⟩,⟨Z2687,(R Z7194 u104 104),Z2687,Z2687⟩,Z3753⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4160,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5127,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨Z2162,(R Z6362 u98 98),Z2162,Z2162⟩,⟨(R u121 Z2976 121),(R Z7525 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4352,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5322,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2379 u102 102),Z6932,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3262,(R Z7808 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z731,Z4542,Z731,Z731⟩,⟨(R u30 Z1507 30),Z5506,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2574,(R Z7074 u104 104),Z2574,Z2574⟩,Z3508⟩,⟨⟨Z906,Z4910,Z906,Z906⟩,⟨(R (R Z1786 u33 33) u39 39),Z5771,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u120 Z2781 120),(R Z7267 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z5057,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u68 Z1854 68),Z6030,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2887 120),(R Z7359 u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5156,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 Z2225 44),(R Z6562 u98 98),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z3100,(R Z7651 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z665,Z4410,Z665,Z665⟩,⟨(R u91 Z1381 91),Z5366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,Z6976,Z2432,Z2432⟩,(R u120 Z3301 120)⟩,⟨⟨Z772,Z4598,Z772,Z772⟩,⟨(R u27 Z1559 27),Z5585,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,Z7117,Z2639,Z2639⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1012 u4 4),Z5081,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u38 (R u37 Z1910 37) 38),Z6110,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u57 Z2929 57),Z7430,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z488,Z4268,Z488,Z488⟩,⟨(R Z1196 u85 85),Z5180,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2241 44),Z6889,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u30 Z3167 30),(R (R Z7733 u98 98) u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u30 Z683 30),Z4460,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1399 27),Z5430,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,(R Z7012 u104 104),Z2464,Z2464⟩,Z3382⟩,⟨⟨Z800,Z4648,Z800,Z800⟩,⟨(R u91 Z1597 91),Z5677,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2667,Z7159,Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4136,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1037,Z5100,Z1037,Z1037⟩,⟨(R u121 Z2093 121),Z6302,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,(R Z7467 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),Z4318,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,Z5276,Z1229,Z1229⟩,⟨Z2329,Z6913,Z2329,Z2329⟩,⟨(R Z3208 u94 94),(R Z7765 u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z710,Z4504,Z710,Z710⟩,⟨Z1447,Z5468,Z1447,Z1447⟩,⟨Z2541,Z7047,Z2541,Z2541⟩,Z3447⟩,⟨⟨Z830,Z4690,Z830,Z830⟩,⟨(R Z1654 u94 94),Z5705,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u120 Z2692 120),(R Z7207 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3762⟩⟩,⟨⟨⟨Z352,Z4168,Z352,Z352⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5131,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6456 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),(R Z7531 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z605 68),Z4364,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1307,Z5335,Z1307,Z1307⟩,⟨Z2388,Z6940,Z2388,Z2388⟩,⟨Z3268,(R Z7812 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z749,Z4550,Z749,Z749⟩,⟨(R u30 Z1511 30),Z5512,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2585,Z7081,Z2585,Z2585⟩,Z3514⟩,⟨⟨Z911,Z4940,Z911,Z911⟩,⟨Z1801,Z5787,Z1801,Z1801⟩,⟨(R u120 Z2792 120),Z7295,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z970 91),Z5065,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),Z6042,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2894 120),(R Z7375 u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z459,Z4222,Z459,Z459⟩,⟨(R Z1147 u94 94),Z5162,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2229 44),(R Z6606 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3105,(R Z7661 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z670,Z4420,Z670,Z670⟩,⟨(R u91 Z1385 91),Z5371,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),(R Z6992 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u120 Z3305 120)⟩,⟨⟨Z776,Z4612,Z776,Z776⟩,⟨(R u27 Z1566 27),Z5601,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2645,(R Z7133 u98 98),Z2645,Z2645⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4100,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1016,Z5086,Z1016,Z1016⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6130 u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2933 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z501,Z4280,Z501,Z501⟩,⟨(R Z1200 u85 85),Z5191,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2248 44),Z6895,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u30 Z3178 30),(R (R Z7743 u98 98) u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u30 Z687 30),Z4472,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1403 27),Z5441,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7022,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3397⟩,⟨⟨Z809,Z4662,Z809,Z809⟩,⟨(R u30 Z1621 30),Z5684,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u120 Z2678 120),Z7168,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3645⟩⟩,⟨⟨⟨Z247,Z4144,Z247,Z247⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5108,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u121 Z2109 121),(R Z6318 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),(R Z7502 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4328,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1236 120),Z5297,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2356,Z6920,Z2356,Z2356⟩,⟨Z3219,(R Z7773 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z720 u94 94),Z4516,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1496 u94 94),Z5487,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2557,Z7056,Z2557,Z2557⟩,Z3469⟩,⟨⟨(R Z878 u85 85),Z4708,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1658 u94 94),Z5736,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 Z2732 101),(R Z7248 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3780⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4180,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u30 Z1109 30),Z5137,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u44 Z2172 44),Z6470,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7541 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,Z4376,Z621,Z621⟩,⟨Z1353,Z5345,Z1353,Z1353⟩,⟨(R (R Z2404 u39 39) u45 45),Z6945,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3276,Z7849,Z3276,Z3276⟩⟩,⟨⟨Z754,Z4564,Z754,Z754⟩,⟨(R u30 Z1515 30),Z5529,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2592 u98 98),(R Z7087 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3521⟩,⟨⟨Z918,Z5003,Z918,Z918⟩,⟨Z1817,Z5799,Z1817,Z1817⟩,⟨Z2806,Z7302,Z2806,Z2806⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4056,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z979 91),Z5072,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),(R Z6062 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2903 120),(R Z7401 u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z478,Z4232,Z478,Z478⟩,⟨Z1158,Z5169,Z1158,Z1158⟩,⟨(R u44 Z2233 44),(R Z6618 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3132 121),(R Z7665 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4428,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1390 91),Z5400,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2446 44),(R Z6997 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3309⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨(R u91 Z1580 91),Z5656,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2650,(R Z7137 u104 104),Z2650,Z2650⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1026,Z5091,Z1026,Z1026⟩,⟨(R u101 Z1997 101),Z6158,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2938 121),(R Z7450 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4290,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1206,Z5215,Z1206,Z1206⟩,⟨(R u101 Z2310 101),Z6900,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R (R Z7747 u98 98) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u30 Z691 30),Z4480,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1423 91),Z5447,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7028,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3417⟩,⟨⟨Z816,Z4670,Z816,Z816⟩,⟨Z1640,Z5691,Z1640,Z1640⟩,⟨Z2683,(R Z7180 u104 104),Z2683,Z2683⟩,Z3726⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z4152,(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u21 Z1096 21),Z5115,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2130 44),Z6336,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2956 57),Z7508,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z565,Z4340,Z565,Z565⟩,⟨(R u120 Z1245 120),Z5315,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2371,Z6927,Z2371,Z2371⟩,⟨Z3251,(R Z7804 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z724,Z4528,Z724,Z724⟩,⟨(R u30 Z1503 30),Z5494,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2565,Z7064,Z2565,Z2565⟩,Z3489⟩,⟨⟨Z898,Z4728,Z898,Z898⟩,⟨Z1726,Z5761,Z1726,Z1726⟩,⟨Z2753,(R Z7253 u98 98),Z2753,Z2753⟩,Z3787⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4188,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u30 Z1113 30),Z5146,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2211,(R (R Z6537 u98 98) u104 104),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7553,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4386,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1357,Z5353,Z1357,Z1357⟩,⟨Z2415,(R Z6951 u104 104),Z2415,Z2415⟩,Z3291⟩,⟨⟨Z759,Z4578,Z759,Z759⟩,⟨(R u30 Z1519 30),Z5540,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2606,(R Z7108 u98 98),Z2606,Z2606⟩,Z3536⟩,⟨⟨Z927,Z5018,Z927,Z927⟩,⟨Z1821,Z5814,Z1821,Z1821⟩,⟨(R u120 Z2833 120),(R Z7312 u104 104),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28548 ok28548)
