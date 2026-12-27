import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s25866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 8412417942723020161048) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 1153030368271532102) (lf 128107132035209) (lf 128107132035209)) (node (lf 111830139851395718072385586) (lf 972891878251495438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 94568470126724) (lf 878304193461829676) (lf 94568470126724) (lf 94568470126724)) (node (lf 11215908654132681343016) (lf 7084333443002902364200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426767385) (lf 936838891573641224) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980598971) (lf 120957687906336) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 1026943873429831776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120639513) (lf 8412616113201252728878) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 891794099475628052) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17249018049) (lf 1071977668599988260) (lf 17249018049) (lf 17249018049))) (node (node (lf 11476967587) (lf 109962706092076) (lf 11476967587) (lf 11476967587)) (node (lf 12953575611) (lf 13960110220) (lf 12953575611) (lf 12953575611)) (node (lf 13282196222757368004680) (lf 122059750473822) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 120960239321158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 16644595832) (lf 1597603) (lf 1597603)) (node (lf 33538393350187) (lf 7084333434206809341976) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916691) (lf 666609719791747080) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 1071938082556870676) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220755) (lf 1144021519413788718) (lf 1220755) (lf 1220755)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 136903762026697) (lf 7969786148149640167432) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249050845) (lf 114362497417248) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550660253) (lf 94568200896536) (lf 12550660253) (lf 12550660253)) (node (lf 12685107371) (lf 8486403099391829803072) (lf 12685107371) (lf 12685107371)) (node (lf 141302345474257) (lf 130851279847456) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211535) (lf 1071977669002641450) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044227608580) (lf 138550143057966) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421873) (lf 1044933529370951694) (lf 106115691421873) (lf 106115691421873)) (node (lf 1958123) (lf 1071984264059142248) (lf 1958123) (lf 1958123)) (node (lf 3490135) (lf 127558114476136) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 1144021517937393688) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 8412471988117571960860) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269854716052) (lf 6051171642093026263048) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16980549813) (lf 990888684977258516) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 1116999922454822970) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 6641611587432091074604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810651) (lf 972891877848842248) (lf 1810651) (lf 1810651)) (node (lf 9445881521099734106334) (lf 1153049056546455584) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832345237) (lf 116558702215196) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311925) (lf 9150548947436481200212) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258149) (lf 114360618942506) (lf 7047258149) (lf 7047258149)) (node (lf 3277089) (lf 1071971072335527984) (lf 3277089) (lf 3277089))) (node (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (node (lf 1459221260487163908) (lf 1112516662316040228) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 201218077802542) (lf 120955808776206) (lf 201218077802542) (lf 201218077802542)) (node (lf 3178857) (lf 1153052361255551086) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740061028098481635332) (lf 900827138461597726) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 8265006123018195828766) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 738665108095631368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 8560262109091584475156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838675991) (lf 1035937878545055816) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 9371810775139363586092) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 78074721075214) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680482238421270592) (lf 8781496945983028166692) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 999903581552427150) (lf 98967321215016) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472877) (lf 1112479277041090568) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266394310) (lf 114361826902076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 972891881338503228) (lf 3244337) (lf 3244337))) (node (node (lf 57727649128457) (lf 136354475212896) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047028807) (lf 135804451422256) (lf 7047028807) (lf 7047028807)) (node (lf 1958065) (lf 7969759129850410778638) (lf 1958065) (lf 1958065)) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 13087604776) (lf 286727) (lf 286727)) (node (lf 96218878664867) (lf 7084306412609045069848) (lf 96218878664867) (lf 96218878664867)) (node (lf 1044949476249747592) (lf 122059750793310) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007251) (lf 1153035863346642958) (lf 2007251) (lf 2007251))) (node (node (lf 94568470126724) (lf 1026927928967725100) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369129474381430824) (lf 8412499016312405999656) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123709622509781) (lf 8560027915313891016712) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846250171) (lf 846773490995822624) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307280507029) (lf 1144037463741677664) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622837) (lf 8486529190285791756334) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1044916486806503444) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 990888686453653546) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 125355869110316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 14765416588) (lf 12819325103) (lf 12819325103)) (node (lf 16712016103) (lf 120960775716952) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 1153035867104739398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 878296495538143256) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 9371810764144247308312) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 792710509358350344) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 990882087907393556) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 963877534721294388) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9150539916047970631720) (lf 1482805) (lf 1482805)) (node (lf 123709622395033) (lf 9445525674049088651272) (lf 123709622395033) (lf 123709622395033)) (node (lf 16980549821) (lf 118761215164448) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698143891) (lf 109961363914776) (lf 14698143891) (lf 14698143891)) (node (lf 9224227824150620029098) (lf 9150593972437638709312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942032) (lf 846766899294863396) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326223) (lf 7969840213335401267248) (lf 3326223) (lf 3326223))) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728433) (lf 103366105989152) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040943787) (lf 6051198666989325418510) (lf 16040943787) (lf 16040943787)) (node (lf 3162463) (lf 1071978771064406110) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9597689991) (lf 954870333855924252) (lf 9597689991) (lf 9597689991)) (node (lf 12684992677) (lf 9150359765465805717532) (lf 12684992677) (lf 12684992677)) (node (lf 103367511405016791359471638) (lf 7969633025762309292040) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991351) (lf 9445525680646158417940) (lf 991351) (lf 991351))) (node (node (lf 117108525703317) (lf 954870336271843392) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 8412499018511429255212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794259) (lf 990910674404835336) (lf 1794259) (lf 1794259)) (node (lf 9408965512754617893054) (lf 8781415881189735350308) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810909) (lf 9150593984532266614870) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 1044928581434409002) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 8560262124484747264048) (lf 3260709) (lf 3260709))) (node (node (lf 11745435815) (lf 126457259802696) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762355195910) (lf 846775147645337642) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040943791) (lf 1152999578522615822) (lf 16040943791) (lf 16040943791)) (lf 3244399))) (node (node (node (lf 9740205152083657170950) (lf 878297596123529256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384971407) (lf 6420241649148895789096) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882133) (lf 891787497707929608) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 1071977667526246420) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671546515) (lf 963886881576763476) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 9150611975841031946284) (lf 2023591) (lf 2023591)) (node (lf 1576329145255452758) (lf 846754804666957838) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304359002305) (lf 8781541981979301953572) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53328528777241) (lf 116559507521576) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 1044933528968298504) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870067985174806694) (lf 1044938477039059004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 1071971073140834364) (lf 3424565) (lf 3424565))) (node (node (lf 89464347826477860678582280) (lf 136354743648356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 114361827221564) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105577) (lf 6936768483318561112078) (lf 2105577) (lf 2105577)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 9371702677753190219800) (lf 129205167055019) (lf 129205167055019)) (node (lf 1925315) (lf 1071975470583365720) (lf 1925315) (lf 1925315)) (node (lf 2056419) (lf 1071977667123593230) (lf 2056419) (lf 2056419))) (node (node (lf 148437157003279) (lf 878300895061114926) (lf 148437157003279) (lf 148437157003279)) (node (lf 11879702697) (lf 9371729708147047514152) (lf 11879702697) (lf 11879702697)) (node (lf 123709622509769) (lf 6936741458422261956616) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020102025499227619388) (lf 120958090608672) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 119309428007061) (lf 1144039662764933220) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416524441) (lf 7084387492795500675124) (lf 12416524441) (lf 12416524441)) (node (lf 70925010280481) (lf 96766418878496) (lf 70925010280481) (lf 70925010280481)) (node (lf 3383707) (lf 9445579735936314867754) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 139649520484396) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 130853897338990) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 1153040261258936408) (lf 15638241481) (lf 15638241481)) (node (lf 3260743) (lf 1044956073117417542) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 878307490654584856) (lf 303109) (lf 303109)) (node (lf 95119232770189) (lf 7896161310237346398232) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330785941) (lf 972854494453497864) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 9445471637450629873684) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 1116999922052169780) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 8486529186987256873000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8265118743802991411352) (lf 8560136001704948105224) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089087) (lf 140751448047648) (lf 2089087) (lf 2089087))) (node (node (lf 119859250970780) (lf 138548666662936) (lf 119859250970780) (lf 119859250970780)) (node (lf 68723839311931) (lf 9371954905720602493000) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 120957286055972) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 9445579739234849751088) (lf 3277077) (lf 3277077))) (node (node (lf 125905424130181) (lf 125356808634426) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 127555362160672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980467885) (lf 8781316789903305113614) (lf 16980467885) (lf 16980467885)) (node (lf 3318163) (lf 1071977672089649240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 1116999920441557020) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 6272559592575707807752) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040055) (lf 990900779605344276) (lf 2040055) (lf 2040055))) (node (node (lf 6641530511650192507012) (lf 1035935129564659776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 7084360466799689891884) (lf 1515699) (lf 1515699)) (node (lf 139103322218653) (lf 1044956068956667912) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841345) (lf 990888686051000356) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 990895282651824268) (lf 94568603549726) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139101174472891) (lf 9150621013826612281444) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 114361021595696) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 1071977669405294640) (lf 3522857) (lf 3522857))) (node (node (lf 11745419399) (lf 123159530176596) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 1071955129014272042) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485287) (lf 936838891976294414) (lf 140203773485287) (lf 140203773485287)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 954870334661230632) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781442908838841073806) (lf 8264916056523206393896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426882121) (lf 999873890375434248) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302006923448) (lf 114360215437344) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429642887) (lf 1117009268907638868) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 7822230230848925761582) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 120955809660942) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358772929) (lf 1044949473765949476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10625756950164884652056) (lf 126455112319016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808193998979228) (lf 98415821291534) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 57731273498665) (lf 972886380559138886) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359031) (lf 8781623059966734303292) (lf 3359031) (lf 3359031))) (node (node (lf 128104447385737) (lf 139653412798566) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 1112511166368432188) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105521) (lf 990888684574605326) (lf 2105521) (lf 2105521)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (node (lf 1053944578930204834) (lf 7084324427007554584600) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15034097864) (lf 1071984266676387944) (lf 15034097864) (lf 15034097864)) (node (lf 1859763) (lf 891794094777696276) (lf 1859763) (lf 1859763))) (node (node (lf 11678236815) (lf 1008913530592428078) (lf 11678236815) (lf 11678236815)) (node (lf 12953460905) (lf 9371783751342576058408) (lf 12953460905) (lf 12953460905)) (node (lf 119311441666201) (lf 8560054936911655288840) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980599005) (lf 114361826246688) (lf 16980599005) (lf 16980599005))) (node (node (lf 972878684850667668) (lf 1144050657881211000) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558541550665770) (lf 9298023806540972556346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025179345) (lf 118756651761696) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 120960239091754) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 116559910174766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 806237801317482510) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712016041) (lf 140752253452416) (lf 16712016041) (lf 16712016041)) (node (lf 3424597) (lf 1044953874765250648) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 1026927927625547800) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 9150548914451132366872) (lf 11611234445) (lf 11611234445)) (node (lf 1098999269854716114) (lf 1071933686255829000) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712114389) (lf 6936768486617095995412) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980840616371656237074) (lf 954870335869190202) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 9298194933431208296488) (lf 103915996881045) (lf 103915996881045)) (node (lf 9150593986187708924056) (lf 990900778800037896) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 115457138711704186634616894) (lf 122060555403296) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537319477269) (lf 95667980976156) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 9298194951023394340936) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504007331) (lf 1153011673956614180) (lf 15504007331) (lf 15504007331)) (node (lf 3490077) (lf 8560181059691454447664) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 109964048269376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 114361223118884) (lf 1630403) (lf 1630403)) (node (lf 138554170441900) (lf 846754799298019342) (lf 138554170441900) (lf 138554170441900)) (node (lf 3457381) (lf 1044957174105440350) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13356032135) (lf 878296495940796446) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 8486529180390187106332) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798002144061571270) (lf 7969660047360073564168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 999913476418420756) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 954873085252239432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 9297996777246626889772) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 8781650052977196253192) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889590881) (lf 936852087592419364) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12819095695) (lf 123155906297886) (lf 12819095695) (lf 12819095695)) (node (lf 106115557138605) (lf 98415687041032) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108608643271) (lf 1044931879969292336) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309867) (lf 8781695110963702595632) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 891811144321777712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144045712696983726) (lf 8781388847497343172622) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539315))) (node (node (node (lf 900812293645844612) (lf 1135014319756378152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 9297933724652820332584) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 6272631650169745866760) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523833403) (lf 1153011673150554144) (lf 8523833403) (lf 8523833403))) (node (node (lf 48929945329673) (lf 1026938375871692886) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543129) (lf 8265006131814288850990) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 1152999579328708622) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249050849) (lf 8560262117887677497380) (lf 17249050849) (lf 17249050849))) (node (node (lf 10625756967207516209176) (lf 95669054717996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341791) (lf 98417700339754) (lf 4228341791) (lf 4228341791)) (node (lf 66527500738633) (lf 1071965572361470022) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440961) (lf 1071977670210601020) (lf 3440961) (lf 3440961))) (node (node (lf 8560118005452542083208) (lf 6198808653873847435288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 135803646296134) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638077617) (lf 8191201123528620867598) (lf 15638077617) (lf 15638077617)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 13087473688) (lf 155653) (lf 155653)) (node (lf 1342097980676988962) (lf 6420178589958019465240) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 128107668906121) (lf 118761215909976) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023669) (lf 120960238862350) (lf 2023669) (lf 2023669))) (node (node (lf 10470137988) (lf 900827139401121836) (lf 10470137988) (lf 10470137988)) (node (lf 11215908654132681343016) (lf 7379481348182792060968) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103971162662587912732344344) (lf 7969732104954111623176) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114816747) (lf 1044928579017981984) (lf 17114816747) (lf 17114816747))) (node (node (lf 84628054252200188107210760) (lf 1035951072684589152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526453) (lf 8486403089496225153070) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 114359142547476) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 17248821441) (lf 8560289139485441769508) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235063971) (lf 116559775957036) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 16577593484) (lf 12953575599) (lf 12953575599)) (node (lf 13282128667113555558440) (lf 127557308612712) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227973) (lf 999913479773864006) (lf 3227973) (lf 3227973)))) (node (node (node (lf 873787397950718084) (lf 16913031292) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538124898341) (lf 7379481339386699038744) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 76974941011976) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 1153002877057499156) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 878307492533633076) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 8412616109902717845544) (lf 1532083) (lf 1532083)) (node (lf 119311307448473) (lf 990888684171952136) (lf 119311307448473) (lf 119311307448473)) (node (lf 17249050813) (lf 120959567183904) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698143901) (lf 95667712540696) (lf 14698143901) (lf 14698143901)) (node (lf 16845873339) (lf 9371846814931498893376) (lf 16845873339) (lf 16845873339)) (node (lf 141302345441489) (lf 140746884644896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244303) (lf 8781650071668893925418) (lf 3244303) (lf 3244303))) (node (node (lf 95119098552483) (lf 139649654702126) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744829) (lf 1071955127135223822) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925347) (lf 1153049057351958632) (lf 1925347) (lf 1925347)) (node (lf 3211609) (lf 130856649359470) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1006706695) (lf 878296495806578716) (lf 1006706695) (lf 1006706695)) (node (lf 12685025453) (lf 8486258964412544385052) (lf 12685025453) (lf 12685025453)) (node (lf 1761367) (lf 6493893499862860808200) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8191147083631627206676) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 1135014320964337722) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7084333445201925619756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 120960238813192) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099734106302) (lf 6494019616045590200356) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684861581) (lf 123155772080156) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311917) (lf 9150593983432754987092) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604255219359170596) (lf 972870987396349994) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178789) (lf 1153035865628344368) (lf 3178789) (lf 3178789))) (node (node (lf 3154452519) (lf 136352327729216) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 1071955128611618852) (lf 1630279) (lf 1630279)) (node (lf 201219084509230) (lf 999877188910317582) (lf 201219084509230) (lf 201219084509230)) (node (lf 3309929) (lf 9445804944504986124382) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205143286557491204) (lf 1008913529518686238) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 9150593953745941037086) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777753) (lf 765686706262507528) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 8781623037976501747732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838725143) (lf 1117002671837872200) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 8412616112101741101100) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 738668413609869326) (lf 53332690001951) (lf 53332690001951)) (node (lf 14167680482238152835136) (lf 936857585150640164) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53328528793629) (lf 102265856147496) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472861) (lf 806241099449761800) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266394278) (lf 972880883000999996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 120960239239228) (lf 3309873) (lf 3309873))) (node (node (lf 89462576903014139050622984) (lf 138553498501216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4899528713) (lf 1112511165563125808) (lf 4899528713) (lf 4899528713)) (node (lf 17248936169) (lf 990885386039672846) (lf 17248936169) (lf 17248936169)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 13087637548) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 7379454317788934766616) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258696) (lf 127557308932200) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007219) (lf 8560262105793049591822) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 1035935128222482476) (lf 1171471) (lf 1171471)) (node (lf 1369129474381414440) (lf 8486285992607378423848) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 119311441764553) (lf 8781388844198808289288) (lf 119311441764553) (lf 119311441764553)) (node (lf 16846119099) (lf 891809487940616224) (lf 16846119099) (lf 16846119099))) (node (node (lf 119307280507017) (lf 1035953271707844708) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526441) (lf 9150611976940543574062) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329689) (lf 1071938084570775572) (lf 70925010329689) (lf 70925010329689)) (node (lf 3318163) (lf 8560081977201117233194) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 126455380754476) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 16577691788) (lf 12819325087) (lf 12819325087)) (node (lf 15638257865) (lf 999917873928061016) (lf 15638257865) (lf 15638257865)) (node (lf 3162439) (lf 990910678565584966) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73733) (lf 878297595049787416) (lf 73733) (lf 73733)) (node (lf 97318390292621) (lf 7822320290746845429784) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973385237) (lf 846753704886894600) (lf 5973385237) (lf 5973385237)) (node (lf 8389566549) (lf 8191093040436098662420) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004465171) (lf 1008913530995081268) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538661720085) (lf 8412679160297501147176) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930329) (lf 936852085713371144) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664395965) (lf 14765654048) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373279) (lf 116558433779736) (lf 14698373279) (lf 14698373279)) (node (lf 1548349) (lf 9298167925027583557696) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909264) (lf 891802895568650276) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178773) (lf 990895283926171696) (lf 3178773) (lf 3178773))) (node (node (lf 95119098552453) (lf 105565599039546) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 13960110112) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 6272559595874242691086) (lf 1925349) (lf 1925349)) (node (lf 3211615) (lf 1071984268622545000) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10134560903) (lf 963877533110681628) (lf 10134560903) (lf 10134560903)) (node (lf 11611185293) (lf 7084333436405832597532) (lf 11611185293) (lf 11611185293)) (node (lf 122610110882003) (lf 8559928836122088685576) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040503) (lf 936852086518677524) (lf 1040503) (lf 1040503))) (node (node (lf 99516071190661) (lf 963877535526600768) (lf 99516071190661) (lf 99516071190661)) (node (lf 466967) (lf 8486285994806401679404) (lf 466967) (lf 466967)) (node (lf 2056411) (lf 8560262102494514708488) (lf 2056411) (lf 2056411)) (node (lf 2105473) (lf 6936768495413189017636) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 9298276029010826690656) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241445) (lf 1071950179198681130) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8781623053369664536624) (lf 3309861) (lf 3309861))) (node (node (lf 15503532199) (lf 136352864600136) (lf 15503532199) (lf 15503532199)) (node (lf 1468229558448218118) (lf 891811143919124522) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 17114718439) (lf 6272631653468280750094) (lf 17114718439) (lf 17114718439)) (lf 3260783))) (node (node (node (lf 9740205152083657170948) (lf 878300894658461736) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 7084324435803647606824) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106603545) (lf 114358336356360) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812360888) (lf 1153042460819062804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 1008922877850550356) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9298276000423524368428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576312652513853470) (lf 891790800940744718) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17249067257) (lf 972891879727890468) (lf 17249067257) (lf 17249067257))) (node (node (lf 53330676293661) (lf 117659019165736) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 1112516660436992008) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1908841) (lf 1071960074803331132) (lf 1908841) (lf 1908841)) (node (lf 3473717) (lf 1153035866433650748) (lf 3473717) (lf 3473717))) (node (node (lf 92919941079177) (lf 139653278580836) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047159881) (lf 135803646214204) (lf 7047159881) (lf 7047159881)) (node (lf 1908945) (lf 7305703364793423233038) (lf 1908945) (lf 1908945)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (node (lf 837765199746654370) (lf 6420241640352802766872) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1925339) (lf 1153040263876182104) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 8781650056275731136526) (lf 2056403) (lf 2056403))) (node (node (lf 1215997190170861574) (lf 878307492130979886) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953460911) (lf 7084360464600666636328) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930391) (lf 936842190108573704) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020102025499227619388) (lf 1044931877552914464) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 119309428007049) (lf 1117019164512288870) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212121) (lf 103363488743456) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 936857585553293354) (lf 3178761) (lf 3178761))) (node (node (lf 55528357437477) (lf 102266258800686) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 135805659086958) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 122060555780190) (lf 15638241449) (lf 15638241449)) (node (lf 3293511) (lf 1071977670881689670) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 900827138058944536) (lf 9463472261) (lf 9463472261)) (node (lf 11611234469) (lf 8265096191712208519192) (lf 11611234469) (lf 11611234469)) (node (lf 134705007239381) (lf 120955675410440) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852433461) (lf 6494019607249497178132) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801187861) (lf 1135014320561684532) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 9150611973642008690728) (lf 103916265447589) (lf 103916265447589)) (node (lf 9150593986187843240088) (lf 9445579717244617195528) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 70927023726687) (lf 120960775290912) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 119859250954386) (lf 139648178307096) (lf 119859250954386) (lf 119859250954386)) (node (lf 33539064504365) (lf 8486529204579442917448) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 999889286625738788) (lf 15504023779) (lf 15504023779)) (node (lf 3375385) (lf 936857585955946544) (lf 3375385) (lf 3375385))) (node (node (lf 125906229436549) (lf 126456320278586) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 806237802793877540) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2072805) (lf 738668406630514702) (lf 2072805) (lf 2072805)) (node (lf 3342687) (lf 1153042465382465624) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11208351879) (lf 1135014318951071772) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349391) (lf 8412670146501176623132) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609976631495) (lf 6493920521460625080328) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 8560181044298291658772) (lf 2089207) (lf 2089207))) (node (node (lf 7822122132367603810436) (lf 1116999922857476160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 9297969755648862617644) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 1071977666720940040) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023808609) (lf 8191147092427720228900) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 9298194966416557129828) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616135) (lf 972874285931233328) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162411) (lf 1153042462698111024) (lf 3162411) (lf 3162411))) (node (node (lf 15503581351) (lf 136353669906516) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 1153019922307088426) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407411994799) (lf 7969732108252646506510) (lf 131407411994799) (lf 131407411994799)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 1008913530189774888) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715651726) (lf 8412490009113151242280) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882073) (lf 1044909887320227848) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 120957285204000) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 1135023667417153620) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 8264952088618760306734) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 999877191997833230) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249050873) (lf 1071971071530221604) (lf 17249050873) (lf 17249050873))) (node (node (lf 87046201075363972919820312) (lf 136350717116456) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592315) (lf 135799216635918) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755017) (lf 120959567757382) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522871) (lf 9445705846621486121020) (lf 3522871) (lf 3522871))) (node (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311039013063) (lf 1044938479656304700) (lf 119311039013063) (lf 119311039013063)) (node (lf 1712305) (lf 8560081961807954444302) (lf 1712305) (lf 1712305)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 7379472332187444281368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5839167571) (lf 1153049059969204328) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 114359141662740) (lf 1728691) (lf 1728691))) (node (node (lf 95668115988614) (lf 1026927929101942830) (lf 95668115988614) (lf 95668115988614)) (node (lf 864788446912544936) (lf 8265006128515753967656) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709622493385) (lf 8781415865796572561416) (lf 123709622493385) (lf 123709622493385)) (node (lf 139105067049149) (lf 999902477677985824) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 972878684850667656) (lf 1144052856904466556) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751533025091634) (lf 8486529196882861523002) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490649) (lf 14765096992) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 990910676686536746) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608610) (lf 123156980039726) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862567457) (lf 806241099852414990) (lf 70922862567457) (lf 70922862567457)) (node (lf 15638012073) (lf 1044957168736731230) (lf 15638012073) (lf 15638012073)) (node (lf 3490133) (lf 1071975472529522776) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 1035935126880305176) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 9150593950447406153752) (lf 103915728511141) (lf 103915728511141)) (node (lf 990910679573217428) (lf 1152998479548645384) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712114357) (lf 7305703368091958116372) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840614172431630340) (lf 963877535123947578) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 9371981909726180720680) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 8191246156226359771144) (lf 14967087323) (lf 14967087323)) (node (lf 141304358985951) (lf 127558113624096) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1279055281669775380) (lf 102265050841116) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723570860061) (lf 9371981927318366765128) (lf 68723570860061) (lf 68723570860061)) (node (lf 8634112179769926238370) (lf 792727002301202474) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178785) (lf 972891880533196848) (lf 3178785) (lf 3178785))) (node (node (lf 8412526037914533249156) (lf 116561118134336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 972875936809287716) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 891790796242812942) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 1071978771869712478) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7305658333200028598407) (lf 878297595452440606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015240155307) (lf 9298275991627431346204) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076798002144061571222) (lf 990873291008933896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024345) (lf 1071971070456479764) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7822230220957885309060) (lf 963880284506996808) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 8781695088973470040072) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889590849) (lf 990895283120865316) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 14966579343) (lf 139648580960286) (lf 14966579343) (lf 14966579343)) (node (lf 106115557138589) (lf 135799082385416) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407277777095) (lf 1071953477733564464) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326251) (lf 9445777897618454413360) (lf 3326251) (lf 3326251))) (node (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575395639430) (lf 1112497971423395888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958121) (lf 6494019603950962294798) (lf 1958121) (lf 1958121)) (lf 3252619))) (node (node (node (lf 7379454317793297612932) (lf 1144021519011135528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 9371720700947792756776) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972287513) (lf 6493992579054663139336) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114833147) (lf 792726996127137824) (lf 17114833147) (lf 17114833147))) (node (node (lf 48930482233353) (lf 1117010368419266646) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120705081) (lf 8412580084404233699374) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 81373255958548) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249050817) (lf 8781623046772594769956) (lf 17249050817) (lf 17249050817))) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 98418102992944) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 1153030365654286406) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522881) (lf 1153042463503417404) (lf 3522881) (lf 3522881))) (node (node (lf 8560118009301034123400) (lf 6346382606463792283672) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 1044943977214443590) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248690353) (lf 8560136005003482988558) (lf 17248690353) (lf 17248690353)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (node (lf 1342104577880981547) (lf 6346436649659320827928) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1044953874766045382) (lf 14765654195) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2056437) (lf 1044949472289554446) (lf 2056437) (lf 2056437))) (node (node (lf 11543879812) (lf 954870334929666092) (lf 11543879812) (lf 11543879812)) (node (lf 1369121227842879528) (lf 7822203205952626606120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 103972048137830297584074776) (lf 990882087102087176) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114816731) (lf 1071950177184858144) (lf 17114816731) (lf 17114816731))) (node (node (lf 84628054252200188107194376) (lf 1117015865977405536) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622761) (lf 9150485876150976970798) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 972858892768444436) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9482770506747171569856) (lf 8781650068370359042084) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 12953575583) (lf 118759269433432) (lf 12953575583) (lf 12953575583)) (node (lf 13282196222757233557544) (lf 130855843496046) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3260741) (lf 1044949476047650886) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 7379508360984463310872) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 738667313829806088) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 6493992585651732906004) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237139) (lf 900827139937992756) (lf 1237139) (lf 1237139)) (node (lf 1466531) (lf 8486403086197690269736) (lf 1466531) (lf 1466531)) (node (lf 136903762026649) (lf 8560081958509419560968) (lf 136903762026649) (lf 136903762026649)) (node (lf 141304224522429) (lf 1044943972181000224) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373277) (lf 98966247473176) (lf 14698373277) (lf 14698373277)) (node (lf 12819325099) (lf 8265096213702441074752) (lf 12819325099) (lf 12819325099)) (node (lf 1013431976714764496) (lf 765702106002047012) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260687) (lf 8781695107665167712298) (lf 3260687) (lf 3260687))) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 1153019920428040206) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056427) (lf 1153052355886841966) (lf 2056427) (lf 2056427)) (node (lf 3227993) (lf 140752254009472) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4764803079) (lf 878297595318222876) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 9297915703657241051164) (lf 11879686285) (lf 11879686285)) (node (lf 52232775721031) (lf 6936615357632695353352) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 8560081965106489327636) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 1144021520219095098) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7379481350381815316524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 1044949471886901256) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099733975230) (lf 7305676355290286866468) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14832345229) (lf 125354795368476) (lf 14832345229) (lf 14832345229)) (node (lf 68723839311901) (lf 9150621005030519259220) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241507) (lf 120957688709162) (lf 15638241507) (lf 15638241507)) (node (lf 3195173) (lf 990910677089189936) (lf 3195173) (lf 3195173))) (node (node (lf 6912548903) (lf 138551351017536) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 1153019921904435236) (lf 56630687899719) (lf 56630687899719)) (node (lf 1648386740300070958) (lf 1044913185855111182) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3162479))) (node (node (node (lf 9740205152082650513412) (lf 1144021518340046878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 9298167906335885885470) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348821) (lf 792708304429383688) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956283609) (lf 999920073488187412) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10671562903) (lf 1135017070347386952) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 9371954890327439704108) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 765690011374141454) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067261) (lf 990900780679086116) (lf 17249067261) (lf 17249067261))) (node (node (lf 53330676293663) (lf 105564391079976) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 891787497708085256) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076843046387410583718) (lf 120958896668732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375413) (lf 999913479102775356) (lf 3375413) (lf 3375413))) (node (node (lf 89464347826477860678582308) (lf 139653010145376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745223) (lf 1044933531652653104) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927441) (lf 8560054940210190172174) (lf 16040927441) (lf 16040927441)) (lf 3473785)))) (node (node (node (node (lf 1161947396767268868) (lf 13087653934) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 129204361732267) (lf 8486258962213521129496) (lf 129204361732267) (lf 129204361732267)) (node (lf 1044953874766045320) (lf 130855843815534) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2023651) (lf 8781623034677966864398) (lf 2023651) (lf 2023651))) (node (node (lf 148436083138566) (lf 1116999921515298860) (lf 148436083138566) (lf 148436083138566)) (node (lf 106114751783085) (lf 9150368779262130241576) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762043093) (lf 9445471630853560107016) (lf 136903762043093) (lf 136903762043093)) (node (lf 9372081034554964132026) (lf 114361020842016) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 101715094446217) (lf 1117018065000661092) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 9371972905825460846638) (lf 12953526425) (lf 12953526425)) (node (lf 53332690018337) (lf 90169349013536) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 936852087995072554) (lf 3514795) (lf 3514795))) (node (node (lf 29139809902627) (lf 136350985551916) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325179) (lf 127555362455656) (lf 17114325179) (lf 17114325179)) (node (lf 15638257833) (lf 1044953870201847896) (lf 15638257833) (lf 15638257833)) (node (lf 3211591) (lf 8560262136579375169606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 878300893584719896) (lf 2483200005) (lf 2483200005)) (node (lf 11879686315) (lf 8412616101106624823320) (lf 11879686315) (lf 11879686315)) (node (lf 12544308436063486623764) (lf 891789701160681480) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566517) (lf 8560027921910960783380) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 1026927929504596020) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 8412724196293774934056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903761928345) (lf 990895281241817096) (lf 136903761928345) (lf 136903761928345)) (node (lf 16980353213) (lf 127557308317728) (lf 16980353213) (lf 16980353213))) (node (node (lf 102265185861778) (lf 123155503644696) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738222026805) (lf 9371954901322555981888) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214430691536) (lf 114360216289316) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195157) (lf 8560136023695180660784) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 116560715481146) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118384) (lf 16577593376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2072811) (lf 6493920524759159963662) (lf 2072811) (lf 2072811)) (node (lf 3277151) (lf 999920078051590232) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11208302727) (lf 1008913529384468508) (lf 11208302727) (lf 11208302727)) (node (lf 12684992653) (lf 8412499009715336232988) (lf 12684992653) (lf 12684992653)) (node (lf 119311441748167) (lf 8781289765007005958152) (lf 119311441748167) (lf 119311441748167)) (node (lf 974951) (lf 8191201126827155750932) (lf 974951) (lf 974951))) (node (node (lf 117110136316053) (lf 1008913531800387648) (lf 117110136316053) (lf 117110136316053)) (node (lf 516119) (lf 9150368781461153497132) (lf 516119) (lf 516119)) (node (lf 139103322218709) (lf 8781623031379431981064) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841401) (lf 936845490522554404) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 121508719730837) (lf 139648446742556) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 9372063005305799114848) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547813) (lf 846773496364630064) (lf 16443547813) (lf 16443547813)) (node (lf 3375401) (lf 999920075367235632) (lf 3375401) (lf 3375401))) (node (node (lf 11745419427) (lf 138551887888456) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 114361223168042) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 6493992582353198022670) (lf 16040911023) (lf 16040911023)) (lf 3285391))) (node (node (node (lf 110512261111943) (lf 878304193193394216) (lf 110512261111943) (lf 110512261111943)) (node (lf 7010555477762724118670) (lf 7379472340983537303592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769431) (lf 972852292208558088) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 792723697592205344) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671546503) (lf 1026937276360065108) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452702) (lf 114358739894286) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 17249067233) (lf 120960239042596) (lf 17249067233) (lf 17249067233))) (node (node (lf 53330676293657) (lf 123156577386536) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401632412) (lf 1071955126732570632) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500755045) (lf 1153024868096147516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506485) (lf 990910677894496316) (lf 3506485) (lf 3506485))) (node (node (lf 97318121808009) (lf 136354877866086) (lf 97318121808009) (lf 97318121808009)) (node (lf 5973286921) (lf 972880885618245692) (lf 5973286921) (lf 5973286921)) (node (lf 1908913) (lf 936845489046159374) (lf 1908913) (lf 1908913)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 6641602569237720039448) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15705260226) (lf 135804586000478) (lf 15705260226) (lf 15705260226)) (node (lf 2056371) (lf 8781695092272004923406) (lf 2056371) (lf 2056371))) (node (node (lf 10604372102) (lf 900827139535339566) (lf 10604372102) (lf 10604372102)) (node (lf 106114751766697) (lf 7084387486198430908456) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709622509721) (lf 7969759126551875895304) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249050875) (lf 1071953475719790624) (lf 17249050875) (lf 17249050875))) (node (node (lf 828746454143238280) (lf 1135033563021803622) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 108861046964256) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211529) (lf 990900781081739306) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 105564793733166) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 140749501988992) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 127558113919080) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342663) (lf 120960776274008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 954870333587488792) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 9150539907251877609496) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237781) (lf 999876092217769992) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980582645) (lf 936842190913880084) (lf 16980582645) (lf 16980582645))) (node (node (lf 83417800140907063963435012) (lf 1144021519816441908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 9371972902526925963304) (lf 103916265447573) (lf 103916265447573)) (node (lf 9150562459341049888920) (lf 936857583271591944) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 70927023595583) (lf 1044953867785797664) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 119859250970770) (lf 92369446043676) (lf 119859250970770) (lf 119859250970770)) (node (lf 68723570860085) (lf 9150611991234194735176) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 1044925282899525668) (lf 15369789603) (lf 15369789603)) (node (lf 3490073) (lf 7969885249331675054128) (lf 3490073) (lf 3490073))) (node (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231119024) (lf 806241101328810020) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876141) (lf 765690004797390862) (lf 1876141) (lf 1876141)) (node (lf 3514795) (lf 8781650096957661364312) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 1144021518205829148) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060971) (lf 9150593952646429409308) (lf 61026184060971) (lf 61026184060971)) (node (lf 118211661586583) (lf 7305577260705321746440) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 972891878654148628) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309074) (lf 1135014321366990912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 7084387488397454164012) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 1153042460013756424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023808577) (lf 8781442902787499622436) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52229017165839) (lf 102265185058846) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 9371981942711529554020) (lf 103916399599773) (lf 103916399599773)) (node (lf 108203214782563847118798886) (lf 120958091362352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195179) (lf 8560289146082511536176) (lf 3195179) (lf 3195179))) (node (node (lf 15503515783) (lf 139652204838996) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 846775148047990832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140203773485231) (lf 990882087504740366) (lf 140203773485231) (lf 140203773485231)) (lf 3359091))) (node (node (node (lf 756688309476966532) (lf 1026927928699289640) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8781505959783715618958) (lf 8486276985408123666472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769429) (lf 1071931485487104008) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523849851) (lf 1044925280483049504) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143619751945) (lf 1144030866671910996) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639541) (lf 9297969756748374245422) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 1044913188271620110) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224751841) (lf 1153035864823037988) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10625756967207516225564) (lf 138549740404776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 16577036320) (lf 4362592303) (lf 4362592303)) (node (lf 66527500754985) (lf 999907978323411014) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 999920076172542012) (lf 3359035) (lf 3359035))) (node (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 1071960077420576828) (lf 128107132035271) (lf 128107132035271)) (node (lf 17248886993) (lf 8781442890692871716878) (lf 17248886993) (lf 17248886993)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 15302418532) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 9297933715856727310360) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1153052358504087662) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 120956211429396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1035935128356700206) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 9150449844055423057960) (lf 434227) (lf 434227)) (node (lf 136904298930389) (lf 6936768480020026228744) (lf 136904298930389) (lf 136904298930389)) (node (lf 17249050869) (lf 1044938474622779424) (lf 17249050869) (lf 17249050869))) (node (node (lf 972878684850651272) (lf 85772107743256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105016045559979) (lf 9298194943326812946490) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890961617) (lf 122055186694176) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 8560262121186212380714) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 126455514972206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862469153) (lf 891811142040076302) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835670185) (lf 1071978766501003358) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539285) (lf 1153040265822339160) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 1116999920173121560) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 6641584557038233780252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 5460875831733246869512) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549861) (lf 936845489448812564) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371656237060) (lf 1008913531397734458) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 9298275998224501112872) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853203) (lf 8560181037701221892104) (lf 14832853203) (lf 14832853203)) (node (lf 141304358756543) (lf 130856648556576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10537312397) (lf 105563585773596) (lf 10537312397) (lf 10537312397)) (node (lf 35738221977645) (lf 9372062992111659581512) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 846770197829746730) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 120960239140912) (lf 3211553) (lf 3211553))) (node (node (lf 8412526040113556504708) (lf 123158187999296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 999897534573559844) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 114358739009550) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457383) (lf 1071984269427851368) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 878300893987373086) (lf 1122313) (lf 1122313)) (node (lf 97318524510351) (lf 9372062967922403770396) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076770979996205891734) (lf 8559955857719852957704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950943320) (lf 1153035863749296148) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 9150449846254446313516) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471708) (lf 9445804897225986129928) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889394241) (lf 8191201135623248773156) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218043535) (lf 94569274638376) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 806222407751811080) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143526599) (lf 1153018271026380848) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178801) (lf 936857586761252924) (lf 3178801) (lf 3178801))) (node (node (lf 57727649128485) (lf 125359358771296) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 114361223217200) (lf 1646665) (lf 1646665)) (node (lf 2105583) (lf 6936741461720796839950) (lf 2105583) (lf 2105583)) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 878297596391964716) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622125) (lf 6641611585233067819048) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865689) (lf 6936714436824497684488) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599019) (lf 891806189405683744) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054144109948558278664) (lf 1135024766928781398) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825541145) (lf 7822320302841473335342) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 738671712144752660) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224555201) (lf 999920074561929252) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 8523341871) (lf 135801498337328) (lf 8523341871) (lf 8523341871)) (node (lf 57731139051561) (lf 118761215590488) (lf 57731139051561) (lf 57731139051561)) (node (lf 3547567) (lf 9445777904215524180028) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034107016) (lf 6420169582758764707864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 1112516664597741638) (lf 128107668971721) (lf 128107668971721)) (node (lf 1153052362061512880) (lf 8781496933888400261134) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 13087522846) (lf 155655) (lf 155655)) (node (lf 1342104577880973346) (lf 6420223625954293252120) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 972891882211819656) (lf 16577691856) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007267) (lf 1071971070053826574) (lf 2007267) (lf 2007267))) (node (node (lf 11544002701) (lf 963877534184423468) (lf 11544002701) (lf 11544002701)) (node (lf 1369129474381430828) (lf 8264925063722461151272) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 103972048137830297449857048) (lf 8191093033839028895752) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114816699) (lf 1153014971685486624) (lf 17114816699) (lf 17114816699))) (node (node (lf 84122774184073) (lf 1135030264486920288) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 9371846805035894243374) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 120956212314132) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162371) (lf 936845490925207594) (lf 3162371) (lf 3162371))) (node (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 17114341567) (lf 135804182691928) (lf 17114341567) (lf 17114341567)) (node (lf 15638257893) (lf 140751448146048) (lf 15638257893) (lf 15638257893)) (node (lf 3293509) (lf 1071971073811923014) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 878294296514854936) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 7822284261949826400280) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 765688911594078216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 936838892378947604) (lf 8121131061) (lf 8121131061))) (node (node (lf 1728659) (lf 954870335466537012) (lf 1728659) (lf 1728659)) (node (lf 1466515) (lf 9150485872852442087464) (lf 1466515) (lf 1466515)) (node (lf 136904298930377) (lf 8781442887394336833544) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549853) (lf 1153030364848504864) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550660243) (lf 105563317338136) (lf 12550660243) (lf 12550660243)) (node (lf 16845856939) (lf 8412724209487914467392) (lf 16845856939) (lf 16845856939)) (node (lf 1153045214564942040) (lf 792723703766319140) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293455) (lf 7305757426680649449520) (lf 3293455) (lf 3293455))) (node (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171377) (lf 114361222987796) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925291) (lf 666610812324053006) (lf 1925291) (lf 1925291)) (node (lf 3277145) (lf 1044957173300133982) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 6641602571436743295004) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 936826796945555464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 8781442893991406600212) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 900827140743299136) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7822203208151649861676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827035) (lf 1071971069651173384) (lf 1827035) (lf 1827035)) (node (lf 9445881518900173848766) (lf 936842191987621924) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14832607389) (lf 126454307012636) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810925) (lf 8486511197877514797142) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789605) (lf 999892585160622122) (lf 15369789605) (lf 15369789605)) (node (lf 3227941) (lf 8191327243009885143088) (lf 3227941) (lf 3227941))) (node (node (lf 6912598055) (lf 139650862661696) (lf 6912598055) (lf 6912598055)) (node (lf 1468229559387750471) (lf 806241101731463210) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 17114718443) (lf 1071934784021987342) (lf 17114718443) (lf 17114718443)) (lf 3211631))) (node (node (node (lf 79791760605869319544422404) (lf 878296496611885096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015105904783) (lf 9371954882630858309662) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106603593) (lf 846751500763136008) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641238745) (lf 1044956069761974292) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429659287) (lf 1144024269602144328) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 8486529189186280128556) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 792711609138413582) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002337) (lf 8560181053094384680996) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 35736342732825) (lf 109962437656616) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971869) (lf 114361222889480) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870068535266164902) (lf 999902480765272124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391797) (lf 1044949475376562236) (lf 3391797) (lf 3391797))) (node (node (lf 89464347826474012186542088) (lf 126459138850916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166964745) (lf 1071955129416925232) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040730801) (lf 8781415869095107444750) (lf 16040730801) (lf 16040730801)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 9150341748868272947224) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794243) (lf 140751448465536) (lf 1794243) (lf 1794243)) (node (lf 2023603) (lf 1044956069359321102) (lf 2023603) (lf 2023603))) (node (node (lf 148437156880390) (lf 1135014320024813612) (lf 148437156880390) (lf 148437156880390)) (node (lf 11879702701) (lf 9297942731852075089960) (lf 11879702701) (lf 11879702701)) (node (lf 119311441764505) (lf 6494019600652427411464) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072701) (lf 972874282441244704) (lf 2072701) (lf 2072701))) (node (node (lf 119307280490633) (lf 1135032463510175844) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711688377) (lf 9150620984139798331438) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 93467883946016) (lf 70925010329633) (lf 70925010329633)) (node (lf 3547567) (lf 990895283523518506) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 138550008840236) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819226783) (lf 135805256433768) (lf 12819226783) (lf 12819226783)) (node (lf 16712016101) (lf 1071975467966120024) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 8781623065464292442182) (lf 3227975) (lf 3227975)))) (node (node (node (lf 172037) (lf 878304192119652376) (lf 172037) (lf 172037)) (node (lf 103915460059301) (lf 9150485864056349065240) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237843) (lf 114358605643784) (lf 121510599237843) (lf 121510599237843)) (node (lf 7852564565) (lf 8781388850795878055956) (lf 7852564565) (lf 7852564565))) (node (node (lf 46731190542357) (lf 1035935128759353396) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 9298167911833444024360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843240136) (lf 8191201120230085984264) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 9445872513900345000124) (lf 130855843250208) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119857371906194) (lf 136349643374616) (lf 119857371906194) (lf 119857371906194)) (node (lf 35738222026797) (lf 8486466154184659615816) (lf 35738222026797) (lf 35738222026797)) (node (lf 1859683) (lf 972867688861466660) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 8781496952580097933360) (lf 3227925) (lf 3227925))) (node (node (lf 125906229469349) (lf 123157785346106) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 135804584968224) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925293) (lf 936830095883141134) (lf 1925293) (lf 1925293)) (node (lf 3293535) (lf 1044956074325377112) (lf 3293535) (lf 3293535)))) (node (node (node (lf 13355786375) (lf 1026927927893983260) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 7084360458003596869660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610110881991) (lf 666607513789169672) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 9445579723841686962196) (lf 974935) (lf 974935))) (node (node (lf 117110136348821) (lf 1026927930309902400) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123072213014) (lf 6862999537914772619308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890928797) (lf 999920072682881032) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841377) (lf 7969786163542802956324) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 121508719730829) (lf 92369580261406) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 9372081019704308629600) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099005867797004452) (lf 891809492638416944) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457321) (lf 1044956071641022512) (lf 3457321) (lf 3457321))) (node (node (lf 15503515811) (lf 139651399532616) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 1044933531249999914) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114718383) (lf 6936714440123032567822) (lf 17114718383) (lf 17114718383)) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 900827139132686376) (lf 92919001325701) (lf 92919001325701)) (node (lf 8781505959783715651750) (lf 7895981175048344272936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348761) (lf 120955406123016) (lf 53332287348761) (lf 53332287348761)) (node (lf 9187586568371679461560) (lf 891802890870751264) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429708439) (lf 1035944475614822484) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 7379508373079091216430) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932668993566) (lf 972855594233561102) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 17249067201) (lf 999913477492162596) (lf 17249067201) (lf 17249067201))) (node (node (lf 10625612834976808796184) (lf 125355600674856) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298010295745849426076) (lf 1153019920025387016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731273498697) (lf 114362497990726) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 8191327249606954909756) (lf 3522869) (lf 3522869))) (node (node (lf 101716168319113) (lf 138553901154406) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028745) (lf 999902483382517820) (lf 7047028745) (lf 7047028745)) (node (lf 2105553) (lf 7969786151448175050766) (lf 2105553) (lf 2105553)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (node (lf 1053944579064430763) (lf 6862963498122637312024) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15101206729) (lf 1112516666208354398) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 792714901499150356) (lf 1859795) (lf 1859795))) (node (node (lf 11678113926) (lf 954870335063883822) (lf 11678113926) (lf 11678113926)) (node (lf 12953460909) (lf 9297996775047603634216) (lf 12953460909) (lf 12953460909)) (node (lf 136903762043081) (lf 990885385637019656) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224768189) (lf 891816085010481184) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 972861642219094152) (lf 1135043458626453624) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 9371810779537410097204) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 13959790624) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227913) (lf 972891880130543658) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 109962840309806) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 140754065391744) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712016073) (lf 130856648802414) (lf 16712016073) (lf 16712016073)) (node (lf 3391829) (lf 999917878491463768) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 12684992683) (lf 8265105198911463276568) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206549) (lf 1044912088491556872) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 990885386442326036) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980732527781374738436) (lf 900827140340645946) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 9150620980841263448104) (lf 101716973625493) (lf 101716973625493)) (node (lf 9150593986187843141784) (lf 7969885227341442498568) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 115457138711704186634747966) (lf 1071975465952673824) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 9150620998433449492552) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772475619) (lf 1071946880663797796) (lf 15772475619) (lf 15772475619)) (node (lf 3522841) (lf 990900781484392496) (lf 3522841) (lf 3522841))) (node (node (lf 8412526040113757855906) (lf 138550948364346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620096901296) (lf 891811143516471332) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2072749) (lf 792711602964267022) (lf 2072749) (lf 2072749)) (node (lf 3391845) (lf 9445804941206451241048) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13355901063) (lf 878294296917508126) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 936830095480487944) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 120960238911508) (lf 2023639) (lf 2023639))) (node (node (lf 7822230218758660702340) (lf 1144021520621748288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 9150422824656682041388) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 8560289124092278980616) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023611969) (lf 9445525689442251440164) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10671546511) (lf 117658348077086) (lf 10671546511) (lf 10671546511)) (node (lf 139100906021037) (lf 9372081021903331885156) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214755541699262988326) (lf 999895883695505456) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244331) (lf 8781650074967428808752) (lf 3244331) (lf 3244331))) (node (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 1112492473865175088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773452463) (lf 8560027918612425900046) (lf 140203773452463) (lf 140203773452463)) (lf 3391859))) (node (node (node (lf 900803497552822404) (lf 1116999921246863400) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959233624260750) (lf 9150359772062875484200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287332377) (lf 1152996279987732488) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615675) (lf 1071946878649925664) (lf 8389615675) (lf 8389615675))) (node (node (lf 48930482233365) (lf 1008923977362178134) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543145) (lf 7822284274044454305838) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 1071934786035892238) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224751809) (lf 990910676283883556) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625756967207516225560) (lf 139649252048936) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341807) (lf 98417297686564) (lf 4228341807) (lf 4228341807)) (node (lf 57731273269289) (lf 1044943974597197894) (lf 57731273269289) (lf 57731273269289)) (node (lf 3350935) (lf 1044956072446328892) (lf 3350935) (lf 3350935))) (node (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 114362498310214) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248886961) (lf 936852086116024334) (lf 17248886961) (lf 17248886961)) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 9371720692151699734552) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 639588122027474952) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1044916484389994516) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 9298023796645367906344) (lf 483379) (lf 483379)) (node (lf 123709622493337) (lf 936845488643506184) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224719037) (lf 1153024867290284064) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10671595667) (lf 92369177608216) (lf 10671595667) (lf 10671595667)) (node (lf 12819341499) (lf 7896107289032050409536) (lf 12819341499) (lf 12819341499)) (node (lf 141302345474265) (lf 127552744914976) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162383) (lf 1044956071238369322) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044026257412) (lf 136351119769646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241696) (lf 114361222938638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9150634525732254580904) (lf 1153043559793819742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359063) (lf 122060556337246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 738671712145571973) (lf 1135014318682636312) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11879686309) (lf 6862945485923151052828) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269653364884) (lf 639585916024897544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 7969786154746709934100) (lf 16980549845) (lf 16980549845))) (node (node (lf 86321931657363) (lf 1026927929907249210) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 9372080988917983051816) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846135515) (lf 8781541966586139164680) (lf 16846135515) (lf 16846135515)) (node (lf 140203773386943) (lf 140752253354016) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684861589) (lf 109961632350236) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977629) (lf 8265105231896812109908) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258211) (lf 891806194103533610) (lf 7047258211) (lf 7047258211)) (node (lf 3244321) (lf 1044949474571255856) (lf 3244321) (lf 3244321))) (node (node (lf 8412526040113757855876) (lf 125357211287616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6778691657) (lf 1044933530847346724) (lf 6778691657) (lf 6778691657)) (node (lf 201219084509286) (lf 972855590743441422) (lf 201219084509286) (lf 201219084509286)) (node (lf 3539303) (lf 1153049062720667752) (lf 3539303) (lf 3539303)))) (node (node (node (lf 40134926082057) (lf 878304192522305566) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221931) (lf 6420241643651337650206) (lf 131403519221931) (lf 131403519221931)) (node (lf 9076798002144061472918) (lf 8781316786604770230280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 990910675210141716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2080579607) (lf 1026930679290298440) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 9298023798844391161900) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 666610819571810318) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 8560136017098110894116) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365592719) (lf 95668786282536) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 806234502379896840) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143297191) (lf 891816089708183612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 8191246184813662093372) (lf 3211569) (lf 3211569))) (node (node (lf 57727112224777) (lf 126458870415456) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973286983) (lf 1112507867028193328) (lf 5973286983) (lf 5973286983)) (node (lf 1958097) (lf 936842190511226894) (lf 1958097) (lf 1958097)) (lf 3408249))) (node (node (node (lf 900812294652502148) (lf 878300894926897196) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622121) (lf 6862972514117985091624) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599003) (lf 114360618139680) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 1144031966183538774) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 8265042160611307880494) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479638) (lf 792714907673296916) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17249018081) (lf 1044956070835716132) (lf 17249018081) (lf 17249018081))) (node (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 108863664783430) (lf 8523341855) (lf 8523341855)) (node (lf 66527500509225) (lf 14765654156) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 972891882009591878) (lf 3178821) (lf 3178821))) (node (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1071965574978715718) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007699) (lf 9445579720543152078862) (lf 1007699) (lf 1007699)) (lf 3178881))))))
set_option maxRecDepth 524288 in
private def p25866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40463289010a017194480550158ca2405251bc651146d403632a900c87b70ee41ed43d387720f4a360c6530d811b2632986c88d87194c361432985460ca2213c3bb084d19be328866e8cd7194433546698ca219a2363c6530d8d19b6328866c858b0a8416245658caa15927e7c6551f9d15a632a85688ac319542b04fc78c623f1a7e6c6551f99158e32a85628acf19542b343d987720f621eac3b907a914ee1de853a83130a940c44fcb8cae3f2a7e2c6571f89116632b845888c3195c230445b8cae116a22fc65708bd183e30790988f3f1bcc3cf50238466408a873c5c321cb13b4871c7cb0f5b1f343d647738f021c5225fc4bf0ee5438601b81810045098613082ea8f9f1ec43e750df8d66170a86ec03d03714346025804d05d51c7601380f900c501fe3bb871c80fb01f4007807e837f011486841b7837e004c0db426b80a609ac04b50db82ae0baa3b9c4bd0c390b3e167877d0ee5436618583aca1af00dc0f881bea197131c0ad90caa1ab078400050d387761052868c0fb07ce018a867c8cd11ae1b4c46950cd8976135a865c12f157f005c04a4abd8d0a0b0a557cabd155e1b4c55f50c984ce0baa860c38521820582863c30d216a0452862c0fb00c5430e4e389bd0da6270a860c2d70759117632b845ca17f0e5c14350b9801e42e285ec513086a135a3ebc7d70c0142ee00c81b8a17300640da50b781ca422a396c41713711c5e38a806b8fda1cb2034c7db0e2e0006035800100d142d617183ac8ec30a2c38b87db0ec11cbe3ed872ea167012404b50b1809200cc03c50af803e1052856c681065142ae1de861ca15306040da50a7861a0eb2852c03b030208c40da47418f9a1d023a9c7530fd61d72851c0a1153942860248094a13f16a410d509d8142131c097509b8cae194c27f509985ba18642b150978e161e1a84ac2a903751a5e34b869f0c39424e0c081b8a1230a9c1528022a11f173404b47638f621d8a044c011011142362d38414a11701e403b8311023142260e281aaa10f0c4408d5039882614022e3c5c708291b16075845a86a7194c1c690388587194c36241a585460d4c16282c3007a06940508022a10b0a8406383070589420e04680630e3f1c7c3f58712888319442538440a10312b4338507f8fb61c5a338c651061e165c338507d857207da83dc6510ce13fae3288feaa0f30c547f5507783223b0a83ac639209d41ce1c386ef07691fee0c882011d850c6e14f831a8ef71dec3be87f70d211fe63fd87f8a0e31944189866aa0df0b8c1da47818fda1e02220c59d088141b63c787db0e451da63f18768a0d702c415747758ff61dd2834c58d20cf072c2b2506581c6106c22450638ca613cc36282e308c1418632885950cd540ce3289032a0bf07d482ec2e10769416e217861ca083192417a9040a0b316643ea479f8ca20c4c31a879ea09f1944189879f8b3219aa3b7c6490c4a111c331904f0f3d1c3e387876e855f0a74157505780ba045282ac6530cf61b023cbc7f30f2d414e8268100a0a30a841ae83030c820b12827c7fb0fb9412e17f864920951d3e3e9874e8ef31de43f0c7e30fc1413638687e685930a84164504b83d2198c824c74f0fa61f92823c5b5037541162d981b8a0870bfc324829d0c4e0644820c663055a40fe3b387dea07b190435747bd8fa61ef23eac6510c760c2433547118e221f54300503ba04a1cca3b3c7f30ecd40e634386c48ee31c443b882cea06f017c62e83e118a93f761678fdd0e6540d60e985cd0acd40ce31a866a8e6b1914163470d8e1a1cd2818c2a30ca61a1c30e502f85420b0a163c2a1058d40b6087807aa05719dc18cc29f063140a62018078a04f064c0f250258ff61e7a139c67b0d8509c613882e104e5408e2d3902183020852807c7850e631f343984aa1883a10f254ec4c1025d0b0615082c0876f1944807411d8caa073c29c8562822f047416b811687670edc16983b295372a8454d86d31539407e188811b05ce07e2378c6f1070e1b121d5c03901050e961d583a505d5407622783d48f871e1c2c1870b8e161f0a80dc24b203300ec04247838fb61e0a80bc0390296020a80ac30f0ce10f5e1dc83d694731944220c3130ce110ee21d8609088107f63028613087107de0fb82d503f928de189866e946b28dc51a8a3908ca28ea809c0cd0879404618a8670a01f0c543374a37946228dc2348a32946311b423a8a30a01b074c2998562a01718dc3344fef87d23fba804c3b900aa008c041811f0129401e3f58752a00b08f40425003808e0232800c02903be01923acc70b0eb13ffe2d084148e971ec43a54ffd9fa6080a3aac7ed0ea93fee021808e9ff3011c7fbc257011d3fd60478fd39fa61d527f9c4c708293fc601881db07c63fbe02280649fdb09541014feb8c6a19b27f4c0131fcf08e40424fe5806207742a0819c9fc70c341da478b8fd61e2a7f0c7450fda1c527efc2cf0eca3f763fd87709fb707b403c4fd9808e023a7ebc1f100f103161c9867b01893f563f5871e9fa71fb439047478fb61d1a373c62b0d25111e20d8446818b194c27b86e70d8902fe05f80c500453f4618681188baf194c2eb8fcf83a615a27e6c1cb0ac53f2e24c8fc49f93116423080e709713f1e177829d032e0cf41564fc581ce116a0d5c5310aa9068e20881a30356008a32ec6490cb9) (q (ReplayFast.packedGroup 6 0x1de636d82fb0cc21de41cf51a78cf60b0a8d1c4bb082946562a9918aa31f14f42c1518b8b061c2c3c9518987261b228b2c51f1ac1401601d9004a1db40e427f83930d8542563a7876a9ed3463c3f84f678266136c7b2c38b0ef93d8e25d85009ec3130426b4f5d8072052c0404f0d804e44ca76cc42f1d3310cc88d4e4b898204ca6fbd0ed0e2502ee84a80ba9ac31a8426a4cab82fa0672512cfd50eb9174628b84d88ab3055404841bf802e01ea0c6c4c702c1018e6b08063232a32aa055d1650829018e6b08559026e0eac03180ab07723d8c8c584c1082a156409b8011153a3d9c09940ab9d32156472580631ec604dc8c58011153a056c7b281591ac200ec26081331eba0f8c02280f5005644cc0df87151ec2021c11c8ed90ab2392c7b184c1026e3c34194877d02fa181426d84d9001a0b2424d849f01562892031d1a31bee010c74c802b0ab204dc6b08e4b01ea3d8c26091891eba0ee4031918b0022003c01d8a9d02663b640a9838b0ba20f741f68f61203a3d940b0914505ae039439182c120fe0184492818d015600322e8ce9901ea010c015908280c70ee426080431d3200ac38a8721229e018c8a28f6107ba3d94289901d089e13fc00b8f6907a6174420a51898ab23a647b180f51bee010c015813707c6018c3898fd50e0e054c54e8011231142760ad909c9fc33f840ce51a587ce06fa0aec15d0129468e6b090171ec515667b18d61202e156285ec4bb029642f28d0c2e702c1467e3949144a33b095c048519b83e206ea8ccc04f07720fe480e51978016080a2accd610ab246560198083028a3d8a8c9c2f50cbd463612c8fd8a2a714dc1ed45599ac2462c00a80111ec615640a284c1153a04cc20a8f6782b21a24846832897d32fa405b4beb89b2135c31f867d0c392fa60038062871b1a1c1c686c28ab332ac8c58011001e00547b18df722a63d746b080431d32392c07a802f17d22fac0a284c1153a04cc0a9838b0e0e1c8c392907f0e82453c03181711ec20f741f78509203a3d9c26b84d902c210bc219868108a218742ac83d8a2a7010c74c8e4b005e35841f191330e2605147ea918d15393da62638f690086023c383825902a63c3409a85010a0e0c9c8a95191898205848c7c38b02653fd612c8ff5208146360a98706a3173d8c8c4cd61230f0514041518582b642828c1c245010946062bd84869ffb09647fe517f845602128bec045004e0fa480990f1226545ee0a98090a2f31f3c39350b7a16e01da8bbc51309a945d6077845ea2e7044c08582ea84c302541308096a2e3109c30e516f860e0b128b6c389065145ae218911aa2d3060411981b8a19309948644261871e09828b3c1412133028409941bf837e01142229098a2cb04cc3448328a2c712ec26a51618146114c213515f8a3e13528aec05100a60baa86dc15921b5456e09981590ef9456688d8414a2af04d48aac38d0d0e0ca28a9c3250ee3146c361474d803206ea088c7710e9a07a2084c11102120baa8a8cfd30121453e1f690c4a29b0ee47ff408d82a602328a5c1550a1a45140b891498e821c928a3c7131faa45128a1c42b228540b601a902ca28b0554046514381ee02da8a0c0a1006a10d408780d2a27f060411381b8a27b0964048513b8d4e10dc26d51398b423fca884d1090c3944de0ef8feea26b03ec0218062a26703d40315131839209ba897c21504320724896c38904e944ae129808ea25300cc04151278496449601d8080a247091404351218c760c2433643c7888a0f1a597c553165d447e18581f4a23b034432380d2878f154c1e3511b8b4a168c30e51198c8a0b2288bc1870a9d44560da81b90a9a0b12889c445079141060be9040a22312fc30e85a50829443e265832702654436832910b8e3e0182884c0a3084d441e0fb8966a1bb00740dc40dba1ba0b1206ac0db00220352882c5a7045a0852881c4c90c391ede3dd87b70a85434e3538699097e434c30e510180120f2a87fc38d0d0e1b2287ec5330ac543ee20e845aa1f317b42a750f784ba408a87ac181043143ce27587ad0f211abe31f86aea1e31e2c38950ef807608f404050ed9faa02327fecffd012543ae0be8202a1d3013c01150ad889e0f4a84cc7130f160f22844d0d100e941960218ff6a083096410150138aa60f2a7e4c3cb14631704400c7cf0f251fce01b81ed00e91fc6050812e84c7098c04b4707808602320c7c0bb031e1c1a3f6c1f100f5156e2ad83d68fd7015404a47e3809e0ee487047db8cae3f223ecc62720811dbe234876e8faf193c83247d38c9a42223dac64720251e6623f8a30835719340d545578c9a155a2aac64d0aa9111e32784468cc31924330465f8c92197a331c6490cc5112632784488d73192c35c46b78c961ada156c29d05590ac614e82b08efb0a8c85647518efa1d4239bc77d0e6d1dde3f187988eb71ddc3ad47298eee1ca2006c7ed00191d163f687448f431ed43d0479b8f6a1e6a39cc7b50e711ee63e987b88f9b1fcc3eb47c58fe61fc23dbc7f30f6d1ec63d888008f4f1f343d347a58fb61e923c7c7db0f1d1c1e3f587068f531fac3e247098fd61ea2300c7d90c010036384800c8e0f1c1c00650818e02420283cc65120f119c63808670a0cf195483350698caa41a2362c4250d8909ce3298272a0c30c4c83050358caa40d2378c6530de1) (ReplayFast.packedGroup 6 0xcc02783f7209a3582659cdff225232ca855c22b0101402611c80809d3f1d1c3ab4dff9bfe3a7a7bdc0c1004537fe6ff8d6c890b110c2424f7380864512388c7110fde1a4a7b5c4151e630eec855428f8086451c8a74209810a0fcc02a91a920121fac1eb81cd071e0a3c10485cd04dd3c460a28f7a9c9f10ac4954dff9ed63dec1078dff1c9e4b147b94e4f808600ac8a78e4f0e263f5411c8245011e3c441298f30a58b083c6ff81450982147426c85b71c9d083e0a284c10106021c0088015153a04cc20a8159041e02aa961c5a9042d4b0631c8668a57f13dc16152518b4e0852899d2bd00c93df611580869c9f00ac0218f7b1d3e3df492887070e4641fc8998f5d1c9d49460a9814524a13df67b583ef1ef94af63898fd522553df62f58f7c84c701241314ffd82fa3ff25a1c049214242dc859477d87121df2313c627207e2d0a95dc0a102594ae633b8690a56f138c08252b58c8e03348b752b3868e065c15652b18c421982957c43509a91d963ba876483d3017c0f4459d8c721672956c1c303c91dee31682ae873f0bec31083310cee1dec1cf52ab8b3228e2313c62705594aa61818641205d3fae37b830f1fd54a9e268852ca54b07b40dc52a38c6a19a2950c67706354a7e1c886c68d7319d435c44eb88d213aa94ec7c50fbd45468a890408ef318843bc529b8cf21ae294cc64715414a5e1828645035e0b1a94ac38507614a4e18482c4a5230c2431d902ea51f05f40cc528d87720eec8fc51d99036008a85bc38f00ee01e48ec90b7021a0724175528b886a12c2944c1d304e941b67fc804720da404a943c3ff2395438e2e290e309d14a168088a3900f94a0e1af83b2812302445128286a50300dc15981ef036942fe11290bea4cb053c932527f828a020293ec0770b3601d293dc17d1fd946f626091bc8d571aac30e5279891a2a8293bc4bb24ed49d6260814724e949de28a8502a4eb0c840985273827a0eaa938d06504ae49be5128284a4db1acc920526580764992935d1490e0d49a601d82470109499e20885d8a4cb091c04051dd87724772518c55304aa28c2931c7a90b81498622184eaa4bf15b44b9525d860e0b0292dc14901014906920808ea40f113c9035259802204ca92bc04f00f149560239012a4a700e4042525181122a72927c41100450976115825ca49b0e2c175524b821e01f2924c4ab2021491e88e843901a5491635989cea4871acc87350bb801e42ea920c7270f9e170a91fc019023a0f5a91ec7930f9e16fa89bc029226d28c651883caa27f00dc89f47d18b821d6e3ad87d0a4770fdc91cc04f07ad48de20b89e0a46b14cc2b0471780ce1c5c05a5233a1e2019a918c213003a04ca917c033010948b602283e91fde43c4809522b828a44a2914c3050581489e0f5817f0369486e12485a7243548962a685470c39439e04a809702a609448735223838a155e2988556a4430554569517f806645fa90fc321042d42be2658323215d43d611990f484bb0974042800f012d48761268086a33f473c023919f0f2943ce1f38045088a43cc1e451cb8a321062826c3ff006641348e5521b83020c8410c5219882616b426d52178a3a48561f98418879701141e552138a2a1062908c39d0a2205e2907c181042548367ef906aa117161c8064d6180ee0f54073908a888f12ec28b8d60859712ec846410581c6111a07ec105059603f27b0c1451ec1482e35985bea41303942805207897613fa902c1e5240741243315201883610b28ffc3b9082927fe15589fea3fb01541ea51fb861a0ec28fcc0e708b947de17182d30235444e0229112a15f42bc099474d801e1d328fac38b065147ce3a68074a3e30cbc4d351ef927e25041df8944a3db147420c51eb895641e26fbc4f715bf0e4c3634ad9829e020256ac1cb00f12b4e0218df700c92b3e5678adf15a60cb456c4acf959e2b5419a8ad0959f0cc41a08ace9eff0f8c7bf4f99998a0fb47cc51e3819a478a8f4c6a509b9438620790e0a3cf077415581a0a3cb03ac01151e38c8e0b1a8f0c70f0c01464e27084468127011c0494b4987de0f8465a4b438c4e464a5a0c7750fdd2cfe1f08d6e946b010c032479988260204009821888ef00f4068446f850e28947ec446b946a1e6423b846f08d62d0a23bcb4108ee2d223ccc47d0f3211cc59f51dfa1a201ea8eec0552039476e02783d4a3b303b40728076a16f01dc03c90b7039245ca8ebc033230547560998f65025d474e0a78241010d47460088082a39f111402383c8a39b169c10c51cb87ee10628e4c77d09b1471e24d8404a38b04cc8e1c01d0431470602283c8a37f003c00b84c1028a10540998a9d010213641c5820f06ae1df28dec321026528de0da81b90b1e1f522cec59d094228da8ddc3e3198146e62e681d30ac546de02f857f0902412a8dac67b09e61bc22cac59503e946ce26381309f8b13cc37886131f891ade0119091039a0baa33fc41d091e117233ec67d0cfe10521bec37d0d6d46c600780190379081612a82048ab70fec027855aa35f189c33151ad8cf20c6a8d5c35b076146a602a8096a0d718ac17c834120d5413602783d5092a01da372c6e50722173c1394b358c4a11f407f904d0cc1171e2e386c296670d9c8424aa788ea1982552cb33154e2a942b68aa296672cd42bd857516652cd659b85711669))) (q (ReplayFast.packedGroup 6 0x4efe3479162a77b077c91652e5a30e13040a28011002a4b9454e5233a3160f2a809c3e9008a077c9199012a7770bfc0f252318982051c91853b98c820b22880c5c10f8e1f243aa878f2202080a9dbd11b26f94ed6359850b088a13ba1e3c3e5078d1f463e890ea90ff21fc0ca8888816b00b409c82ab0169067e155819ea4b7090492d53b39de20f847714b478a1a111420b8b46a763185c22d5243a48635dc1f58d70a4870f841ef8d8c84c7012404a815b0092475c13185f10be6345c6c28d811b0e143c92153af8d6627c29d6d25d00f92b9e5738a730aea2ba29d5c3ff23d94ea634c86a70b623daa9d3c6ad2596126c9d153a58e6a0daa996d32d1c394e8e356935ea7431ab4965849f26bd1aae27a845a8d4b1a949af469b8d361aaa9cfc14726214e760ca87d8a737185c2a7502d809e40b29ccc0431e1906360c68132a6d307b485d81b70fe60aa49b45397885e109a9cac9350ae2251a9c9c7a921bd174635085d0a7230b244bd538f809e0fdc1ea538d85ce0b5408c4b318d662cc29c5c6b703a20baa9c4c0f9085628aa8bdc25922f548c61909230a70f013c1fc807b20e212e29c2d1ff0815442689d84db0d3244229c1c74503314e0620984daa19b1454866537f87f60f529bec6ad0b714dee356915aa6f3448433686370375492e201924aa6ef0ffc7ed537585420a940da525787ee495a8dec14723794dce0ef8caa9ecb428c8b38f6522c54d36150934c85eb1b3417a53718d62430c36a86d713c1481615182a504353e4617f9204997332e41f683e31f153e367c683eb07c23e2a7c6cfaf07be3e4265ecf8d197a0fac1f08cb6997b3e3466583df19793e361f783ed07c63e329b7cc8307be31fa046c08d0a014db6322916ea6d7013c1ec513f83da44fa5b5cb6b16d20baa9b4c0f301794d9e23e8662a107010c8415179a2f2437a1dbc639094a0eda9b2d10302694d8e391878f239d4d8626a905b8866416a65cccc907be32e29afc4c1028e1362985d21900aa0ee401a9091168542de85b90a0a55f1474957516382824c2a0bdc51522c502ee005817b01754d7618b9166a6b7053426e509d828242728f4c14d23d14d662018fd6a6af0e24105826e9f5707849164f879f0e3eaa9aac3bd0306008a0bbc50f073a05da7c3c3e11f0d4d4e0e98566a6a3130409a534f821e10d425c534d86060baa7ebc0371fad3e667cc83eb07de33029a5c05507ae4d268d481d3228d4d1e7a78f370aa63d429a2c6570ca614129a1c6e904e54d0695a82c50c82137299fc383075d4cf61cc8eb0a6773fb43a987cca67303ec07a8e54a66f1c0c1d9533581ee4c22999c51f09b14cc61c386c6a65f112c30e532d88563aca29dc1830a7542661cb87cc848f00ec12345d189761742370c39d0d661b82849c03b0462424a3e6c25504420a1a3dbc13d2131155629887b70aa91ef63de87e48f771f343dd87d2a6571f743315317821a4c5a1b2c36503751fb601b84030fd94ca617182e704dd4c9e0528022a64b0a8415281ba848f091c92d532383520c141b282c0a643154c98141ef83de07ac175531f84d2025a98ec4370c394c6e09f8132a63303941755317856e11da864c023013e43228c9c38904dd3dfe27e8704957f056c55f8134996b3dfc8c98cb4a62b09542e1531382fe436a988c0e5014a2a72987c39d0a1e05d2986c1452617130426d5309827205e292cccc707da3e6a3ccc2350642050c3cc925901014c1e0a284c102614b8626392e0a28f1fac8a391a8a60b051c098530384aa17025a4cb491f0a0f8c6624b3f967e360a980c13d25754bfe1ce828aa2cf13048b352fd873605d297dc049006e424286ec01121b94be615082a503794bde970815082bb01440ae52f58772102440a426180a6098290cc6550cae01541ed515ba43216e23f8c0a122b61fc2979c1b723620a4404b52f1808a4b62977c2a105460dba976c2a7054604ca975c15b01294ba6050813f007a0ae406c51038996440a384c5a70e114b9e20985b8a5cb056405544878cb6121a971c053012d0ace15981b6a5c3028409a52df8c8a40ba308c6050c22153a959c4db09b210bc29551e78cae03bc17551178b4e086487a911688a3039408c40eb81d611428a8c02d23cd453e12c9150873f1b6c1cf4b3586022cd28a1c02f2285189e015914e85eb0bd431351bb8c524aca7bfc3ed1efd464e1ef91ba88cb11948c951ab860646aa553c625154d1f6614e87d89adb08cc6b652c9846e4b2295bc38523f54a6e23292b6a44f00dc913437b86f64a6a911c57124453f1624a8fc4a35f0bd48d751ad86f646b23e9c5710fa54aa60af8391013547ae1ae92a8a1eb169c87a46f58dea47aa8f1c30723c52cce3208b328cff039c33f46c58cae1b12830c63720c14b764fa89c70db627da06dc0db036d4b6e26091fea5b30f8480951418282450296bc0e502c14b5635984eea5a70e0c13a52d186060ed2923c2512045470e0f8807c8e130c848e1812c88ab1c24276445181ce114422a9246a03b0ee480e52a5806e4a92816c3f920594b3e0198080a147050485152cd8d5a4b2a8bbc4bb22ed4b2e260814709b54b262d3831d042d4b1e12680849fb700dc7ed52c5a14242cc8a3c38f04dd35b601b81f10302152c0dc4cb3996635b2788c0f702e132ce7888cb29bff154c12c8b029ac3) (q (ReplayFast.packedGroup 6 0xaac0d0874b0f0e3d4c1e0823909822a742148f66a61705147a94b41a0363b5a18dc6770d222d0418d5027838609ec8134d35839234d2945c2a1060a0baa589c38502c12c461a383391621030e0618734865f0cbc1a1833d162549ee0ed926f83c22efa595c6d51655496e19a925aa3bb0fdc9854709846e1c221cfc373073d46fe00d91bea387087c93d4f69861e4fe2319c0a11ed10ac631982b0853700dc14d444d899211328b0c4c322c12b560ea8ad48e2f009c38b4be9804e2fa25f5c41317d543563418414a11f37dc94f8098a1174f9402a908e9fc314749454f758e4607840344ba3974649ea7b7c3e520d93d7e91d80330b1a495a597c3e5165d3c4607a94149e07131c0a9812e9dff0fcc8ee4ef9809e3f5a2a4c403238515162a285489dbb049410c4e9b80523f8451a418f831e018a726c2390b4e021420a8013025608626fcc39d1965063e0c78f749acf419438f8bf0995f0ff48f64bf187de43525f7c5cd2115063e0c78df9041e359a0c7c18f195e48ac6b3418f9df23d7c0238bef1ede0f7c74d802b01f6431484187150e26054c0358781214639342158d670782051454e9127013a063c76e4bef8a3a2fbc7b08d6697df14742608bf117de3bfc20a80151ace05149d480809dff10bc2198bf117de446a77ccef9028a359a77cc4c11dfe3be40994eff89823bc41dc84150d120ca49f98ef98022461c6b34ef18772423202bc057014a0f540778a9c86cb0d940dc4ee78b9e0e443614edf8022005c03c4e2d8032004c03c4dd784e20e2410c4d35871e479a595c6cd0da62caa644d26f011d2f062868f10977f2efc7168eff202e34d25dfcd35177e32249158efe977f375c1ee8d351de22f045df83e307da3b9c77c8eff1ceb0ee40a284c10a3a113420a91bf17d614dc1eb4dd7805e39d469a8edf1e063bfc0a29129191203d4a098dd7282b055484154139a6a444e0a2921d041d43c61f38045222643c438e53b180b22cda8dcd1fd00aa0f5c3f5809701de4ec48dc5411886a147426bc4c10282135a2e9c5d303a62cda191c4cb06454cce3509332a81f095c143540d898e47fa7e9cfd3040d502e1268ad8a8133d740a593a8a80f1d8c1434edf9dbe34d20a1c14321953b7e76f8eff280b053c90e4edf9dbe405c77f4edf9dbe3bfa975d2eb02b62afc02991930131472610580989dbf38b476f84bb280a39d49159187028a3224008808701ea04cc097891d0716045c11c85132391501609c8e74a807056c28154018a22266a9ffc033258d4ff63f5841909ea47f29d4d3a909b14fee024809aa193073c29c85648e730604864413b855e04ec39c876ca7f31c042c7866aa7ef12ac89053f5855a42540f342b185e602c415846698b1219a483d860705aa158a3ddc64d0a621eea9f9c38b15394fc636689c4a7df4dc44f253ed87c241b29f5c097071e02529f4c38707021a329f3c04905ba0b6c15190f504de025a9f2c05507ad43ae7e990eaa267076c89953e385ba0b440fd93df171944ce0219132a7c3077c0ee8b62a7bf0a94150803b049606d29eec259178d4f6e2d091a2a33715045da429b854a0a842a5919a84ef09dc14d52058b4e48129eccfed174709543a9c75305092e665d1825504ae2e625e8cbfb03ba2eda5d1cba304a62f429ebc04322554f5611b91cd854a0a8c8e650d78492152c86b53d3872e204a9e8c1db043e25725e4c225043e2f229e7c2dd05b60a941518213043216a413a53cb8b4e4f2a9e6c2a30542269c4d5833513894f2e15282a3047208629e4c17d033f00b40cf50e9806643a2116c2a5054608b48e650e9854a0a9c1dc90e8a78705149184abf898e2afa9cbc14724614c6e2548118a5df12a408d525b8c5a4ae20a4c149075548f61268080a46313049765197829e1ab412692eea1ef034c18380d88a931524888432381420c8c98d44858aa215d424283daa1e703bc22d5013a32e02da59bc5370ac508a61149230889b11349cb4a1f8d66287a2c0cb3704c6160480990171985404e2c093c29643088c87547f18aa64bc4359923c8f1b0c3408d4581a02643cc2c090f71a81160659b87f10b0200e492d45818fe22cdc8798d7f057208ec01583e3078616ec131814d0d5a17b41b884090752360c6c3855325e22c843c982990a7a1c2c3c685810cb635f23f8c7f12027401459b901720251fc66bf81ff0fe22cda905c14324392cde59b920b20252cde9e28b36a027404c776520ba00a2cde1318d17185e340c2f6917d1b051e361318c2f1b064bc43c987cf0f1a1e041f4855317022e0c59b853d0a9a151c25f83c1085245946c3920b1b0216cc8bb4b3784c630bc6c183e90aa60f0c2dd8409047e17c40db8d870faa2c8459b8aa4a72f029c9cb5341860e4d02979c15b0135112e289844b21d92ce6263815b0a012cde2b38561023a0b5430380da964308fc356937d0b464bcc2b087d5166e2ce455286db05322c82879d0131a591e460ad850689d31e443d684e8a02743cc809918b8072460a809d3c51d564f148c580311cae03d480993c78bda3e829e2c245028a021a8c5c263048a021c0a28cc2a1e74f0c1f185ed1b0615042a981df23164bc23f8c4c102821fc48518141213a3d940a984d91b0210d428490f31af94f0e1318c2e92f725ec92e8920a5c3056c97053bd80524ef29e0c0a12635) (ReplayFast.packedGroup 6 0x276a15fc30702c60eb2146c163060e0e0c1d6425f8d9a295a0b1c163057e031c802925c839f0c1c52d416382c63ca412f80c1018e4aec09992b7079e103c26384c904c63f2c0e785fb0bee10220e7c2a1243201540e783da84bf058c95a830720a20464254825f02a2098626084d484bf0c1c08c8163022a01cc23192b5058a191431d925d04c2097c79489b7031609e414689e884c3058c12f81370bda0d2c13083a51b290986794916704c10d2e14b813706950e96183931b26810d2e87780810196497219bc17f03710afe87783ab24b9098609b816304be0c1c130925d022a046487784031b29098609b8f29060e0a8406083ab14e62e2c13041cf839e0e920b1c25f1e524ad418389b1205e42144eb816303160a64149829704f23f6c85d8f6913ba0afc2d9834a857f24fc4a084791291058e4eb8f29052e0a4c18389b1205e4214877818b058a0a6412f8279256a046c23182bf0bee17e495b89dd09563da48f78a3f02c6254419b8954947f261c19b89ae93bb27a451f8a41148a27744c18337135929164c68337136929064c9833712f128fe4ae833712c527ae0e18f90857f4ad433c89e906961bec15f49e9926a250449c894913bb070c9dd82ff0c4a480a4ebc307136240bc84290ef04be17b46b449b18c0619144d880c701823ca418382a114e609869a692bb04c20f3a4d8c299052e3ca418382a124ba26c44dbcab114890d2e1a589b7066e263a1a5c34b067625f2082c4e7020926c67e8811503da00dc76b8edf1fb60e1485d823d14a125664f289d709ce25620b1c1631a2d097e2b5825f0cf31c043ea43cf870a063212fcf29060e097c32282c5210a17c415fd2b72575097e794825f05260a5c4f48299079e15ac95a82a12176437455280cb018e0afc0dc935521de00840bf8ab913d619e438191fb149215ac19c8fdb219247dc24a83d48cf327744d886d30ad619e451f8a41149a294c17f85750c4a11d43308a590fba04743fc85bb06f928fe14b8a3f19660cdc4c44a3f874a1bec51f4ab98ca60e1c9a64aa5852e097c5588aa4956f1b4c36c8b5695630c1c162860305424adc1d2817f1a992a961838115052e097c14c90dd1e5200dc0428a510259078e17f81e3209219824f4c29313d12a5e1c1865503a64d324f4cf29136a0a5c4f4898c94e70e1495d49e993d208044cf49e993d22524794825f13d20a5c90790ef066e34f24f4c3cf210a19144f44a5b818e04521e7c299079d290e0638150879f0a5c12f83cf002600f46a643cf8a7a097c86e90bb079e15ac95a8307054206e49aa8021148612a408c82bf149312a4381841723f614b4295840505ca45848884a4384be14f40dc817f21ba3ca452192b71492031c0428a51a6a20542524c53d148b43740964a4384be4ad415083a50c06421437d90ef147f13745c543cf879e15f42bc8972879f272c2bd896686730f3c552425f860e40bc303860324ba031c8f5929125be15ac79482a114864d341d2838704be0a6419c85e10ac50ce619c8a3f163629645a88b5316aa0cdc3668cb2947f3cb44f44339867232cc51f857124bd28fe4f6857b15721b3455d43cf879e15bc2be8579156d0f3e1e785730aee2aca1e7cab10afe2d4212fc29924ba031c183902f0c0e032c8f5929125be15ac95a8a3f0aca158c1dc829704be14e464e83cf148a2ba4539857f15c529164c0857d12b928fe14b808115ce28fc8ad8d6494870b847954a3f947e15b42bd8a42947f2bac524833b15ad0ce65228339069628fc2bd8a50948b2a5c19b8a450af6296a54bcb1d0ae22a5a796c57512dd3cae2f891fa831b063409641cf839e075464e4f2987020c1c8fd85f1075915562de85549487290c53a834b15713c9e22288189d97014c04a4e8985fe1dba71ccfcb07ae11826a6c307058a045432292a4993b032c7bd47738c424ae2046c08d1d11019e0ef854100ce1dcc1e0459586261652046c063011a3cac6a691ed1e5102366a68f2907ba018c1ff808d193935366a68ecb1e4e38e4795901707da32746b080629d970f7c71cc063011a32746a6922b1e5537a62e7826e97af0f7c8cf408d9e563534046818f0056083c6f48155210603ec07a8f291c72147421a814b1eba16dc26e408d9d963c9c5eb8bd51e5a023473ac3f31ce93cb625d851517ae2f54a04408d9e5200ac28a84bb041e05147b08de909b2010c89a863f0e262a847ea808c9d9701746a68ecb0bd63cb2765cc9d1e5e1e5403f913720363b2a797d2f10bbe3cba961c1552339097e12f92c2a83701cc188859b052207eaa0cc4170809505e29a8022a8271a0c36053f9829a4dea925c1f124954fce0e482748d7b1af41c78502a75339b48938d10a6e7169c10b41a1805201820cdc1a1000a066a937d30b1da249bc642530ba6163d3c0ed8cd0a61707740ef8ca2a2eb13d48ba50eb80524dca7d6c5110a1e3eb27b5c6c500460f44078845e8a73073c29c81889eb715f47a9c195177d3d0e17082d303e5357680b8ebe9953094c895821f21d51a6634c85ad0d4e3daa104c03904112d067a18d5d1ea632a45a085eb1eb547468e88a9ca39f0f7c8e74f539ea648ac6ae5173886645da7b3c01d02693b5e03e8079009a45ca724c421083e04ca5a0d01b1682077c76b4b41968249cc724802b07de4c2c04380830022487410e85411966)))) (q (q (ReplayFast.packedGroup 6 0x276414f86770c56193c20d87110dce084e29782131289078e365857503c627bc2ee923483c70bfc31081e30cc21f7c3e284af067609ec4d98a9713250a36026805b034e06cc0c680230c8a0a8429a80a702524562130c941126a252c13089491276250c95c929d051914d60b1812d07463b2c9a643a980b601340c681b3035e01e2109c0a70c3a132c35d8161026106360b1812d07460d6c1a6801700920632026c3a102c604b41d183a906361ddc02d864506b20d341ae832b060e0a8439a91e323d2164c29a8019009a01248688ab90cae18342a785e304ea084c2aa4593877a17a42a7453580b60c1c39a80c10196008c29a86450b26153a2aac7db0aa9164e02d83070e6a030406580230b26164471643a182c60d641ad92ce825b0c1c0b183a1057204644ab831b00b60d641ad834d06ba26bc1c289ad002e04b24d6d125036601e425183ff135926be183895b02c60d6c1ac83a1224a0ae408c895706360d341ae83b5031a005c76f9377094626b626e8d7e930b0eec26c843e92b7098c35b83b487430a841838163069a0d6c02d87350182032c1d083b505ca0de24acc68d1e610e861d082630319255e02d830712ad0c6e02d83070e060c6c4abc1af0532164c82f431b82c60d6c1a6830705420c6c06580c106f20c1c0b1870306360ae402d864505ca183487c83b492a32d244b3494f8d9a25da18dc3070e06058c1ad834d022a0464254831a909f152c2fe431b8636131c76f813286370c6c76f812c8fdf0e0c14983b48fb734c46aa821f1a891dde02d86451ed11dce1c382c280df00dc03743cf8db2261a1bcd2bb27820f3c86d840f06f11ade1c2838327f515564c2898f12fa261c30184af13221fbc27085548cf31f843bb865d051a48042b581f714dd14b6296818503a2084a301c6d90d9e2bb2296c185249e0862257c98f12fa1dcc4c643a5874a2b22213ca9904022a421e8cac9158a0e961df8ac686370e145898263076906260198ad880df07ac19b405b82c60d641ad835d25ce016c9bd82bd09b1016e0c482a1060e058c1ae834d06b60d640378ab900b64b9c9e081330262005c1c291e7269a13fc3018161058e098c87a83b5012e17741374189860e058c1ae835900de1c0c9fb8189023214b40a482b90bbe17cc2f5841703ea16e459b87da8313058c1ae8359069a0d6c9738189070a04c20c4c4a900b6043c037816306b20c1c9a686090c060a640c482c6857b0c1c066849f0231062601b90bb00f1016e037816306ba0d6418381150572016c2dc85a30b4e062202dc307022a03340b1835927f20ae40a4806f074a07cc02d85e9076a0e0c9648c331aaa35149e88d3080b7016c0b18307022a0d6406693f90292365202dc06f02c60c1c08a82b9074a07cc1ae8359127e32741a680cd057a030408d8ab9054215ac33c831b0ad64b9c172838507460f441c1805a87a315ac97385df0b722cdc88d83390932109a02dc5fd0132168402d85d90d1a0f442ae91708637058c1ae83590ad619e40378307022a03341a693f90292030408d8ab906b64d3430483b50cae12bc2f7831a874b0c1c08a80cd02c60d649fc8149018201bc55c835d06b60d341d085ed0be60a649a686790cae19546c1833925de0c6e2049219074901be0b18359060e01bc18d82b902fe4a9408a431b80de058c1ac835b23c64dec90e81cf8be635fa037c06f02c60d741ac893f06b60d341958307109e19e40e7895126f6045406580c105720c6c1e7837980a61ada18dc2e10c1249bc4ba896912e625b44b1894f0c4a1b641bc831a92ab30a46ac81df1a4d25460e78307128f033408a41cf80de058c1ac81cf23c605fc01b81b8928b1fd43f787e10eea25148d689f513ca25dc14689d4928b26d44b189ad051a26ba3edc3391b290e961e787db0749073e0b18359060e0b841ad83b50bde073a35bc2e105d21ada49fc4110b711ade35b8096909f0c1c17085e907691f6e9738502839f48749bd8d7e80df0b843ed806f039d1f6e18387db23c603340f581148fb7058c1ac829905c20d6c040830726f60ed42f78d7e8c131c0c1da41cf8532058c18383b5022a17a483e416382c60c1c0e782e1075917ee272837f0d710cee19d92b88ad3213c0114261928218944a4425f84c2097c52a45558ff20dea282d04903cf0bfc0e181e689c70bfc81342bf84f627aa146c2ff154d098636c86cf14b9073e15f838502c63ca495a8307039e104c098813516664214063801107660464322925d22be290c2aa824b21b9073e15f838515723ca495a8307051a2ccc84280c7039e046430486070c76191492e80370ad20984521855509c6098401b8505009e0fe403c450588f20ffc24c850506963e7a271c4e307fe100c24c850506963e9a271c03709c515a60b193368aab06a404244e3895e3b7c03c8135009e131c3ed44798ad6159419c428d851a3ca415f8385060e4aec1628645256a11e48f7428d851a3ca415f8385060e4aec16286450c0e187c92e818b20a211e455c81630b7206a41d98119022a17741fc8569128a24e44a68935128e4e540e1855488f3058c99b8137057e0e1479492bb02c60ecc15f838515723ca409b91b324ba0c1c08a8037026e020c18382c50c0e182409b9341025a005c2f485dd0ac638e41d2cd93069725641a5895b09c2255a1a5c4e309ca) (q (ReplayFast.packedGroup 6 0x32c0f181a3035a0b7416d82750676067c0f182a52476068c2b5804105ba0b6c06582750c2a17bc90293df0d8630045e58bb717a2069a19dc553133906b616e82db04ea06b2152c1e3034615ac02082dd05b6032c13a819f0c2a182c16882a516ba17bc90281e10d8619ac5d283a315220de454684170da62a1a152c1e30346010416e82db019609d415281e1240a0e8c4af42a583c6068c2b582dd05b6032c13a819f0c2a182c1688b6d04ae17bc361866b16de07ce1bc84171336267c36989a283c7032c0cf85eb0c1d068e0cf81a30bd62e820d6d2051731068e0d1819f035a17ac5b441ad8346067c2f580430196306413693e30319068e0cf923b034617ac0d641b3895619b20d6c2dd05b6032c13a8c1917422fec5df9205179e470c3ac87271ff1068e020803703c601b62da93748083067c06582dd05a207640f981b303f648ec19d8041033e032c0f982d105ba06cc0fd923b03ea00dc16d82750c160a9415381ad082e01b403983ff24d2068c33783a306b60e8460891d9133e11fc49143a18aa62dfa18dcbe70aa62f620d6c04105a20b740d981fb03ea032c0f982db04ea067c1d0831b035a4f3c1d1cb9917ce4f745cd431ba47600dc97c822f17320c6a1d0c0cb03e6067c30585ef20e20de2020c19f019607cc16882dd036607ec91d81f503b20b6c13a860b054617bc87a907100820cec18d8b9906f30de41d08ac5160a16d42b68b00874315bc2b98acd0b6a2c2a1bccb0315962c3c2da857916110c6e16e82db04ea2f9c5cd8bd9178e0f846ff404185a20b6c0cf85ef0366182c83880cb05460b740fa90f503e607ec91d803703b209d420b806d00822f9c5cd8be517b22f1c2a9825906b5010616882db075e185436182dd04ea2e6418d835b008230745fa8399218501062a9804117390d6e44e909086772f9418dcc1917420c6c5fd41b38bd6067a0d1c2a505460a9c9e781a30435067e0d9819e83e71634307419f97ba032c606819f03b22e7c12b8c890086011c5b38bf721d22e020d9c0cb033e0b74168833b036607ca19dcbdd181a0b7416d804906762e049e5803304de2034848433b84a209549028bcc83c700dc992419f97ba078c0cf8b6703b60a6e5dc81b3a0362e020cfcc050196078c5ee81b3033e2e7c14d8bb90bd2303c16d86150d860124606833b06f22f3412a835b17010de660782db05a20a849ea83af00c60e6415588a3162e0b2c3598c0886b70b7416d82d1232e4f2c01983b5060e09bc4499090833f032c0f18bdd0366303419d82dd05b6022c12b8275180a032c60685e9053648146078bb9179a05f47f687570eaa1d1c3e390df0b8630240cf84290856300c20191770b6616dc1e8419fa40a2f340be80a90c16186c150819f032a2b0457885b7087a2bd428986cf15e5067e0cf8063232e2e0219dcba7067630120d9c1b318150cee80b8b8083c7078c5ee431b808e09b612b8c8883c7032c60681e30bd2302c1368bcd27962e02136c0cb0bd2183c365860b05ba0b6c16882a3054207fc12a826f14fa29fc5348a8b0b6e16d45478a890c520cd433b856f0ada1a445418a8d0fea1c0433784ad09421da45408a0720d62a120f1c0cb0c2a0b7416d82d10d8630345ee8c0f03c609bc5e68255034e29a45dc8249075e0c6c03141e3981e2f7416d82d105460a849ea91cd075e018c2db839903832a4c54a8335153d069e06582dd05b607fc12a91c304de29a454890070b6e1d7454786d10505032e30c860b05ba0b442ed81c103c617842ef85dd2796069c80d81fb17ba19ac5e68c0b031a2ee4065856517ee44dc38a874521d614f40d740cb8382078c2f085db05a20b740fd81630bbe07040f185e120362ee42ed8bdd031a302c2ee82d10c1619ac16e81fb034e4f2c065805506b6025a065c029179a2f7416e82db173e032c136833a86b717340d7433ba2662a242bc8a8c86370e64540430787320e745d44213831a06ba0f1c5df03c6070487485db0426022c2ef8c0b17ee032c0d98047191101064068c8900824242040c27905a20b6c1d78c1b01022fca109c1c10bb6177c109428d904a098636a8820842709e401982dd05a22e7c60580492122406c0d981f51011078e2f08bdc8383177c5c041b3854a0a840ec81dd177200dc82381b4835f25cc4b8856d12dd069e2ef8b66831b49ec16e82db05a20b7c5b581dd16bd058e30c860b27be153a08dca2f082e28ea065c2a50546094484f8b9f04a62f32060cbed182602061cc93cc80b713f41c980ef0586184c230404d80b601340b1835b069a0c1c15081150196030404085f3180e0de2066c9e113c61b344f2408182c60d641ad804d060e045406580810572030406680a90236118c02d831b0eee0d341ae8b8b034e1f6c4c18937131e25f44c68987031a1894619833b0fea1f8433c865d09320fbc4c041a786b20d34296934d07064b220c6c98f079e263202dc04d0636058c1ad835d060e251c26e404d82c60d6c1a6804d003e103c099404d82c60e8418d835d009a4d7c5c5404d860e058c195835d069a0d6c1ac805b0eee0c6c09683a30742013415c8119031a069c0d9802326b2118c0d7818b0d96017432282a1269a07041d484a309320fe426e828d04c23654257864903c625d44b4896b12c6188420d829f0cee4ae41098710895f1b2c4f989b513a6) (ReplayFast.packedGroup 6 0x11a4900413b816604ea336c6d924b5192625e8544846b08d456c462386060c2c0dd461b802a021230cc6950d3a3cc230ac14f046a021a306c18504ca4942305cf4321b1180e32082c4884f087c21345ff83b600a41b545e38e3e41922e1c541195513e627c90f28b1b16347e641ab838e16f40d54593818e4972073c0e71c7115961ba87788abf0e6411282868aab013c1fd807a8a6b04f406543a3874628d2297c1471c95028e051803d029a0ae421880d88a5b012487044c38986105226ed00d24a112be9f5826e894b104c89d916a88fb00cc7b5447583c249c2235c2570d661712224c0590abe0f5a216c553084f09543e843d1847249421e7c25522010ea61258f5c87471c7c04743a18ea6470a1bcc239245d0dae0218a350e3e3fda1adc04f07f23f6a19dc7cf21bd0c6e9fe91b8860f00f439c4171869211d4059817085bf059c057847d0db61de41668b34854b0c3c335429b871e4c62116c4a12581084e24e92c0840b18e418a84a50cd907e631c848d0cd907ce26284fe83c70d9c81e41b3806a01da081c0e102050416273837f020a1ae43d087fc835f0c540d941ad8c764a4a0d3c63b06120b1a0d1c6230902198a078c0f123c9067e31c849d0cd90406070841b0162112481d8100831b18e493c41718c560abc3b6870f0f361fdc21685ff0d25058e1108204819700e4804408187e60f5a038d26b02e10106040807100822f942f58bdc808301c4020821d239a032c10f8bcf0bd62f32065c0cb00e22efc2f58bb88197406c06585eb1701032e5c6807180e2058c0658041043a47345d9901b16f1058e0408b7b20362ed2065c2db0102010410e91cd05ba15ac038829b0bbe09bc30780cb1722058c91d90b316fe2dc42a9804725b2200498141638ad601c414d85df01962e4412a8b770bde2e54168860b0cd60b6c30a86c30102010410e91cd05ba09bc15182a103f62d640db81e10b66109c54686cd151d032e2b582d10c1617bc33582db0c2a177c3618081008208748e682dd04de0a8c91781fb20362f0c5e2818d04aa109c54686b30cb61b4c5de8bbb0a322a1a038c081008208748e680cb00e22f7410f8bcc819702040208bc917aa088c5e340718ad60b442f782db0c2a177c3618081008208748e682dd04de183c0c581f505460a841da836b0b6601c406583a280e30a840388193032e29f2065c56b0bbe183c04082d105ba062c0fa860b0bde19ac16d8041043a473413790b327c206ba040c5f30082185430582dd05b60b4416f80810bda17842f8822d0c1e3034361866b181e2f346058bb904462e0403191d702922d9c0fc8bab174e04540ef80f5141a284450785bd0daa281c1498a088103062c0408b80818301548fe858b07b501b62b88f52808301042f9806c80e30b44305866b15122bec5858b0d16121b542ba8c1a80db01b402091d7170101b60368b81008217b4065860f0082186430582dd05a201c433580c1031643e40fc85f3048a302c2a08ae681830104040c5f320362ee2038c5f1008101b62f980418196067c2f5808100e230642f78c1d05a2182c33582db0c2a1b0c0d180410c320b7403690b327ce09bc5e181f50a9e47349ea81dd08f216dc1d7841703c501b604080cb00e22ffc0cf85eb183217bc168860b0cd6183c0d182dd16da07ec0f083e90182105c03640c1867216d4536406d810201c406581a3033e17ac60c8b6d03c20b4416e81fb0bde3074305866b05b61854361860f008218640f98097001e01b45e1854f0a822b9c5568ab30b6e2ada040c0cb033e17ac307804124764f9420b81f3235101c616882db033e17bc1da85eb0c1619ac065860f0346010416e82a302c6003c04b826f21ea47349ea81f50b6a16dc0408339042600d4305861b05be105c1ff807108ba10f423580c082c70b4416d819f0bde0ed42f5860b0cd6185406586c30346010430c82dd02c642cc02493e704de153c84891cd27aa20742db81ad183615045e2416385a20b6c0cf85ef076a17ac305866b0c2a032c361860f03460b740fd806d031a058c20b82a5035e0b44305866b1762306c1ce8a9a82c7068c0cf85eb05a20b740fd806d031a0b6c2f783b50c1619ac065860f05460a840b181a70b6a16cc53a8a7714da0dac567857317e5069e30c82dd060d058e0cf85eb05a2182c2f7866b0c320b749e5816308f2069c60d430788f22e32152c2d105ba067c2f581fb082e0f7430585ef0cd60b6c30a80cb0d86068c2da85b3239a29c453c86030549069e16d86150196067c2f786c30bd6068c5e781a7177d01b60369324854b2f4c60d8c0114622dba0f9c2d105ba067c2f581fb0c1617bc33582db0c2a032c36181a3054609bc9e590f5239a4f540c685b7075e2e540f1ca9b155e1b4436d86dd169906b618388d311aa1b3446b41a38082032c16e82db16f6068c85993cb04dd068e0cf804101962dec16e8b63035a17ac9e5901b17ca451c5da93e1034506b62f5901b23362f920d1cbd906360fa491940418082032c16e82db04ea067c30a860b05a217ac2f792050c1e2f943618b410cd60e8c0f9404185ba0b6c0658275033e185430582d103c6068c2b581ad008217bc361866b03e63072020c0cb033e01040f181a3054a48ec0d682dd05b609d419d8b7f0ad6182c168855315162b2c2f785b50cd62c242bd8b0e8677))) (q (q (ReplayFast.packedGroup 6 0x173c6fb48538c36103c00a83bb003e136442984db0db6214424e8205224218e451fc0d1087926162078639130904fe09e813f02820ec494a838125ed28ee14b83b286a713dc1a94a35802a007c068849f01b115861de83b90ac128964b5881e942321e4472890f1eb622ca507c38304dd28361de83b90b9a3f3a43fc87f0322064c4564881910223924f0c9e112361b5c48349e18dba1b44484491793c2245c36f8906940f18fc21c41a38602068a4f7c9190da2245a139c39304e527a636d882093c31b6c36e890493bb20f436d883093b7289414445618b9615824ecc3bd0772242c833887493af124c279845893a7194c33d8f308adb15b441049b788221ff418587ef0bb126d646c856f11d926ce36688209363238c47286cd11cd25ae4b58808935f101420484a900e9244e1de8021002a28dc31b854e91a3234448a488b911a222c2ba886691a3244c36d88d0935b231c47186db11c9268e208840f061e4fa41d8488180be20fa34dc51d26c111fe23183bb0772208423f846d100647e440c461b8c363664440814711020ef41dd861b172e2e5434d840f09b2268c28e8d869347186c44083bd07762e5c5ca869b081e13641dc8d911b0e145422c83b90c3635ec28a8f271b3d266e1ff8b428637103c18d496b8aea2082447c015003642da281c40f0a06141c24a928c9103223c5a085f31101223e659861b04f20ecc9e98d229103361c30dc61b1d6200548c192c70e8622045a0461b8c36204c3a1c015010a020c8c192828c37223c00d83b90c3608741228239049609345a08cb3072e3a9c63b896b1cf23a1c01583e303b60aac0be9133033237243a18097200e09445904993a0fe189a461c6470591223e00a888f258e32ca447d22f2252230c5a0928327a648bc12585eb2252230c5a083bd1cf225ac76082ab111e153c322880e9307133c064897d893e10ea4b5cd5d1c45223e05481dd0a82223c9918874918700548c1488f855615044564881a7a632ca19ac33511020d1c461433586660cd444749698c8e10f24abc3b916924bd24a4c1e106d51d9681587650ed911ce070830108e6414c330493585ae41ba3d9c04f26fd1eae2838503091211723c4c4c1229913b62d38321046e3d9c10c431b803e04bc1aa813482e70c8411b91c480ff152c6ca854b00fe36842ef8d8280ff01fc2a586ad02e6366c5c78b8d0a7a24d43c492251a12251c90d93a3028e4b2c6a48a9d085210bc0a9831b1b4614846c1431b8a1200bc3598d8309da1eac3d987810e520f0418d894882e7152c03f81731b29252689e8cf48f1336542d28147215d05ce6c18515274501fe2d9854b1b06152c6ca854b1ad224d46848d1f027200bc29e807f0a12147429085151b1a368c6cd842b073605cc67a831b07821e143a0933486370f7418d924282e7152c49a8d091b1a03dc0aa817301271cf40359143000e452a03fc54b171e151c2a68b8d097e24d429e84d509b201fc3c48cf5012625a46bb478996721fd40ad841d2062444400f8a5081270f0c5c78b8d097e13542148d09005e011c3c48aa1087a490c28083bb0782054c16591390efe35246d08fd504b2024a3c4cb8f171a12fc26a8d1f1ad210bc88885f31ab20e5c2f785df1b460ecc6d088d5119a095c367924080ff24d42a58b8f0a8e15345c684bf09aa35a46848d1f0272366c03f842f223617cc3c4850f0bde368a3c4cd691ab20e5c68493ab082a30dc46680f5218e20da03fc4290a9624d4684854d1b1a2a8407b850d00fe490c1f6938f186d01fe2a58d8d126a3424017853d07821e143c487310f4e01fc24184451aee4e3c5f48c36926b255c2d9854b171e15345c689350a8e12fc4b584d50862446c2f984d9029a25242f78d1f1ad235641cb8d8d1b460ecc28888cd082925ae2a5894912d6490c6bb8b8f0a8e15345c68935097e255c6c685210a2a368c6cd8d1f088a428c0a09175221210c491283231ad20e6c2f984b907662c7a4b5c54b171e151c2a68b8d126a12fc4b4c5ab23fd258e26a80cf09b1255e2a58d829293152c2d98b8f171a151c2a68d831b2a12fc9574947854e029c912494588b6503422e4941808e4b6249dc49107b524de68d8d650272341a49ac54b1b291bde37b82a4914710ac72b4711823a43f40dd46b9877a505a232c3110e210b3627087f9204a1ae416684649127134c357480181621db23fec30b053241ca373c6cd0cea1b9a271c57b09c50d761ae86fb06060a4c99f47f7830208bc940404b80964c9a3fac4c728051f867a48e0b04c6332a20fc41f08711f461c2838301311ee63218aa08f43188436c86608ed718b40c882ad212a1daa3cdc701209d1aae07786aa852b0c2c14a83ac8ed709ec95646318c6e3da22a1c2f70a62065431882ad0ed61ee42a1477b897613623bcc6390549171e86a85c68eef457404d476d85e61dea3b4c0b3015e20b2333c631032a4fd21d7c30306b20eba25cc4170b221012088c37503860bdc08844b1897212c4333932e8ea70e64110933a8e7300c46554735a166072496245c38062170a25bc4b120ea12da388c1c905351aee12493b68d2b12949c0455d87f2157491c46558b961c120eac567206a075404b43d38cae19541e94649846e169c846864926f91a4e5a68b4f0db62cb2348c6130c0a1a2c21e84da8cf30b5c16981608cdf) (ReplayFast.packedGroup 6 0x13fc27083c51975037607f8041033e0c3c358861b08220ee436780dd1202036452482a111da237c07084ab24921fbc94685891136176447c890b0b7a119c1e28f8e81c303fc4568a4911be036447680150036007c1dc883901ae11ec05880e10b121664485807b10ea017c62c8c5509260f1447c40e181b223b441c80b105e6237c23d83b9202a124c47c80e113b20f1408083ef1ca5038600a801b0772076403d903681bb19d430d86cf033e192c2078015003e18a406e90810ce229242cb806d106e125c3ea88eb09aa23dc45580d7083602c40d78e6681bb186c367819f061e1ac4325840f002a006c1dc80dd03ca0a7447582050c7207e441b82a50f3623dc27f858910e601ec070890300be0bf41e281c524462d9465d87bf0d6a0b3a14ec041033e0c3c3588021002a0ee406c82a1114e0a7425592490fde4aac94693790b12499c44b887111d223bc2de8195078a3ba214ec0d9114e005400d829d0316065c0ca888510e20a5c2cc807703ed0a7606c830f114e07a424988e9002a007c06b80ff077a00841dc829d10e20a642cc906911de15bc1e28bbf1ca606f43b4928310910a7641a88a70042005400d83b903b2017c0dd807b18fe3d6c1e2858911dd07a641a8021002a006c1dc92ab26f221c403d819500be4dba0f2c8dd01b2236206ec61b0d9e01040cf830f0d62192c1dd83b908520efc46e81e90ad616242cc88e110de071415088a5053a0bc40ca81e511b6124c22e928d22ea0374419886105620dfc7ef41e5832a0bc40e2861b0d9e0efc46e86290cea106c14f870f0ea20ab40f2832b04f24cda150c6510822103c00a801f27ee18ec798868d07020d348d580d303590a7e298864b0f7e18040d5829d053e225445288b705260d3499f41e9877e18a480a92490faa118c2498833114a236c05881e90f3a48020f4c2f3077e1c3c8dd880111060cac51d41af853a150429f91e10561067e358805b0c36233406c88c901fe292446783bf118d016e30d839500b61ac436888cd1236292406c80ff11ca23cc1df890e82cf0eec1dc84f309221162088c5870ac1016e02d882281b300541dd801f040a18e40cf849d01b20c2451f40b38faa243c010801507ba0efc4798639209e06ec50840838b121582036c5970459016e30d83bd07721b7404189e900b602cc42689e10bae3b9c07f89030c0a1a1c480904f117a21cc036833105ee07142b8859711ba0a84102883700be199c4558309019e0b141b282c680b7020c4f484a100b6059c0f48111149203fc0e3411193ae0d4c6fb84950c0a19cc0d78a4901fe16ec088886f11b2237c46d88b70b9618ac20d829f0f762382088c5cb08820efc44d8875121620e447c88bf04fe19342bb81108883225c43888ef106a26d447488b904fe1934088c05f01c204420f4d0610882071c24a8605209d071e4738911077e23d202dc61b0dba0ef41dc89e11132016c1ba88f70c9e07a483090590b324aac8389069120222ac31c8903053a0bbc47581c7077e2374256883701c248320f4c61b13c221cc03682f7038609fc2b585890b1e165c481890111ba0a841e282050aae20dc3df875103d112864f4861b0dba02cc4f0889910c6128443984b700db01b448080ff8b6a03fa25bc27f0c3627841de83bb0ad616242cb890311ba193415082050c7220dc81880df00be22f4088c29f022101b629e8873004200543ea8561037622ac036890289430dd430d86dd077a0ee483090590b324aac8389069120222ac31c8903053a0bbc475864d038e0efc46e84ad094220da059c9e90166087407f893e894341ac06f8fde82cf0eec31c849d01b2214c21c40ffa0c2163c48940b3810627a401080150776006c00f8a4901fe214c42188470b6a15a41df80b3109103fe4f48a49102a03644058817077e16d440e40d98776133c059c639093a10e2041c61b0dba04dc059808311aa04dc00a801f01fe081406c912127ee12b415088dc81ff02a409b861b077a00541dd801f01a24474069912108c61274250848d13c220dc25b88f72062162417c816710e6193c07088bd1206071407f829f06e63f72041c137002a007c04188d70faa295224ac393257d020e09b861b0db60e542078015003e0ee426d80d901a61f5448b891b0ac223440418f8d283226b2041c137002a0ee42548495135a23ec1e280831ae502ce05988d7826e186c46ac8d5122d02ce059813714a600540418d06854323ac2c783bf120102ce09b841101660a844f486510c7606b48578f30816704dc30d840f0166136452988d593de246a059c345026e186c36e88d711aa23c445580b311d523c63b483b9149206bc25592490c3e18dc955856b0b1223c421580b314863e2a478c3b911da229c46c887111de0bbc65c8195038a01749fa48d78db60e5448b88b1015a02cc4ee897d11e11da63b488a7015a20d246ac985093a10ea466c9e111ae235436788cc94ab08140684a53881e0eec26c84db0c72127421e4a518c82274a482c905219d1ed624f87b493df103c00f813306a604ba48dc9ef0db61b5448d4a4d8ca619ec0208f30920b293448486d51209293636f86d7123129261dc8597094e5062522c3910b9e4fca1b2c021002a163c2cc836493d327a430d49d787760ee44eb4a4387760ee445588b5115e22941e289d71151290600d8095012e)) (q (ReplayFast.packedGroup 6 0x16c412801b012e0104329888f12ad016e0e282cf05e2006c04b81c9012a01b40108015003e0ee40f28409080a017423188250dd61bb42e782ad00b612cc0ff81f921ea07d417682cd05e605b640991d902da200a179c2f3119623ec1cf88ba85e7040c418882f073e20f2166c06d0d961ccc39b87750fd24ac446982cd118107e620883bd077640c49ab81f885e301b416fc6ef10490b3e41185e900d90b3633b837306620c6202dc05b07760ee4077845d08c2146c7bf41c5904617c403641c3877a0ee40e181c5101a175c40f42c7802a006c8144101897a040215fc41321d90ab61c88de882e7169c0b942a18d9e0b3214fc2630e690a76312866e85230eec261427b86024d9a132c34505bd086e13292e284030fa451841fd86862c420f4c6cf0bf5079e24587b883cb0724a0d41d78c6a1bda0d1c42309f1067e1c3934280db1a3c0364191852229120b3c5770909044625e92b28203184c22540df87da4e2206ec22522a102ce411806d8c3601b40598021002a006c00f88210db24762059c05b01ba105c059830d095214ac06f829720e618241c2850281bf02cc06e83b9095212e449f40b381662094088815301ba01b402d81a307660c6c02d806d01ba068c0cf907306060ecc3fe841100420854080816708c6037c460888d113e08040f24167882e005400d83b9080e49f420240df80b601b406e81a307661044010819f020241cc18180150ffa06d419582ed02ce044420b83b903ae03842b084090b72017430886f109be079c15080df0322227444885752085064600a801f01ae188413d8191209615d445740df9052222c443888501be1dba0c8c76b04f606442ba8e25107602c447741e7904e21b4433886910d621c41bb820101621d920ebc0dd0b2224fa0d1c7fd082e005400d83b904f20a5c1498075080e10244108809101a202c231856b0b2218844f581931039044606e841700da016c00a801b07720a7c1c387fd13de46ac088829700ea101c20488211012202c40784630ad60d1c8214111870e27bc8d587fd0766067c941834f028e07f40108015036a104410d885710b2216c42e885f04f61fea080c34f13dd037602d840f003e03741858299076a0e141c0813481bb01b402d8101053e202440a8111070e194c0208021002a006c0d1830d1f8a1fbc83981d704f20bac03c80e51042188406e8463093e0a842bf81e7204a0bfc99541e7a0960f8c40c88070fae205a06ec3b901ba17e465a41a38222208431082ff0afe068c0e181e720e60ecc1818803090246dc331827b0fbe1d9c0f441fd89ee14a20f4c32b101e202c3b6835f015a20120f3c279236e200a0d1c621034609e4149882b113a07148db41a38afe0bfc310907307660c0c195819f112220ac240866320861f7c43e876706be1db40568844833f41cc16a85cf14824b4a080c04100da016c059861b03d224640e38911136221ec31081e70fde22840e181a3116a191c080819f10820ed413c91b6834715e41dc81950346210433f898311fe215423883490fb1068e2bc81a300be14120f3c911123215e443d8021002a0c341818623108222d40d1805f1eb606543f2859f0e9e28340f388a083d301b402d83bd077207a416a847903fa016c03683b3065607a418683bd07720b5423c83031042202440e8815101e200c240939c83fb016c18182ed0822008414b8293074e08548aa88091016203440783350ed507a600a801b07721fbc839829700f2020c0f489571042202440e880b101a20542b58621032632d423182be83d30e1c2f393310d86146490981fc80db01b406cc0d9035f03fc5248082832f21fc43a886b032e219a041c81d102a0efc40b406d80b602cc30d840f002a007c04181af055207a448489cf210219c40368841092e135447a80d7016213fc70e850f1cc907a618790730ffa20541c3801500360ee4840859700ea0a9420486050bce1b0a0d7c05b061e03fc0f480b3116a06bc2cb87d48107016c18780ff07ba020c0f481af81fe0104328805b0166104420781c7116a18e40d7895883d3016c14e907281070f7402d830f0fde03fc05981e908520efc0e3889b070e41cc3fe808307620a5c43a890b0656222417885770ed507a61ee805b061e1fbc07f80b303d208140e388ed112e0e1c83987fd01060ec414b887111de0cac44282f10ae21daa0f4c05b061e1fbc0208651016607a4152879b1e620ab42b589a3108220ac413832b20e60bc43b58297105107a615483dd01fe01041878651077a008400a83b90c0a18e40e388ed070e41cc3fe877303d21b0c14b85e7037621c4258887f27650ab6179805b061e1fbc07f80410ca202cc152879b1e6215ac2c489a3065620241568911113641cc3b5829711110ab6179805f0cce0a860e181c511390a7e0598824853b0a5c49f405b80b6204a0fcc6430b71079644688b10042005443b81b504f641da059c0b3104626cc30d41af86060e041a683b0833f104420782e507022562080c3bb0f69037600a801b07720372070c3b9082e471a06ec079197902ce0cf86b1081e005400f80dd016642043388a490b2e01b441f8497120e1f5447984d511fa13fc45980d709c202c473240b381fe0374487819f061e1ac4207801500360ee447283bf016623cc14e85890b3208140fc8907122a21e403d888111fa) (ReplayFast.packedGroup 6 0x6c00f91d901c61a8430d40e3809a042c36f80ee8193013400a80c90b6e0212064c1130192042c40d40c98c36032402686f31041032608980e30c360324020804d0c362dd430c40e38cb2039a064c04d01c6016c0b680c91666206c40986cb009a0bec0b28817101e2a9c40386250fbe04843b38811065a0abc05486a302a1044e02686350226208440d861b00b61b7c40941338c82203a089c69d009903f602d881281cf016c0268a4d1209038e07180410042007c00a801b23b203f4085861b00b6204c402816b009a103c1de83bb0d2e274c84d882501ce2eba085c05b1026013436b8105949a209207ec05b1026013434f86350c361b7c41040e380b601342078021002a006c00f91d525da443c409880523b205ac071880f05de0cfc07e861f0c7e04ec40b40fd8042007c00a801b23b2013420783bd0776274c30e88252136039c0c740e38042007c00a801b23b2013420783bd077619044e9861d104a426c0738c1481670eec503405b809a02cc40b863f01c603f4207801f00b60d44099405b877a0eec082810b0c3a0b4402d410b85b20b941d640fd809a1bec07e4105881e007c340813281fb013402081050c7e274c412810b05320a5c020804d020a18fc4e980fd0c36005407183bd00420eec00f86d31042194407f82051fd6123451b861d03e647ac0cb80d11006039c4078805015a38aa085c81b01fb038c0268021002a0eec14b8299020a133431f843f087228d482291ea81c7013400a801b06c6044c07180410e8603f48fd83b1061601d42f985ed12ad038e071810b0099044e071804d06c60ecc085c6fd103503f61b18411081e0ef41728381070a434c97b40e38216013408286fb0c7e038c207861b027e1b4c18788208193032407e410b809a0d8c05988250dd219ec4498816820b02cc40b40fd8c7e038e1dd84d3087d0316186829a816702cc0268021002a006c00f80fd033e031407191d881df18d441040e38b76013433d865303b20ef41dd80410b96187440f863d0c6a19044b5881d104211fc40787d30f7a46ba062c04d01fa0e1c07791a709be067c05981d9085203148da88071032038c0d785cb1042289474440fd904a01342d9842901de03f440d81af104202cc0ec801500360ee440e80830af6105c082880d021606ac40f858b135d042e082880d085203bc0d788210166207402687bf0ea2138c405829706c24cda082c42901de06bc41080b3103a15ec31281d9009a0a4c1c1835d1fc6203c0c88803056240fc13d40fd8c360134369882101fe075c2cb808281df1bec02640e781de03f2059c429101202cc026819f104a0a6437d879f0b66186c41080830da6166c40d84170bf902ce404804d077a0ee483486fb136d016e16d83ac809b016c404805b032a06a41638015003601d403c84a9095a02cc02687050ac2128c207915f07fe28947d0404d80b6005400d819500ea01e40d484990216044c25684a908c6208c05986cb038a1bbc02680e703d2079417f86610fba1f7c3e2810502e222a415088b4820b23dc484810510c60e141d6832b0dcd05c60b8866d03f222ec4258381069e429a0fcd02525360a8443288c5024221520f4c05b002a006c0ca807500f206a4251881683cb016c00a801b032a01d403c81a9095a20820d4c05b002a006c0ca807901660ee42f485ef0809065605985e90bde255a077c4df09c203bc40c41919012203c0ca881c81fb1394403406d80da095c12a8dde80db37b412c8f0680b7208c03685ef00b503be1dd83b901de1182073c62d0c4222c2070c1c9012d016e16780e703520ee420280fd00b61ac4036840f0042005400d801f01c21c148ec816d0b3a125c26a881909fe138475c40e181fa204c16780e70352200c1dc840900ba101403686cb08221bfc24880e11042206440b862104ca11cc40280a90162203c99192970b71039e02d82cf077a0ee4834804101cd040e138838921e9039e3588411002a006c1dc881f102a255c03b810301ce11942ec880d0b7a3e1a073c81f0d620eec00d83b9100e140c0738819078a139c7c141038772195c328881910420f142b98bfc81fb016c33a86b100da1b2c16783bd077241a4020840f0042005400d801f06161c04381810312ae01dc40f881510424764310857308fe19743ee87f903d203f4403880d1a6a119440c84ff09c2305a081c06d0e061c04185805b0cea1b2c16783bd077241a402081c50042005400d801f081210140d4805d08c6207c41091d910060c043d087dd0fce1fe438681e901fa201c40683851a6a2064270810306f605a440883ad069e201207ec5bd06f9016e03682df00b601b416783bd077241a40e280fd104a1bac376819102da06a4409806d0d96008400a801b003e207c40a882123b2203417d86210ae605940b583751e7e197c4038805072e1f743ba8121254220420d4c3b9035105b601080150036007c0b641a980e6102207ec05b104a01b416783b90dd61bb40c881e5081201cc202805d08c6008400a801b003e208440991d9101a200c17d85650f420cac1a183410fce202c407870d03520c1416080a901f907960c8806d0dda1bac16783bd077241a40e28021002a006c00f81e500ee207c40a882110264764406857308fe3cfc2b2827d06560d141a0880b100a203c0d4859283cb0b3c4ab405b859e))))) (q (q (q (ReplayFast.packedGroup 6 0xe1602183a286ff06742d0927306fe0e0611c8fe91dba021a1bfcf1904463cf40be8fa11fca1d2c7558e570e3603d45f843678d160ca21aec05512764f921a1c08d055636b2085c399059903ae075810b033b0bf46bf40eb86ce1e2407541759b0635f432d8d8681d70d9c2d08d7f23fe00cc755804f27fe13240318175026e04e472b837f01d505d67018eed00620d9c2ad8fa10a8235fc8eb8f3d03ba3aac0d793ff00c608940ce8f9f02aa0e5c2d091ff0992132c60390e90066013c0ba930f02de14241a18fa501e60fe42ae807b2472112430e81f50cca1a741858654833b1cf439d87451faa0674004835c86ff14d41bf40eba4720f6c1fc80eb12890dfe29c837d806a0d1a1b3c5db06cd0dd609c8a4e86cf0dd41bc836686eb0c741ba8ee31e663c4c7c28ea103ba087c1be92ff0bba3e221bec17d043e1d7c3a28fe486f70b541d6437782aa02421bad1d706cd0dce11282231a750d9e18e8d6e865b0cb461b42b384920aca1b2c4290a7a0f021aeceab228a3e7a1a9c50f25f90c7617e831c86a30b2432386a709b50d3e321939b08790d361d98964868714347ca433f87a2004c804431d8bb60c742f08f3c863b35fc7d0901b063a09e41a1431d867e0c721a4c24907650cfe2ee804727fe018c917821d049608e419f81dd1912094c78c433f9dea3b1c1cc8221067d0cb619681dd18490d1e0508022867f011c166c2cd22550c7619f831c86830d040314343866a07dc1e1840912a10cd619a834319890d0614a933d1d190cfe2f0833f0bbe0d021a1c335193e07746404341838e0f0c80d810508122d249379106820b0414850433f8bbe35fa191c32318810cd693d8f3f03be3b32196d27b12a90c8e1128c44863b177c701431ba03635fa18cc71f1fb107a60f487768613446c0b54307895e025a180c43722d50bfe05192e906464c7217ec5a105f713040b542f984924df217bc5750dc50bce14e85b907121a9c13a93f305aa036a178c233204643d4037912c85df094412c90231a8902ee2d280ba85db168c29d42df8b4e08dc90f42db8022475216bc4bd09a90b460a284c1274613642d8808923a90b3e0a282c2859b1c9c12994068597051489342c78aa604fa161c239010d012e2a9804a8563406c76842af82fa3a6a05dc4c502d5001600280ba854303d46824173898205ca14ec5a7046e4df20b9c14702e50a6e28984bb213605ac13385e904c90a66019940a852f0e5c99a4295840a2d041cd808c851b37946f991c31c2909fe2d8869484fb3b6426a427b8d6e0a52134c25523861d6c86f42678d4e45ca132c10122350986356814f0ef5090618182c0842f011c6544215814202ae31980aa837f00440df420b805600c46414205872e37e20b1c2690429012e0238162802b005402541f9802a19220f9c0150b8d07a600a938a81e3005407841e5802a11f20ebc0151939071e00a8ffe838b00547b541c3802a39320d7c015227106ae00a93da8353005418341a5802a15120cfc01525f5065e00a9110832b00541654191802a42420c1c0150cf905c600a91a281570054055416d802a3fca0b5c015082902fe00a80be804700540114165863a099c10b416384b23f2209fc221079d04ee9ae81628267088c8204113a4524eb2085c01521423ffc082c123225103fe397800281fb090456c40ef84463fd2076c2232791039e12a81db043e0e82072c1b9036e060c323861c81c71acc22190e281b3005484640d182963d7426080c9802a028401c87b7025e18cc0b0867901ca03b488e81a501a102f67a2842b1c8102e636886d513e502ce26784cd06e1000e05e8003017102c67b286ad22c502be00a8abd21aa0b0a041c4fb1579013693d804d1ea9016e1f991fc809b07840ef8ed28043082c138401f85ae42d200dcd850b0235ba00ac01f0166006c0d7801b002a032200dc021003e016c026401580420ee400f8417080a005400d840724fa4a3402e859b0ad603f44108819102e020c404862508d202bc0e1827f209502be026804113a61904372801f082e02cc01083b9080a4a9c2c5859b0ad612e407e8891113a226c4348845067e150a010c0b3003e036401088170082013431f89d3010703f4059828d0c35008607e80b30c36008404180ff0161020e00f84170852020a010c4290042013400f80af0dea03260648082815f008400f80af0926038c064842901fa02cc30d881d038e0efc36a88e281c702cc00f804d07760ee433d9062819303f4059861b01630984026863d020902be01084290166007c0d784b48043118c07e801f094e1244254802105f20bec41e4021809a0084057863d103902be07e80b30c36013405786d50b662432057c041009a274c064891080430ef400a801b077200842b5840900ea41a42b6881e804318bc07e804d01c60084058883d0b6e198c41487df0ece3f1a010c0e3015214f40268021002a039c458883d0c8202bc42885b706ce180c16483050371039e07e80b30c361b5407780b30c3603f436a80e681df0104026882d14a22102073c0b3003e01340578825100a203c33d84d103c5038e020804d01c62084073813313a5039e059861b01fa1b5441240e3904218bc07e804d0cc61f7c3b387971f8e0a742db8886819316cc02640b3803e1be4026405b899a02ca00fc05b102603240268021002a) (q (ReplayFast.packedGroup 6 0x3a020c6cd951b120fc4619406780760634033922b048e3ad41f68c72848f0fbc1f58c6c84630fa41f28c6c80cf063413682471b8a31cc03380a90461019e6e28c7300863ad470f80670e3a178c749424784da06341238f5d0296462c1578db7049608e46d984f31b690abe10e82af08ea092c11c8c6109e6318a157c21d18ca4ea411c854103be0abc73d424780ce091c6db8dbf1b4e30fc015842b01f22fc438a8781078215041658db2848f091c2ae8554848f3a3c6328e170086009c38e842b0e2a1c4c3c08fd50782023c2a0825104b239b48118e7a80cf09e403342319eba462c74990650bfe1c845df87550462091c09d8e8284db48ac0c6cd1f1a320fac68f8ce1031a308c2f9855d1a2106366708d191a3e16ec2f98d1104ae41b468a804f24760fdc1ea923f031a00d423382710bde348c334826c88cf06540e2418d8aa2338468882570b7633ec215802f0a8634342498afd0bde0634691826d8cb62c1211ec3eb07de30c211ac04308ce419201dceab1a2e405c7568ea91b7a386c01d8e8d046a134c63542359d5a36f47468033046a39c4125927e846b095c01681dd09e639fc11a8063044a0aac136828500124e0c3af403b9c36158401d823d24fd15867548ead23ae31ac1f880431ce200b40ef80650e263f54047825104b239fc115927f002644122aec1e100560daa269c1e107e2134a2adc5ef19a91556639901b280a10542aa455783ba15042c290970781019e2f98e1718ca3a4c6db8e8f005e0e341f880430856406c0338e6c8aab30fc6278c6718c203b4631427384e613fa2a2c42b005e34ac2a081dd07821e1c38585850cb617bc6bd45438a8207743e183c08a7f35fc2f98d548a7735bc2f98d4e8a7349541e38cf283af06040eb90a88a631f3c16f40ed8a8203b223fc0330902013c0f8847e84ef130413b43d98b7e0f64277450581a2390a1d3c033046249fa13bc14509b108ee0f6803700ea046411d81ed04c60b5416983a70fee09da113c1ed006e44fc113936d2151140e6958d4f1aee13cc69f40ed81da04ca27ccee509e63c52076ce9f01d913ce0ee84f2848f3a741238e1e89ef174c0b540db830208cc2d3829d0b721a9c06d44f382fa087c9ec44e783c2134a272cdd301ce3782259c4b304ae094c79242c5858a03ec07c8e20858b398c07a8eb6837304747e68563037606e416a864704920b12271d2e709a9138601d81812046102408192c708fb11f488a44d3804e0daa268cd65044a34c2267c14523a10dd61d98374899b096489e817d1fa5132611c8058833b08dc14e819d0c1a43f202cc5a70032016410c912d24a1130e2d382390b7106f611990f5204645a40de860d07124a2a220c15b0fd50e2e0a284c1048a02240978e4b0716061a10ac4c1028208520a1c0bb02b6050c2638abf013203648b642b789820504220916284ff052c13f8f5c835300f481181bd056e06a216dc4c1028a461c16d84d886a704e41a944919eb20964785448b8446453a227c145098211342278513281a46fc84d915317d511c601480271c5d116e1558a1487f312248fe425b8d62144c9034161a4ea46f412d80e902c10e36245848501f2385a193c6c508b6132409742df84b2437a0c3c3290d120fe2055c4c70155061602c90fc81ff03fc3ab4131871a04d200ed3d5046e169c16f8321043200740c2818704ea4b4c17282d3071e4d9435493a50b710296098812f063e0294248427b809209ec2388074802b060487a8037064e00544a381ef22d112fe0258d3a897b367469991c31a8d12e601b81ef00e912de2d7816a8967379412a8e14896309a46c344af877e066a20fc25304ae352a069d11d083e034a256c0eb0bf912962d38237225d128e80891211472402c8f944a191463e5224cc25304ae3c8224ad0230927040c944449183de4372246c13917810a3e015828e891703ec242ce8f194203d471f443f872e10fa17fc0a126aa0bfa14bc50d052d12060f8855488ff060484990a50f320df49b641e587f61ecc91c853903c911f616a8274865b49ec196447b883a476a23cc1f712b911ce77682ab1cad11c635b90a688d346541e344678e3e1c7222ec13913fd116607b9339198103c600e80f088af0fec77c43d9888615441ec444b82aa3dcc8a483528893504c360868502d51106252816a887f03d4984442d83a6464a19fc33f00d9106e9c9875c882b130406c44118556340a207d0ff253e4dca204c10327e50fe61b3816a85ff4e5c17f43cf843e10b2078c01101e10ee680583b885a3169c16841638b52058a176c54705d907e621a935a83d7010434c419da7aa07e2075c0eb20360672096c03705ce0b540f59227025a4222078c42501e10f1618181b6870f0e1c4e640f181e211821dec4d512c64a621ddc4bf01b10ee63ea8a39036d0e861d08fa48763299c53286cd14c50eb622b92088747430c9b893ef0dbe27d21d0cf9f0a1e3aaa1cfc94b12861b7449e401f803e3f4205cd2dd01724fc44e1439592ea253c4b94393872602ba1c3c9cb0d9a273a12fc25f12950cf63498b2b16961b44594432fa6e24b7218ec31d066647c218ec9a5067a26aa0dec181046606f20fec31d159e07f458a833316310c761ca832f159d03ae17e831d1f021e242ed80ea86ff087c39c40eb81d6330c0ce920b1dda45342f0837f00c5) (ReplayFast.packedGroup 6 0x196c35986e2827717bc09d8d4f1aee35d46bd92c30a1a0e7432d86b30e4e1ec4371413b82ce3dbc09d416782ce3562103d2430be616ec28a819504e217bc1038d4f1aee35ec12b839d0a22196c57c8aff202a48da103c20704ae3dbca008da2840f12fc6ac41cb823a008c0e28425017f145425d811d0c1e05ac59b853705aa0b840e58beb23be02fc9c6413b89ce366a04fc0050076027c2f9813b19de17ac60f8ce319ce076c0fb8cf509e60fc46728967032a105c679850d12d904ee2f9813b1862091c11e81ed8bd6363209dc5eb0be607b407d81f7027600a410383ed282a134a103c1f70a2a484c2f783dd0bfe25545a0851112d904ee2dd8bbf1a4e04ec0f08257032a09c44af41ed8bd630a46128c3709e61054613413b851e34ca04fc0050076027c2f585bb027633bc6738ce319ea07b49c7923b07ee48fc2a883eb0062150c2158cdf084e00d42338ce483db33d40ee8cef19d60f941e78ce50a8211a40ca8cf2827704ec6c68d531a5e07742798d430b4e07b496d8d7083db095c7fc87270ec6075e144839d0bde364209dc5bb0276075c0f6804f07ee48fc1be41ed8276105428141d783ae2efc6ac8d772476154426080d9084e35220ebc5bb03ae095c0f681dd040e48ec2a883eb0a82160c93187c0840f3404921854483db34ac67e83eb24760fdc07b84c123fe2cdc2e9938d1445075e67f8d271a9e03dc016842b07d615049c783c108861e143d384830a2206ce2f78b4082770f7c0b38bbf1ab23fe427387211b361d5425d813a81ff1d5407f4167a33e3dbc0258d57032a34ea09dc0d901ff470c6a440e584463ff204fc5f30009005607b842b00e5001601d8ced1afa03946a88005185e003602180ff20c9001604f8ced1aa2095c00a85bb08ae35bc7fc87210eaa00146b68d41001a0ae486b400d8276018a002c7810eaa01ac6be84571ade0f7c6768047006e07c46a88d0301ee10ac01783c10a7a35b40028d4104e2081c006892302ce0c5c04e852e813f35446be8ced1a5a027c61781758086419407d802903b6442a04fcd2d1aa200546be8ced02ea027c8ce87210e4a1d543a091c31a82075c6b783fb009e06540d98d8101e605dc03341d7813e4674390875523863504391878f0e4e1d8c3c0803104ae0f7c8e78d81097642fc031814d0d5a0a741b284da82eb34b46768d5104ae35f42dd81751a8209c410f8979042e453c6b781551b0216bca0641759a5a340c07b8ced1aa216ec215801d00c604e415580030e563f5496181951b0104ce1f69082821b010c12c8107811e03fe4c9872281cb00ec2f68014813f054c851407382720aac07f8132802b33b45c08d7d170616ec6c180e507d6043401b81071aa2095c8368d6f009e00540398271095a1a844d084c102820bfc26c893900c61c0c1a2899480e7013c01b87e321ea408c119809f071210240eb84b8802b354401b8d831afa0fac5c08b831a0603dc215801504e2265c491899900e60edc0b386ad12be267c9cf935f0aea046415e899d05aa1c420b3c063072e007c4ca40158fc643d41928014821b360c6be83eb19da30bc206802b01f6420c49481532146045a083c0e519da08d40278b8117061fcc0b38107021a0df4851916702fe49320b3c04f0fe616ec11d8d03005e35f4215804f0fe603cc11f803703da360c1f585bb00c6089c09c8d4104b2080c1e0853d254a17c40db9369023a361c0ba84a3256a01ac2888b4515521e8c0b34203827210ac3c387850eb21cc48a180030016080c199820684774e7c11d42359b0635f41f58ced1ade495402387950e52012c04792471a81079683280fb1ee901a6034872281cb360c6768d7d1a5a0fac2a0803101ca35440ee84f31a8206546c081552586143439087270e4a1e0438587ad078213ac2c240e59a5a00c46c185411afa0fac6768b811706039403186ad048605cc6a0825902fa0adc3568d7d1a0610ac1e087870eb2081c18b92cd028e39244b4836e81cb00c46c185411afa0fac0728d4101da04cc68187570f060f0421480b081cb35f42f881951b0e05d46c085110736055435986e308aa1ffa01dc03b01ca17ac75541a587da17fa072c03b0aaa0f9c2f593c51d52039463583ed0469039613f803301ca069423f926509020514988811905a619e498383290d021a420d2c033028a40240f240e586a200cc9e28dbd1d1a095c5d58bad0b7605c43d984530abe07c423f92651cfe09c403182210176092c0d280e50749157e7388195281639fc031817d0ea63ac428b82d086a30d4413fc0d117562eb413f817086a316ec9e28dbd1d1a095c754855f0066386ca058063028a13048938351201239c413882ab15dd157e1ee83fb04690f9e1f385548abb43343bd863f154209ca1f3c5eb1b7a3aa475085ed1d1a095c1f3803328163fe439387630ab90f9e63583e7046915760318e8d0bd23ac41a0855f0f9a39c46b68e7e846b3a346de8c6b046a405c70d45558bd6345a280c2591a7503be0778d40867f094419f427384e61402273d3631ff1134e6ab85ff1a65091e6a985ff1a5d019e2f48d86807700ec0338ebb1a363acc1f58ebb1b82091c63784d32316157474844d39d76370470e84e7055f17cc74842479d7616ec8948033048e3a8c02783f71ac209b603b923f017d091e92a906d0f2a3a44394917f231a))) (q (ReplayFast.packedGroup 6 0xc049fc408f831a40142f9818d011e0a3407d805d0116118c00a83ed051e027c7cf82591e32169c29a940d022e10ec250840714550a36045846300750a0649484171259023e0c69005050217e4047918b0116118c01d801523ae316c6688c8507d615040b3920b1959023e0458463011d0a06140808b08c600546614281a3ae0636045818c84ff169c11990f520460604897838908f909ee93d895e848f0d7c13d40318062150a11fc0310aad007690d801c819304f4064423b80ba0e3211ac50f0dc108ae9e18e748417177c07541d784a20e120c9c66913bd0636231800482673a4c73693bd1d1504360a28063044e024409c82ab072e0634527406d8076001400a806c81fb0e5c112828080db48ac00985eb202e05146608eeb022e073c72a80251e76024407e879900223c5c0368a9c81230514031822708b901b60a9806c802b00ec00a800480db05148a784cd043a0c5c93f80111c9500861c1837a802b004c00a85eb00410096014804303b64432010d017028a16ec08b81cf0122461c2678087123a004401281531c96082c01081391246018c30a806c8123073c0a2809101fa1e640088025153a392c0a98317021a13340998c92821b04cc6404091839e045c0a2806303ae064c113809118ae043471a422785921904323930c8327018c0a2822b215600440128a9d02a6082c0488139245244644fd89f903262802105c13318ad075e640828f0716065477741cfa672116462b4175943a28641988a16812303dc22e4015802617ac01985bb23ae0244138806d002a49fc0ba821d028a0e5c80b81cf1c4e38d40be914f0ea6055472e85d11cb1073e0a280f7027227f44ca818da6223f420bad40b00c500567668f072816018c80b80151c79024601981452011004e80d801280d300ac1f78948802716ec0098069245607dc0488bbf1be6312c70581db01f60fb400087150eaa0a3411c8f5d022e247a048d22b012237bc624841509c9024691581f7012205d40ee9017022e247c07d80f7187905d6048922b188603ec1f8854102ea36b40b39405011905d61f881df1eba087400087150e8a08e42e18dda812348ac6208dcd01f649ec1f880010e361d8c04894051b9d024684c84151b9501a6009922b031a01a45df809119963d2402181db0052419439087230eaa41fc8e180611e3a03d411c8f5d1cc102462dd809102ea075c64c85a7039e4b6c65e41d7843e453c0aa81ed19ad073e11c85a71eba045c62e80f709821e649c28cb1044a286a048cca5051e027c7aa8195092101a60c68069039e075c2798091192a082c65b8cbd20d9082e2d392da83af328410583ef03be48840f68f46839f320c767927b00560fbc1b5409187de17fa034c18d0122073c03484f3280a405c1f585410982075c0b380d918a1075e06c8c90839f0104018854107d6073c02181df013e0a3c3138ad304b21c540a98781078210ac28284bb0a2a4d140ca94091c65073e01881cf2816053c0a4801118a610ac1e0877f0f322a747ea917b191d073e0468167202e314a048c1cf04ae01a41138091280a31f2048c39703ae0242113c155190e07b628a81e585a205c20ebc221059e31e20e7cc7b013e0a3c12c8ed3032a3b0a034c0fb24f641941f88068831b07dc19a840d1f32259a0b3c03101ee04e4155842b0782403c001408982aa4b0c8a48bc08027475c1228f5d002617cc08b8e05188e38046e8840d1b5e150406f834f039d004e2f991d7048a3d7408b840d0026022472a84591f3224a2044cf5d03ae00a40a28089153a054c0c6816683af103408b8cc518ae03dc2158f990a8228ac1a78a2c802709148eb8eeb1902027c93f825104b2004c8828ec6839f38146238e01081a077c1f880fb1546407c51641a5a3a6462c0a284c1230e133c04380110456392c8ea869123e9063699c83f12105059e6628f992672420a083c0f708b500160028d7f0bd600146ca8cf1011e0bbc6c4803b0b76073c6aa8f6f1ae6041c0c681e51865041e6bf83f72476124c1f58996813f010c083408f800a33c46c48d7f007634c40478d55013e364c0aa92c30a1a1c8c392878f0f5a06948e78c331ae649849c7409f9afe33c46aa809f017f17ac6ca409f9a623dbc2798d731a8a169ca06408f839e001601d8005013e02fc04785f302ce17ac67a4167983e339c67780fb07e20784000871b0f62075c67981670bde33e20ebcc1f19de0fc467381e100021c4c3c592f119d616ec25d8515032a339413882551246257c1d69086811f02fc2f9808f1862354c12b90650e4e1d8c0eb81ec840f254c860899483af07840eb408f8bd602fc2f9808f040e03ec1478d571ace366a103cc37185230d496187270f62059c2f78c3a82cf14340b3408f8b7614540ca82710bd617bc0478c311aa636346c8825720ca07840e5c39d13b5023e2f781cb0086189c3898fd520ca140404741cb985230ec12b9400838b1444243413fa2f24b0a05fc5eb017d04ee29086a4817f17cc01b85bb017e2dcc673813b19ea33bc1f58ceb027e14e43c987cf26421054672413f8aa60fac28a819519ca04fc9d18ce8817f17cc01b85bb017e2e1c6a9813b1b1a35c4921906c82774e3c91d804f07ee072a05fc0370b7604ec9c7923b023a07141fb83d3009e48ec9c785bb08a602fa09dc5f32486081c09d4167873a) (q (ReplayFast.packedGroup 6 0x322c1bc8e7704a63b22115c34f242e3ba480b8e2f068a39da044c22b1cda08ac04485eb177e01a46304089811217ac7378e6d27da2efa115d22b0456321c769827780d20d52115c20b069e147411582772822074435090551c4a38c410283b306a31acc2878b2c8457082c1a7851d005e0d441158f1107de0d562f58bbe84572d841158c7e86a305541a2900318f61c9c3d882770d1e1a8411a8c8c869f00340458ef700da3bea1a2c02f07c63c4219ac1dd14d50cce1c791a104e90cc61ea800f24790afe15f832709fd0cb60ed80fc864f1314341816a803b00746b040818be608e42d383d10992375c0404325984e01a46a443178416363a184c2591a810bfe8be93bd1c4d0b861f4804a84a7094c17042e3841636146a890651ff230bc162d1991add0af61f990ac8563043c01a851d086a17bc1589387205a48ec303858c856306542f780aa854f022c259849084ff0f8402540a7854e029c8818308820700dc081818104fe129476f41f98a3a07e20e8c51d2745040e81181810206008c0e8827481034a2404041f98d5a07e211fc56b047e07dc48f428d9e9a0a345a0428f8b462cdc7e6938d00f50a360aa92d48517099c88d424787de4e62078d0ad203a4ec40b84017802e195c078905b05f614dc040423f83c2077c76741ed99a633446428ca309e6325a0d4ce03016e06a47d181ed042f16047c041ed9afe098c66184411d56149410b80fb2316045c21d84a1146506a605b81ed1afe06a40198eab1e7a10ec25093ff230a48bc89480630a4a085c1238397164907b69398d7e835306a47558cc301f6045c21d84a1125506a66618d7f1e7a3aac0a48063072e03ec1f68001a0363bb411281db00021c6c3b181a8837b0d5455f41a983b60a2a0c6d0f11b0101ae0358755202502de7008f950296063405b91d31af902de13180b71af906368028d7c829735f480d8f951afa3cec7cd8eeb02963c5c073922b1981052e6be8f951dd63aa479d8379047206547ae8117039e052c112861500c5052e7758f3b1982076c7cb8f9b140a07dc7a185e90d8e287c7ce40c9807a06a402881bc816f3bac75490171caa045c0e7809080e316cc4b740579ee61c943a081550a1e015c03880f51c8102ae1ff810f006a10d428e934f1fc21f5407880d681270cb44aa408f8a1e0e74530405782aa4c3a008cd950a8234c2006c00d0022082c75e8057202e082c008800d1c42023c63a804307da024c74a871d0e263f5426093d701b23a12049c5f31d5d023e9158056811344a40a58d6080af0034008820b1a41013625d85ef051900460478463011602ac105800d08c6024c08b808900220bfc7344011801a082c049808908c6045c047801103da0034105809308c6023c08b8089002206940a2912700ae02dc23885eb08c607dc20583ed282a013450540b7801a33645eb8cbe80af0034105809308c6023c08b8089002206940a2912709824b6c77882d10a4202dc1fa80570192022c138800d194e336415e82c502aa2c4c50140b7801a02dc064c47107da010c0069415218a3d5c95e8f22816f317c6458ca719ba336c215865b07d608fa008c145224e00342318cc71cb63bcc064925900560244a05908300223c0a049c08f0416024c05b922f1ac206342d7816c816f00347d14093a456023e10582e304160c5c0478093032a14549d182148127082c049828e813b130406c816b060202c2047c00d0416024c18b8089051e065428a93a3051e13040068c391a1635ac047802707da10ac09c871500d6420c05b8153013a455c93b428f801a30e41478d9c831b00347dd8bd71f25024e006820b1b2e063419584c10416118c06c8215062e024c15885f3001a356c20f8d791a960b861cb822108dd0ac628a909b0bd603640b5832b0be64e3c91d85ef166e07ac2d783b305c20ef40c381fc812700346ce800d1a16055407b8139012612320c6c20b001a0c5c0c68515274635aa0c6c20b062e0034231808b1ad60ac40a3818c862f00346c242ff88c610ec72742e3801a365a162c279011609c400682bd14420e747e1828f19b90af6006825319360a3c79142b1801a36745eb8d78851b14542ae426d8a221cb44de42178a1a3e7a0c6c3f7271e015c3629191064d03260068cc7051e3ea204fc0f701f63082047c0430c4d022623182c501ee317a006c4630116003401d40739cfa3a5c73780ed1d49007689480391ebe0fdc027826c802b0d0404f400d831a005412b80c9001a023c2dd846301160af421d801d00e60a3471b8c5b1ac2406c72882171c5101ce231843b051a395a00ec18d057a0054064800d011e16ec04585a7047200740b6922f199e316c65681390111005600a808b08c60014064800d011e0af472080bd19463c2407b93ff056201cc04642bd8116118c15e8004802b022c2318005001a023c1718f3d193e0e9c00a42e38116118c0028239001a023c91785eb05c504be4ca80d38bde0eca064d273031902ae29a9253027a405c0a491290156028409e80390192034c8fb92d7025d0a3623180f708562664146892a85c7004c651428da71a09d4171822985a60462055c149027a028429a80aa813f0ecc4ca400d851a023c231808b001a0a3c04f8259000a08a415ec2cb002908a67a68f09098e0362097c13d014204bc1b3930082c3058411442b7a6fa) (ReplayFast.packedGroup 6 0x5412b85ef01fe146428e8d99027e364a07fc015242a095c00a801701fe35cc7fc87270ec617bc6cc839d0512077405f40ff83a20052077c015002e062c2f581950a063fe49f680ff0e41005600b8015022235fc1058d8501de35440068d7d05c61c843aa91c3021504466c0820b1b0a03bc6a88d7f0982345c96187210eaa470c06c8d4081df03bc68b410b832a3502077cd7f001a35f45c18b8101de1ab42f893a3028e4b342898111086603f688d82fa81df03f46b7804704163614031810b01dd03f66bf800d1afa2e0c5c0818b01fa018c1038d8102aa0bec1058d850b4e122c6a04207889a0a2ca0640fd841636146bf817306122e0c5c0800d1afa35fc2f88d870486082c6c2844d27464b349d38513086612246c0911b02aa45e42f6937d0e0e153c617853326d5005600b8015040e1c8c83f8eab01fa475c66180432316395c07a81a103be4f1a103c0151d5603f48eb8cc304163e8c7fd8f7304b23e7c26380d91e3103f600a8eab04163e8c0068f951e7a03f4661820725863fe413a4207802a3cf407e8cc30066082c7d182571d561c9c3b190bf258e018a07ec20b002a3e8c12b8eab03b6009483280f50e4e395c3b1814901fa018a00ac145058600549e2820b280a3abc7468e7f00c613cc0be87531d5a17a47584015828a4f14105818b001a501403184c1202e089c00a8f9b1e82396c999839705560dd2034c3b3149d00560459405041609c4036833f26660052025d1192772130a00bc04b002e01a480d810b882a35fa034d01b001a35f46bf8b831702350412d8d510216018c35682490366081c2898069045601fc2d2937c840f345c1058d85001a35f46bf8d8125861c9c3e784c1028e0b7c9998d868217022c105825b04e2406c6a08d8504b2042c6c0832b1aa2022c1038d168217406c6a0825b1aa20884195800d1afa35fc13380691b0601fc2f48d8704ee30bc021810a84ef100c0f8924b1fae15248b7874c80d300346be820b1b0a01a4617827f0589096e80d8d410bda360c80d8d7f001a35f42f88d870416361412c827f1ade0d6c61780431ff649048bc825b1b0109d67cf91991f01005e025901b002d040608082908457416c16b905b244a138a0f2c2df1d7d075e0a48e6a81a3004c01d40ab8e4e1f3c12b90de802f00340458017011f001418b40178416005c6cb82ef0be617bc2f58d551b3236540348c331a36023c6c9919927da35ca047c39d0d66156428787270ec61f3c3d8828905ee11aa00bc5f3002e03441ff808f0416022c2f581031ab234ec13f8d4f01e2058200bc0d10be6023c00b80410bde17ac9f680ab1b45040e1ff82b1020502ae02382570416022c03f8d1f171e0bc41ce8d4908de08849208d690d660be46cd804f82020a2a00bc0d1006e0ffc10585ef0bd602ac5cb8d7b01e2013c00b938e815717ac047851d041602ac0ca80891a7e075c3938ff700121d4c0e88d5e83af34540ca8d3f0ec642649d18d5e815717ac2f780d107fe17cc047820b0116058468a80ab1aea4b0c08187270a6234fa0b0c5eb006e0ffc027938f07a6005e91f80410a3a130417d81eb0046169400b84d481a317cc04780d1185217bc2f58c3b02c2485c61641b38c2e181c2a386ba82c330dc2a9894104fe1e4c19287cf032a11ac61a408f8be617bc1058d210a3a022c6d281610bd606cc6ce808f0a1e05541d9893526622c4c1d88249054a18dc3bc84e28367082c5c98b91097605ec21781ab851605aa0b0c20b1b4a2e4c28e86ad0766023c25d81ea811f34846ad839d011636742878155011e0ccc811841f15f1034610580d10be6356c2f5820b01a236841f7802b03c205842d3823303ae40820b0c20b1b42078420f838481a31474105808b01a201fc06d81ab0bd62e345c785ef0be6058412482f925ce09f20d5c08b0416034403f80db0d421ab42f985eb02c3010c6ac8d491b4635a41cc82210599036e2d38233204243d40c085f305e50346105808b01a2169c119902121ea47341c485f3092a102413a82ed05d20b5406d854d077503462b5805d01a20c942f98d3a81a303442f9806904b2010c6ab926d036503462b5820b011217cc03482e11a9d02261f980f08097022406881611a6217ac0ca8bbf1a4a06ac0258c2483570034697820b1a6e466413f8d2a80970034697820b1a6e34c41f79217009634aa0b0c08901a205840068ef703560d3a0b0c20b250e17ac2f98bbf02c23b4478080691909058628c81e481a30224006820b1a5a3bcc5dc8eeb1dda42f42278ee31ce203448eb8c8105fe17b45df40d19a5a00347758eed028a144c13080631ce23b341cb90bd1c4e04e425d9333076624f2044c0891dda00347758eef04163bcc696808b1ce205540b08ecd25861c943a0822b01a2389a115ce71028a1304905933300c60d4c77a41619dde39c40aa820b1de63bb4696808b23ae09146408f5d0be23dcc7138ef50e4e1c940138f110d66143c3e787410f5a0f741a9927f00c6003c0b0834507b20b7c7624089811234cc2f98d0d02aa0034697820b1a6e34c469392c30e4a1d041158cfd03a234a41a985ef1a7108ae0068d2f282234c2044c5f30116082c0448ed11dfa3c0412b822b190a4ffc1bc8e731db609c4103c155072e081a115cf0104ee3b42044c20b01123c1476a834f242e50147748ee10456)))) (q (q (ReplayFast.packedGroup 6 0x154c4b889e70af615f44f689c907fe41ea047cbbf1e3e3efc13491851f7101be85981d3039a0124850803705da008c0378129096d01be01b82dd05d206d403785ab0c8a440c0b5404f80ae0de42d3804f046e0594306808f214217bc0b58083243609e46ca8d31002236640ee898912ba16cc88f85950171013e2d380570156013c87a40ab80ae0de46bf8d311b2a42cc128854103ba0a143af875d0e8a1e2c7f2819b1aca002415592d91a0e47746b94057801a383c0558de309e6375402b824b19e1015e006805681570034055408b801a022c2f58e0281570de4678408b80da011c2f5800d0b7606a4201804926b23bb404581d9011e2e8c78c408f86f235fa045d0b11afd0206939938c80e70034678406d808e01b40408c9704aa0a1c3af8755238601cc6424081998609e40398c85010230ca039d01b186501b60458cad00da0924039406d811632b40238279190a330c036824d1865022e66183990ab5020611c806d8bd64c2c23c4047808e01b466185ef18de0e7466a4073a03230ca036c21d245e35fc2f78d99073a346a027d0a1025605aa023c00d043a011c0278057a45e33c2027c21d245e01242dd8b89171635fc2f590a121664fac027829f0392169c0b5805703de03a429640579afe09e400881f5223e17bc18989bf1b3216cc04180b8809f012410e922f1afe4fac5c590b3214217ac5c48279009e25942f78d9900ae1f6c00885a712de05ac2d9863101060e5202bc037025a031403a404f809216ec91785eb216636540ee8d31006e01d492b8d7326a6154c4e0830d0bde256a023ccc3043a09e42dd8c330bd640640f680871fd2169c76e80d8808705141138a4680770afc0b54029834a14748e981451efa0b6a012c4130b4616942d69360802f04040d5401585a20bea006c029004a011c00a8017031600340459405202e082c01d851d0a4214540368f711cc63ed47db8139089648ac666403b808e00940a28047004a5014043823905b500a601d8029004a005400b8043008e501480b85eb0be63a4c04680ed1c2d00ee0218029002e05f400a803b2386087c3ab87590e8e1c9c7f290650bd631ca014c025002a022c00b818b008601b4023803b280a405c90b85eb059e318c01493bd1d05010e01280470086082c1678e8480870034021820b1d6d010e01280150a3a011c0ff940505b500ee012922b008d00a60398e18804b011c00a8017005200ec012922f23ae0de4943904d043a3a447408eb9011e3a8c82083cf0eaa3aec3e385f503c9009601d802518dd00ee1058047002a005c04585f30bde17ac01d922f22520de49ff92830b6a09c414a89bf132a1504153403b802a17ac2f785f30416009400b818b19a6328c66a81ed0156169c0b68cce805300940238017001a022c664922f23ae0de49ff820b043a3d1478d8f6d1f62470c01d9007072e1d74a0740258416013c00b800d010200a40728e5f01ea03bc0128f448053013c07f8f730e4641fc00b802900860054072805707ba0ff478890011ccd015e07280dd009e03fc7b987250f5a1d040aa84df0102011c00a810b01e203bc5a081110a1e015c1a9828d026e0234221833082230d1479b40e581ba013c07f81550102010c02380172316052404680e50a6a3c22085c5f31c81037602780ff1ee61c9c3b18081008e005400b8257004a02ac19680f50216052406e40ff8102013c0238015002e03fc0ed8257004a419407a87270ec609e42f78289073a075c14a40ff810204fc07f805d002a005c0c5818f0bd617cc93781f71e9e04442a083ef203a0af40c28aa2831f00542f98f4c827f03fc00a801707ba0ff41f985ff0be604467a793bd1e6d03fe00a804f002e00342f985ef1e8a3ecc0ed82570396419206ec5ef1cd5020600a85eb01de00347d8804f008e005400b818b01163ef406e8fe71fd200e41e880811cd209447c98319048d03be2f9801481bb017404582711ea207dc24c827a809f013c047c20b1d79013e02782af0029013e00b90650e421d548e18e81002a17ac00b8015008e16ec04585ff07ba00ec0148ebb1f563a8c91f8080808f00542f9800d0116023c105801501ba011c5be80411aaa12ec0b585ef009d011e00a804701ba04442f580ff002e062c12b80ef1aca13446ca839708ea30cc8cc846f1ae503be00a804701ba17ac105808901dd04462f5820b1a36344468f808927da345206ec04701fe005406e8d111a26347408885ef1a45044600b822504ae346c1cc82691a1e169c23792db1a29037602380ff0416005406e8d551aae14740aa80f107660a545a0850f0d66298456f8b2c81bb011c07f801501ba063c055810b8bde32ca055c0ab2585037602382570416005c0c58225072e03746c9846f281e35d43af875509823bc425e40f18bde005206ec397002e0894023825706ed011e07f820b002a005c6cb8d5b1a4235ac28e8225072e011c1f985ef0bd603c41d98da51b423674287854115b616d45934047841600546cb8d5b1a4203fc6b58397002e08940c58d79008e042c6ce8155228a1c84391874520fe3fc461c81110bd63684158854101ba342a088c08b04e2093c20f8a5f21822b0a085c20b1b2e06541298d4a81ff082c00a80ff03a2365a07fc01501fe346c688810b242e3452085c0150bd64fb468f40ff802a03fc0e88d5481ff) (q (ReplayFast.packedGroup 6 0xc42a081dd0aa20f041ed878703ce1d2c14e837f1a81019e034800300c603ac040808f009200d40c880e504c606a480b843708622e0c6a88d85223605c46c0809100d634b411b80671a8102463568431086e05340c8824905721aec9d183710e06213a040c08f009200d40c8826301ca087407581a903122e0c15b93a300d6213c38182b9016501ae07581a9086210dc0c8911b056e05c49d1852b0e0617a4059854f056a030c35c40699986000c0319405185d007e0d982b7014615340cb40038006007c640901b185d00860108a0e803f000c040806901220e5c80d8037011e067c0728429009203ac077801f01e20f746818d85027200bc20a8d4104aa03f40f8807b01e601ac3af828681fb2e0c1ee80eb011e01240728b3f08f64f9417d8e99051d03c6078801fa036023c1318415003d03c620a80ef203603942148d03005e04e40758d85170602441cb808f033e0124131832b1a82095417d84130b46169482d814b01ee01ac101873d0ebe1f1c1e080fd1b064cd4908816f0a1214346c381531b024fec81c86bd04de10740e680f081fb17042b8828281e300dc2a581f103764ad432387ed087903be80d8b830152406c01b808f033e012407883470142428c98b931281d348645fc4091a03603ba034d22b1a59007e6a882211a81000e034800301d606a2001c069012248ac001808f01ca10c421b8049006a06445c180fc8007023c1318d51003e023c131819501d6052c07284291a0604e415580f700061cbc39f82971b01007e195818b01ca230c0478263049e03fc1958d031aa235f41558107072e007c56840918656130404880d9071630ba048c4c101b2024480b8c2e8123327c112806903160cac0e7811718ae0244155824f12f501a60408069086a03946178081202e01a6040818b065603a41138115021603a462b82ab02720204195814500d1042e04080e9022a042c195825d25c90456040922b01d303a40404069898201a2040c0eb010103a6617808f04c6450420a841101d103fe1128d5080d34ccc1a0806881d3062c1958373049e30bc0728433272102d6062810d048602d409c8154816b043405a818b011e042c12180f5028a50140318091044e0aac9888115061a0c445278a3d07360e5c0ef80ff01d217dc0c24155a80a018a05ac15505960312030d1c304aa401c3ae832c805b0aac09c802d044a076c07a80070006066439880090e320182003c0f50e921d2c398871b016a001c0d040b780aa439a006c00d016d06a600681a885bb00341a142d7801a0c8a168c00d18990b3e0068df0859b003462142c5801a369a161c00d1b590afe0068dfc857b00346f942b1801a3772157c00d1bc50a9e0068cea854b00346e6429f801a3112148c00d1b950a360068dce851700346204289801a36a2142c00d187d09fe0068dc884fb00346db427b801a33da13bc00d19e909d60068c1e84b7003467c4259801a339a12bc00d16e5094e0068ce4848f00346d84243801a36ba115c00d19e508a60068e12840f00346fa41ff801a379a0f7c00d1b8d07b60068e0c83cb003470841d9801a381a0ebc00d1bf5072e0068db8839300346de41c5801a376a0e1c00d1b6906d60068daa835700346e141a5801a37aa0c7c00d1b7506160068e0482fb00346254165801a37120aac00d1ba105260068ce2827f00346ec412d801a36ca094c00d1ba904460068c48821b0034701410b801a311a080c00d16e103fe0068e0881d300346f640e581d603946bf841501d103c60a08d0281d303940748d4081df023c1318d5081db103c57040e981ca023c1318d5101d203b407784c122c903be0728d851b0e023c1318d17015603b412a8b8101d24b3403184ad0536360420d87cc81db03940478d8504c6345c074814b01da360c2568255088e360428686a107d607fc26080b1259a136c6818063026e00bc07b842b040608841cb806b07821d7c3d19181050503b62f4808f04c6052c0728d8504aa345c07481ff015602c49668d03076603dc2158a2715ee4e34994822904dd019e0be91c30eae1d1c7f28d8304d2019a074c0eb00ba0202072c0eb00ba48ac04040dd897605ac7b185070a2e175419386c2815735441ce8d86811f0034676800d011e02ac701901b001a37447008dbd1bda501480b8daf01ee0432055c00d19da003401980ab1fce377a055c00d01d6023c0ff82711bda381c12a8dbd0156018c1cb8e03228236bc09c814509824ccc1d98a4a818b003467640ab801a380ca028cec811f00348eb8cec811710ac0e24081809e3e8a037c15b23924b82036c04f00da00349158ce680db4eac85090b3242610640a982510a422d04036921917b62f8c5ef93b506761eba036c00d0832148485993ab0b7617ac942806d0fc2130417d80d90b56174c14f833880db4eac20c85210bd64a140208b43006616ec909908f1682356432d83eb167a1acc6ab404f808e01b4037800d1be23cf45f080410b76013c6aa406f801a01b413191d719e101b60238ca30be6330a02bc1c30fd5013e02493eb216600cc1bc899b053e09bc0408074808f01b4023808b009e015c7d08f1909e60c6c7764057809e015c02482790b7642cc14f93eb04de074c91d806f0156262c2f7808f0aa613e2055c5b50b7609e4859804927d609bc0e9923b05aa0a7c2f7808f09f2) (ReplayFast.packedGroup 6 0x484091816b0b4a012c2d685f11f4a14a41d0829303fa069c19e404da2260022018c391015d009e0049113004e169c2d08031241601342f9808d20363b6c7bc8f0f09e63dda026c5eb0061012e8c486c9008f0e4404c4043842e3e8a013c0270063482c031400b80aa002a013c16b0416482c0138f7900523c3c656901b1db617cc073808c80530e040b54027820a002200ecf511e6e3b447a793bd1945004e0278cd280174d241ed400984160024005901b027d002e004800b0086002400e82d1002607bc07a818b005202a402582bf048249749dc922905820b240ff82d30c0a088c1948175048a081c0ed83971411002e004800b002602a400e82d103de03d401382bf008e08a40f2804d03da045c1f6850d0501009e0049123040e00741689127027e076c01482a90026009c054832b000e012c01881fe809b074400540478012079400980a90012002c130851d0099010e0a781e48053002401482bf280a0792014c0090086081c004800b00520792021c009203604fc00e82d103b609e400982ab0016019c4b0401d8012082c019918703c9004e105800903ca405c123400b81d60762004c0650be601cc0048013001650140944013801201ac00e82550085002e023801d00ca002403985bb00d609c4009922f0016010ea0282ae8017076c10f806714d10026021807300d6004c9178047003a16ec1388009051a0ac410f8058801316ec138800904aa088400582c5025a076c1558a6924522b02005c3971586182c8638a691426076c07a8288801300ac0e181b5052203d409c81db044a0aac003802d033606641df800900161c5a039c013203101ae00985bb0a6a1384023801d00d601943cc8073002648bc93d81f70bde08141a6406b80ca17bc00e85a702da06ac3cc81cb002616ec1d9827f07321acc076901900d501b62f5927a80d7072c112812c808f004c91780470509016612a8978808f0074009922f008e0a7c1cb806500e617bc1d9901b02fa07dc14582d70669011e03285eb003a019402381d101a1010e0099252803b007480d82a4803b01942f585bb031601940218013245e0b340fb82bd03be00742a083ef034a132402c83f301a20b3a02cd23f07ae1374551404380865014167404384fa07140c58013011a088c02c82c305ba04e402182ce80b3004c7ae82ce803b48bc9de82cc802701ac02e8013008e01942f5806500d6405c00985bb003a092c11c824d01a20ffc08985ef0766016409681c302ca0f3c0c740598b7609c402c8295132a095414882b1055606d2009c06b00ba019413e82cf00da10041ff801280d716ec11c827104960934032806b025a0a941468291072e0954097406b84720934032806b011a0ac427985eb03ad01ae11c824d00d609f40398065059e0b6c28e801280e717ac032406b80ca01ac0ee81db0bd605f2035c24b04720934032806b04aa070c1cb85eb03ee034c4b2406b8b7608e4138824b00ca257c033c5eb03ed019608681c9202e02d202cc295134d005e022802b072e1d84032400580e6019c062806b04ee082c13d8005002e00dc1ff85f302060964129827104aa01ec1e1855307c22c0c56a8566802f0314105827b000a01ac13b810104ae09d490b8059054e17c412d87f1045612ec00b407b854e02240b0405980ce0314105827b000a01ac13b83ef04b217bc12d807b054e02241f9822b0d660164129827104aa11245834059892a08cc02c83d680f701ac13b820b04f6078403380c507de4bc42a982010f26094c385918f01b501a695192c102f5019e06285f300ce01ac13b406784b201cc0a481dd0a82019c15383e1018a082c13d8553079e094c2c181950f8208ac2f787a900d1019e0398067242e0312035c5eb018901a62df86b304b5019e002820b04f500c6111928e805f000c031806927fe03ac0178069011e012413180e50006018c018919902b6131c979806b265201ec033913101021eac04893a31afd0246263849b0a3606fc0984081898e056c309841d16721dc42834067898e056c024831f255204d4210806680f7127c2478b3880d7023c263815b09d900c66c080eb1b0a00c46968069011e098c6a8802f0006018c6bf84c1028e05cc99984b11a81019e8cc87aa806301a40478b83033e00bc072800300c635fc21784330366065a017c0690006018c07581a9053201a4047826301d6052c0d480670006018c6818d85005e01ac6b783df00621f243ab8b81011e098c6a88b83009213040a381731a824c848e18d831a5a07c42a58037049201ec1598451014901ae0178069011e2e0c13180eb03520124072800300c648e48fe819d083a13049d186ab013610b4982402f80d2023c075806717022e0c0d4804901ca000c031802f1a5a01ac1fd81b3049200dc260814727460bec2d2808107b610740f386ab0149020608e81b9128e008a035c069011e000c031802f1a5a09241ee80eb03521ab46c282631aa2019c681814b01ca35bc20280311ada435c2f4854b0f92350415d8d8725ce095455090df262a36043588790805f0f74034808f01d636141318d5100ce340c0a581a9009203940018063005e0fec6b780310eae470c0b98d40806301a404780f701ca10a4024800300c61e9426093a30a12120c22184451b02056c979930507120372017c3dd1a0600bc2148d83080a))) (q (q (ReplayFast.packedGroup 6 0x12c017802b07522e0c5c08d851f5601fc064815d1b02469404d84350161024e0008d2c8097000468b401f803e012a016c1850222259200dc01b0125002601680088097012c004400b8036002c004408d811a00220cbc01b25d60022009c0090036004a023c047001103a607480088043006c010419380360c1c00440038006002200ec01b003902ae00d80aa80df01bc004405780ae0022064c0c9001106460de8008831f006c507418b803608ea0c4c01b269200220c3c35d0011061600d829482c7058c004417d803644c20bdc01b075d05d63e8800881830304004417380361f6a0b8c21b001105be845800882cf0824004416580362d0205ec01b017905869f2800882bf4fac004415da13a00220add1fd0011056600d934b0011055e90c800882ab4c7c004414f957e00220a6c01b268d052e00d9147001105261078008828f46a4004414580364a0a0a1c26b001104fe865800880a7014c004413d80363d5209cc01b1e9904d600d8e8e8267006c256413180363d62097c01b1e8904b600d8b7c8253006c7a8412180363a4208ec01b1c89046e00d8e46822b006c7a54113803609ba088c01b0765043600d83b48217006c79b410780363cd2082c01b1c75040e00d8f388203006c0fa40ff803607ea024c049001103f600d81f681f7006c76740f98036389207bc01b1cd9026604c8008812b02540044097812e0022079c15b001103c60ab800881df006c6ab40ed8036356a073c01b19fd039600d8d5081c7006c68840e18036354a06ec01b1ab1015602a800881b7249c4dc805f12c9034e00d81331d2903460ea80088197002400d80b3168200140ae8e9301f61444496804320221e349b840c58012006c19b90bb060d0146004801b05ce014418340c38012014c07040bb80360b5482e409180120e4c0188098811302440448d18816f002481a8096816b006c1b692d106dd02ce0048faf1b1a083c6c694051f5d029600491fd27ca46a43f581a309ed00ee28a84bb0075028e6d28d9f0146364200dc5f3014a03ac00d80af001217cc05280eb0036361405a80630be2361c68b839b04c600142f68d8307de2e0c020815b1b02143c56f80b30d662cb459185290a5612a404e8a2901ea340a05ac5f301d617cc00080090176056c05b85f30be235fc9d192cd016a14aa05dc0090fd602de2f980010037006c00440b58012126c1fc40b380120a4c8d440af8fd60022052c5f30001028e6bd8da31a4611142a98b47165d027e004805102ae0252003c4cb000d026e075800c8127017408b8f49090a08fa048c0fb01f233ea047c1430011022607d82a081031104004407b82e2168c05d84bb0a2a426c020808e80d70fdc002402d8142025404c92bb001e0144151838921ee07a2009c1710a2a056c55f87f51d96026410882ac800b0014009802d184d004e10584150025007e34280078b4a05aa002c081000e00bc2f98007005a022403d8005073a30ea002c007005e01ec2f58005005a30ec61b809300d630c432d801f076602442d782fa81230ee456e401f805a30ec61b8c310cb62d645ad8249003e0ee4048406b800e00bc0168c3b041630e45ad806b0a3a30d4224850f0d662cb41a48ae48127001c017802d0bd630dc03d8c3b16b22d6c0448005043a0884615801f01260ee4618865b0121024e00381d1005d0246003802f005a30c411e81170a22027c08d407b800e17bc017405987c20b1a002c005005a3092002c0590bd60204016820b187201642f7807b011200140168c2b1876024411b85af184e05c41348c34812300b40028c2b0d5a01ec0c5809316b601040fb808900b2001c17d84130b4e16942d185ab184e1a6c15b821f1862027c08b8a0480f717cc02cc02d185d00160168005185e062c0168c370a8201642f98089041607dc04982250bde00b461c8c35187611243598a7b0b6a2ad202cc02d00b217cc6144059841601ec77f805880f700b461c8c37185a0f3c0098195184d01661058059005a30dc2a08b5916b601ec11e816718420274009408f80d61a8434d408d830e05641c48098811300b461440298b4e00a2016c081222600b2040c20b002501ee0888c31004e0cac1078cc880e7064c91b400980120012034c4bb00d208b424b827309a901ae1338041097609940b5406783d61352032c3dd00850186359804280b71acc2878042805b002413a400798d60164638820b18ea17bc2f58c7718e61acc0038c6d0a1600b2003c05918e2082c63a8c6b050a001c2f78c770d6617ac6398449242a31a40ea855313e1001e003841718d500b6636820b18ea01646388285005a02dc634402d888a13a41e3400798d60164638820b18ea0a140038c6900b631dc22486b30bd6106463981d50aa62cec016823080b717bc6354007850a47f4635820b0be610643f5934b000e068c77840599846050c14240478d86057c023404393ca105c4e7402d8a3a31ba003c51918e2148c63b8285082e14241ae908b2352016c2a88c7504a2038a001c3f327c900060268eab004e000c021804d01d63e8c79e8001027a032c8938f1900c23bb2000c04d1cae009c00180431e7a0e5c80d800100b23bb42398007005a08942574001808601340138eab1cae3cf407a800080b33bb40ed8f3c8087013400480eb004e091480292530286021c02191a90fd6) (ReplayFast.packedGroup 6 0x17146a0855101b2061c0d140158026030402085eb1706005c012805502be02bc0a3820b034605ac06c81eb077a16ac2d7814b02fa13640db81cd023e00fc011401380260054015851d01b900ae00a8013242e019a00ac1330026055c02080150a3e009200ac05d0149004e0158013041602dc2f78021007635dc1f780151af235ec224805b1ae900ee01085ef04160f8c022808b1b4636841ce807b1a123c34389878b2382110c01d844900b6366a03dc07b0036469400a8d9a80f7082c6d085ef1b46147403d80c90892366c088835081170f8c105804101be032c5c987190f4e022c04e8d0a8117082c2f78da5004203d4068808b003503461058b9300821474012c02505f502de6c28d8301be35ba059c5eb0086016483d40b1861e0182056c933125e1b3449840a9a4f60e52051c053009246c485d830501d901860ba810c80af05d402b40218042082c68d85eb1a42345468f80a9082a343a010c5eb0016347468f83ef0416348401083f30bde11249228d228043082c6908d1f07de002c68e801b0bde1124691850b00c1002e056802b041617ac05180af00aa05640c9800b09fa17bc69180bb0042346a056c1951a35028e68f8d2101be3452044c9a9015a24aa035c0c301d901a6024804301d600dc07d809480cb03ac20c40218976145484d86cb00d207ac197401f80920254079815f0bd6010c26080d905fa0bec2f7809302fa008402c801f0ba60ba4044841901d601ac0f5806520f60cbc05140898a3a4e3420b807c80cb012404a80f108be17ac07c4015835e0052017c02f1a2d016616a82d30225010e0248096803736240218d7d003610642f5806701ed010e6be801b08320384024806b01ce35c4059820b0bde363c6c880470086350c0c9805905aa358c83d86ad01760cba021cd7d0036106407380b300d635c4024820b1b1e154c2f780471b2202dc0ca93af1b15006e1058d7d0a2a362c29084490086363c6c886b30a12019400d808901de24ca00dcd8f0d66012404a809702a6094486f87cb0f5a13bc221815b0162034400d40b18bd635f200dcd710166490c00d40659b22363c359850900ca35f2021cd7d0a42364428a8d8b1b1e1acc2248509170a2e1c0588d710086105c07e404387c6010a07ec049006a025404b80fb80f2119400240b180ca02c207cc06b0149017602e840c81ef0174205403f80ba00fa077c05d022d03b602e80fe80ef017407e400580ee001203cc079000901d603a800480fb01f400240eb87fe0012074c10f0009039e2008004806700cc0024035806a001201bc0370009012602480048147028c09940698a2a01a2072c19102a1011e0238448816f162c05b40df80fe48b2065c07f1fdd03260fc8016815308040014077809201da03cc04900f101d602480748107059c00b4081802e340a03fc1e1000501ce105829a80af0c2c0864003802601cc0b0804b082e0fd402b84130006051c02a80930bde16b42d282d51dce41ec05d807e80e7015c2098013028e01540e9809280af015c00180810026051c12880af00ba012c054855117de0324041856b07de03f4039854103be2a8c5598583079a105c3e08aab155a1ea423685c1022901ce02585ef0102000c07d8013015e02a4041856b02ca196c05280730a2203da039c04b082e015c2a8800300e5020e00980af000602a402b8013028e074c2a8800304a202bc0a980550096057c02e85eb012617bc05281310166020c0b283dd082e032c09e86b30a1643942e240c980ae000c02585ef0cd102a602a80a880af000c00981470b920322001c01300960fcc0b7804b0026000c0c4921700ae14fa040c013028e02bc02585eb0102000c1f985d302de05648ff812b21e9020600980df00ce406c29f40678416055c2608081013e3bc403390fb0015037e02580130bd6037620b80a481a7044405c40c9828e02bc02a85cd01530f6c0d191fe80ff1c141978164803b0fbc1f68fae80270174072807f2036082c009801c808f0c9c023407f802614fa00ac0c902d9004e0099017025a01fa009c04b002600542f5811c802b004c07381050152005408d40a9a77a406c07c401b8aa62cea00ac5df0095004e00a80130272023c29f4013802a006c009804a803701340774015809617ac00d810b01a60594054805d0096040c1f780150a3a105c08b81070316037c32d8213145d005600d810b002a14ea069c5ef0095006e878804b003617bc0b2401b81a6082c00d80ed00361fc406e40d38036034c29f804b07fa1b2c1f184df0a3a179422480e30a1e2cc407640d381c2006e02283e3015243c40698f0d0e261e2c1e580e901d60484165801a82430f8c0228f0d0e261e2c1e484430e321d04025851d024204ec0a4412189be059404880270696054c1a940eb84160532074c04b09be013409783fd0bea17940b28091248a04a2072c5eb0095034e0258121026a32bc80d820b01a503260798197029e084404c407b841601ea058d2170bd60292049c16b038e169c0c94017802e00060008d7e802f005c074807f828248c404e4017802e012e00080e4802f012c01783e300fe076c00b804b00fe024c0178ff10e361ec438a875501d600ac6c28fab2386360c6a081951b02469404d84350bd2361c9df8234812735fc01781db07c6005e0138225002d01fe049831b01d6)) (q (ReplayFast.packedGroup 6 0xe1c02f80ac80370034002821d20320054187800700490056365806080171b2c105854d0a9600ec00a800b001e025c0c9805901761b2c3358012802b1b2c01d80070416030c8388193009201ac18580b88017001410e820b0a961b2c005819321721f5400a80178606018200ac6cb0076004e00380b88017151c2a6805305d205fc0538022800f001410e800b000e004c0a180c3002a16cc062401580121b2c00982d5206602ec01780c305ce001401d821d0016406401b803d0006415c1d18417007d004e0048005000e087400585b30416028c0c940098bd600ba003c00d000a0874017800b20320024003853e8013060480c8021009200dc04a8023024e43d2003c39d000a087400590190d96002408890f501b2001c092893c8013486c0054007801a04dc87a80d9000e486c09586af126e2e2c004401181c6343c10f8d0c80170034008800b02e60012008c00d000a002c0c1821d0d9602140438027001e005c0f1832b012e1df418e400b80520034002821d0056002c0178d311b2e013c2f581db00ee0044038400b801a14fa002c0450b6e006c365802f0076002c00a83fd0026001400180450222015c058801f049202a2012c39500fe365200dc0150d96002c00d84a70076017200dc6cb007602e200ac0130016011401786cb002a020c8e583ab0036031c06785eb041616bc11c87d502d6014425a842308c1006e017801508321b2c00591cb0122004c0508045049a16dc0888039017212ac24e80d6802b002c02286cb002a02c401280310956006a018c013005e002c0028003002a1b2c0588054804b1b2c01240158d960054012c091005e472c0054015808a16dc00a401f86c2044200ac02f0016004c002804500821b2c1c380b902ea044405d801f00ae042400a8394800b03ac002401380621b2c048800d006600940228013049a002c01786cb017202ec0308057061a0e54026807f0096365411785e500690136075807c80970094019802f0d9602e402b839500c20c34009800b008a000c93d83fd070e005602f8015126500d6006818f009a010a019c025008a004c126800b005e1b2c32880b1009600cc02e84ab094e00d40af804900060156023803e806b00bc126809f00820bac061807d01b600d4001404b8d9602c4012804500260934005803300ba129c189831500fa00bc00186cb016200fe06d8035873a0082019c6cb012200c60228013049a016a012c5b70089004e02285b70d96004c012808f0121009600680130d960444005893702a202440178519073d004e00686cb0222004c49b815100a9004e3658111005e00940d68047005e002c0098003008a17ac01385b50986406c1cc808d24f60702012c6cb01a5004e01980eb00f1002e02280130016023c00686cb0a4e024400dc5b700b9002e0068013008a00bc365800b0036149c01a85b7006200944de4031801a1b2c293802f0062018c025832e806b00347d68eb90a163aca012c6cb030a008200dc13f035e009403781968017004c022802f00ce01a401a800b0036000c1ce802f07da09b201ac6cb007e082c365802f0096012404a80350b6e0cbc2788072809700d402086510096039c07e40738092057c021841702d601e4106817c80d3019c034800d0d96149c1d1805d0c6a41e4890836906ae0354724843880d31b2c04840318062010a033c0670d9601a4012809080d3019c365813f0121019e00686cb00c60da4033813f0a4d019e00686cb00ce02f4996839d074624f44de907902d2249a033c00d087627544dd86d713a1018e00686cb00b6149c02ec05d138e271436789bc80bb01744fb86dd13c9017636886d713c5016e012813e80ab253449e86d11295004e02286cb028a05d4088806100ae05ec1b0830f061a00ec02a805d00b6003436585270026000c1ca80cd03b63eb4739405d80b6028423b405b801a10ec365852704be03347d6932d0112387202ac6cb008a051409f404d80fe02fa025d07b062a0c4c03a40318d9600c2002c0e9006a0012023c0c3008219442cc92ab062601ac0348100808b00bc0238991009625fc36886d70daa263c4c3898d0f3e1bd420b80448097011c4c8802f0d96018402b830d061e01144c686d3082e261a023c6cb00750116490895d1302017c03e403f808e1afc0f985cf09f6026201dc20b008d00be00680008057058c00c8154804b0034072401f85b20b94086401786c6044200ac32b0006015c030830f06b20d8448f892f124a24c403f81db05e90036026800c802700d403a400d801a004c017851d00c9004e006804904160104009804302be005420b84c105f6027c00b80d9012601640be82e900fa0c0408c4017801a130496680d9042a007a00ac013001a005c26b8014802f1304009800d009201040b5809305d20c040068015a746007a009c02f001b082c00985eb002a005c0064015802617ac02080731b0200542f48d870102345c05580f50a1e24b44de93a10221005610580130bd6361400a8d6f008a17a46c38081009601042848017013601cc6c08d170d660f8c05580f51e1a1c6c38c87cf0e824c540bb843f02f235040a98063026e1c2200bc0130bd600541058017032a065a00bcd6f031a020200ac013002a142406084430bd617a46c3820b1b0a012c0a380af04a2054c27a8d810d6613bc3d787cf262a) (ReplayFast.packedGroup 4 0x704160004001800d009d000e002800d1f810006004800d000a000c0038d99004e406c19581110001001e2f7802e8003000403b927b12c9000600680010bde00140038165072e001400680271b31001e0068eab0bde003475f80058d9600bc007820b000a0124021815f02fa001c059804d09560192003c0050086003c00a40058d9600bc01d80070016000c00b800d000600bc00280070016003c009808f00220e74365803b00ba14642f5801d0e59004e00186cb005e00ec003800b0026005e02b80b100da0e52009c00d00061b2c017803b000e002c05c805d0a4e129c2f584ab00ee49ec06d89750da225da007c029005e001400586cb0b4e17ac009809502be003a009c21d0032012410c800300ee49ec190802d0041003e0178007000a08742d385eb0b721b2c01d80d90256048c88b80b50c6e0444009400b8016001410e80070d96003c01d80b900c2015c1e24015800e1b2c105803b00b2018405c400f8016001410e802f0d96011c0db85eb0fa9002e00380410d96002c0b8803b002a005c00780b90ca218dc04985472205005e0058005043a005c00a86cb030200ec51b8012802f0054365803b000e418405c401580161b2c00a80570d96001410e801721510056365803b000e00dc0d8801b002a0c3c18683950b22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25866 : (runProg 6 (evenMask 217) (s25866,get4 s25866 0) p25866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h77 h80 h98 h103 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s25866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1044,Z4915,Z1044,Z1044⟩,⟨Z1863,Z6598,Z1863,Z1863⟩,⟨(R u57 Z2929 57),(R Z7145 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4324,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1222 u8 8),Z5329,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2243,(R Z6798 u40 40),Z2243,Z2243⟩,⟨(R u121 Z3138 121),(R (R Z7417 u46 46) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z589,Z4652,Z589,Z589⟩,⟨(R u27 Z1404 27),Z5545,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),(R Z6908 u6 6),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u120 Z3308 120),(R Z7555 u46 46),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4803 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1580 91),(R (R Z6070 u6 6) u40 40),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2668 u56 56),(R (R Z7011 u6 6) u40 40),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3633,(R (R Z7770 u40 40) u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z4968,Z1097,Z1097⟩,⟨(R u121 Z2100 121),(R Z6714 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),(R Z7200 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4420,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2263,Z6822,Z2263,Z2263⟩,⟨(R u118 Z3198 118),(R (R Z7453 u40 40) u80 80),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z4736 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u77 Z1481 77),Z5712,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2475,(R (R Z6944 u6 6) u80 80),Z2475,Z2475⟩,⟨Z3384,(R Z7621 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z909,(R (R Z4824 u8 8) u72 72),Z909,Z909⟩,⟨Z1634,Z6154,Z1634,Z1634⟩,⟨(R u118 (R u101 Z2729 101) 118),(R Z7032 u6 6),(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩,⟨Z3722,(R (R Z7804 u40 40) u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,⟨Z1135,Z5082,Z1135,Z1135⟩,⟨(R Z2169 u98 98),Z6734,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2979 121),(R Z7232 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z488,Z4504,Z488,Z488⟩,⟨Z1354,Z5418,Z1354,Z1354⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z6856 u40 40),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨Z3258,(R Z7485 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u77 Z704 77),(R (R Z4759 u8 8) u72 72),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1513,Z5793,Z1513,Z1513⟩,⟨(R u34 Z2557 34),(R (R Z6963 u6 6) u40 40),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3472,(R Z7665 u40 40),Z3472,Z3472⟩⟩,⟨⟨Z936,(R (R Z4854 u8 8) u72 72),Z936,Z936⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6388,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R Z7076 u46 46) u80 80),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,⟨Z3793,(R Z7842 u46 46),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4216,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,Z5261,Z1180,Z1180⟩,⟨Z2222,(R Z6779 u80 80),Z2222,Z2222⟩,⟨Z3075,Z7274,Z3075,Z3075⟩⟩,⟨⟨(R u27 Z522 27),Z4572,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5463,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R Z6886 u6 6) u80 80),Z2388,Z2388⟩,⟨(R Z3288 u56 56),Z7520,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4786 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1541,Z5976,Z1541,Z1541⟩,⟨Z2641,(R (R Z6984 u6 6) u40 40),Z2641,Z2641⟩,⟨Z3547,(R Z7705 u40 40),Z3547,Z3547⟩⟩,⟨⟨Z1008,(R (R Z4886 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u34 Z1821 34),(R Z6472 u46 46),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u120 (R u118 Z2889 118) 120),Z7100,(R u120 (R u118 Z2889 118) 120),(R u120 (R u118 Z2889 118) 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3988 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1069,Z4941,Z1069,Z1069⟩,⟨(R Z1867 u98 98),(R Z6610 u40 40),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u121 Z2933 121),(R Z7151 u40 40),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4348,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5334,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2250,Z6802,Z2250,Z2250⟩,⟨(R u121 Z3149 121),(R Z7423 u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z595,Z4672,Z595,Z595⟩,⟨(R u91 Z1424 91),Z5572,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R Z6913 u6 6),Z2435,Z2435⟩,⟨Z3319,(R Z7572 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z878,(R (R Z4807 u8 8) u72 72),Z878,Z878⟩,⟨(R u91 Z1590 91),(R (R Z6078 u6 6) u46 46),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 Z2678 120),(R (R Z7016 u6 6) u46 46),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3641,(R Z7775 u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,Z5011,Z1123,Z1123⟩,⟨Z2117,(R Z6719 u6 6),Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R Z7209 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨Z1307,Z5387,Z1307,Z1307⟩,⟨Z2267,Z6828,Z2267,Z2267⟩,⟨(R u118 Z3202 118),(R (R Z7461 u40 40) u80 80),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u77 Z657 77),(R (R Z4741 u8 8) u72 72),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1495,Z5735,Z1495,Z1495⟩,⟨(R Z2485 u80 80),(R Z6948 u6 6),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3390,Z7636,Z3390,Z3390⟩⟩,⟨⟨Z920,(R (R Z4829 u8 8) u72 72),Z920,Z920⟩,⟨Z1647,(R Z6306 u80 80),Z1647,Z1647⟩,⟨(R u101 Z2742 101),Z7039,(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3750,(R Z7810 u40 40),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1139 118),Z5099,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2194,Z6741,Z2194,Z2194⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7237,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z498,Z4520,Z498,Z498⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u101 (R u77 Z2320 77) 101),(R Z6863 u46 46),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨Z3263,Z7499,Z3263,Z3263⟩⟩,⟨⟨Z714,(R (R Z4765 u8 8) u72 72),Z714,Z714⟩,⟨Z1519,Z5820,Z1519,Z1519⟩,⟨(R u118 Z2578 118),(R Z6967 u6 6),(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3493,Z7669,Z3493,Z3493⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4863 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6406,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u120 Z2836 120),(R Z7081 u80 80),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3821⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4260,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1190,Z5313,Z1190,Z1190⟩,⟨Z2226,(R Z6784 u80 80),Z2226,Z2226⟩,⟨Z3099,(R Z7281 u46 46),Z3099,Z3099⟩⟩,⟨⟨(R u91 Z550 91),Z4592,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z5496,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6890 u6 6),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3294,Z7537,Z3294,Z3294⟩⟩,⟨⟨Z790,(R (R Z4790 u8 8) u72 72),Z790,Z790⟩,⟨Z1546,Z6014,Z1546,Z1546⟩,⟨Z2646,(R Z6988 u6 6),Z2646,Z2646⟩,⟨Z3566,(R Z7710 u40 40),Z3566,Z3566⟩⟩,⟨⟨Z1014,(R (R Z4891 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1828,(R Z6502 u40 40),Z1828,Z1828⟩,⟨(R u120 (R u118 Z2896 118) 120),Z7107,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4004 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1083,Z4951,Z1083,Z1083⟩,⟨(R u101 Z1899 101),Z6646,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2939 121),(R Z7161 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4372,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u120 Z1234 120),Z5339,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2254,Z6807,Z2254,Z2254⟩,⟨(R Z3180 u54 54),(R (R Z7428 u46 46) u80 80),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z607,Z4692,Z607,Z607⟩,⟨(R u91 Z1428 91),Z5587,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2454,(R (R Z6934 u6 6) u80 80),Z2454,Z2454⟩,⟨Z3341,Z7587,Z3341,Z3341⟩⟩,⟨⟨Z894,(R (R Z4812 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1597 91),(R Z6094 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2685 120),(R Z7021 u6 6),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3647,(R Z7783 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4080,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1127,Z5021,Z1127,Z1127⟩,⟨Z2150,(R Z6724 u6 6),Z2150,Z2150⟩,⟨(R u57 Z2955 57),Z7214,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z475,Z4460,Z475,Z475⟩,⟨Z1331,Z5403,Z1331,Z1331⟩,⟨Z2271,Z6835,Z2271,Z2271⟩,⟨Z3211,(R (R Z7467 u40 40) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z4749 u8 8) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1504,Z5773,Z1504,Z1504⟩,⟨(R u57 Z2490 57),(R (R Z6953 u6 6) u46 46),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3417,Z7642,Z3417,Z3417⟩⟩,⟨⟨Z925,(R (R Z4843 u8 8) u72 72),Z925,Z925⟩,⟨(R Z1655 u80 80),(R Z6334 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u118 Z2788 118),Z7051,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3756,(R Z7821 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4180,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5135,Z1148,Z1148⟩,⟨Z2205,Z6751,Z2205,Z2205⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7259 u46 46),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z506,Z4536,Z506,Z506⟩,⟨(R u91 Z1378 91),Z5432,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2371,(R Z6870 u46 46),Z2371,Z2371⟩,⟨Z3268,(R Z7506 u46 46),Z3268,Z3268⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4769 u8 8) u72 72),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1530,Z5854,Z1530,Z1530⟩,⟨Z2594,(R (R Z6974 u6 6) u40 40),Z2594,Z2594⟩,⟨Z3515,(R Z7676 u46 46),Z3515,Z3515⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4869 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1811,Z6442,Z1811,Z1811⟩,⟨Z2843,(R Z7087 u40 40),Z2843,Z2843⟩,Z3825⟩⟩,⟨⟨⟨Z182,Z4280,Z182,Z182⟩,⟨Z1197,Z5320,Z1197,Z1197⟩,⟨Z2231,(R Z6788 u80 80),Z2231,Z2231⟩,⟨Z3103,(R (R Z7403 u40 40) u80 80),Z3103,Z3103⟩⟩,⟨⟨(R u91 Z558 91),Z4612,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z5512,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,(R (R Z6895 u6 6) u46 46),Z2412,Z2412⟩,⟨Z3300,(R Z7542 u40 40),Z3300,Z3300⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4794 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1552,(R Z6030 u6 6),Z1552,Z1552⟩,⟨Z2651,(R Z7002 u6 6),Z2651,Z2651⟩,⟨Z3572,Z7716,Z3572,Z3572⟩⟩,⟨⟨Z1031,(R (R Z4897 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1838,Z6516,Z1838,Z1838⟩,⟨(R u120 (R u118 Z2900 118) 120),(R Z7112 u46 46),(R u120 (R u118 Z2900 118) 120),(R u120 (R u118 Z2900 118) 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1093 u69 69),Z4955,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6694,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2943 121),(R Z7193 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4396,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u120 Z1245 120),Z5362,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2258,Z6814,Z2258,Z2258⟩,⟨(R u118 Z3192 118),(R (R Z7436 u40 40) u80 80),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z614 u80 80),Z4728,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1469,Z5661,Z1469,Z1469⟩,⟨Z2466,(R (R Z6939 u6 6) u80 80),Z2466,Z2466⟩,⟨Z3355,(R (R Z7606 u40 40) u46 46),Z3355,Z3355⟩⟩,⟨⟨Z904,(R (R Z4817 u8 8) u72 72),Z904,Z904⟩,⟨Z1621,Z6118,Z1621,Z1621⟩,⟨(R u120 Z2691 120),(R (R Z7026 u6 6) u46 46),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3710,(R Z7799 u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1131 118),Z5033,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z2164 u98 98),(R Z6729 u6 6),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2975 121),Z7227,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z482,Z4480,Z482,Z482⟩,⟨Z1350,Z5410,Z1350,Z1350⟩,⟨Z2275,(R Z6850 u46 46),Z2275,Z2275⟩,⟨Z3234,(R (R Z7474 u46 46) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z683,(R (R Z4754 u8 8) u72 72),Z683,Z683⟩,⟨Z1509,Z5781,Z1509,Z1509⟩,⟨(R u121 Z2529 121),(R Z6958 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3456,Z7656,Z3456,Z3456⟩⟩,⟨⟨Z932,(R (R Z4849 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6370 u40 40),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z7071 u80 80),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3780,(R Z7833 u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,Z5178,Z1164,Z1164⟩,⟨Z2217,Z6757,Z2217,Z2217⟩,⟨Z3052,(R Z7267 u40 40),Z3052,Z3052⟩⟩,⟨⟨Z510,Z4556,Z510,Z510⟩,⟨(R u91 Z1382 91),Z5452,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),Z6876,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3276,(R Z7514 u40 40),Z3276,Z3276⟩⟩,⟨⟨(R u77 Z764 77),(R (R Z4777 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1537,(R Z5954 u6 6),Z1537,Z1537⟩,⟨Z2623,(R Z6978 u6 6),Z2623,Z2623⟩,⟨Z3524,Z7683,Z3524,Z3524⟩⟩,⟨⟨Z989,(R (R Z4880 u8 8) u72 72),Z989,Z989⟩,⟨Z1815,Z6458,Z1815,Z1815⟩,⟨(R Z2858 u103 103),Z7093,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3841⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4308,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z5325,Z1201,Z1201⟩,⟨Z2237,Z6793,Z2237,Z2237⟩,⟨(R u57 Z3118 57),(R Z7410 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z580,Z4628,Z580,Z580⟩,⟨(R u27 Z1400 27),Z5535,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,(R Z6900 u6 6),Z2421,Z2421⟩,⟨(R u120 Z3304 120),Z7548,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4799 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6050 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2661,(R Z7007 u6 6),Z2661,Z2661⟩,⟨Z3616,(R Z7721 u46 46),Z3616,Z3616⟩⟩,⟨⟨Z1039,Z4905,Z1039,Z1039⟩,⟨Z1853,(R Z6572 u40 40),Z1853,Z1853⟩,⟨(R u120 Z2904 120),Z7123,(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3976 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4923,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1864,(R Z6602 u40 40),Z1864,Z1864⟩,⟨(R u121 Z2930 121),(R (R Z7146 u40 40) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4332,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1223 u56 56),Z5330,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2245,Z6799,Z2245,Z2245⟩,⟨(R u121 Z3142 121),(R Z7419 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z590,Z4656,Z590,Z590⟩,⟨(R u91 Z1421 91),Z5546,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),(R (R Z6909 u6 6) u40 40),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u120 Z3310 120),Z7557,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4804 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z6072 u6 6) u40 40),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2670 u56 56),(R (R Z7012 u6 6) u40 40),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3635,(R Z7771 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4044 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1100,Z4969,Z1100,Z1100⟩,⟨(R u121 Z2102 121),(R (R Z6716 u6 6) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),(R Z7201 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4428,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5376,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2264,(R Z6823 u46 46),Z2264,Z2264⟩,⟨(R u118 Z3199 118),(R (R Z7455 u46 46) u80 80),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z4737 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u77 Z1483 77),Z5716,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨Z2478,(R (R Z6945 u6 6) u80 80),Z2478,Z2478⟩,⟨Z3385,Z7625,Z3385,Z3385⟩⟩,⟨⟨Z910,(R (R Z4825 u8 8) u72 72),Z910,Z910⟩,⟨Z1636,Z6162,Z1636,Z1636⟩,⟨(R u118 (R u101 Z2732 101) 118),(R Z7033 u6 6),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩,⟨Z3726,(R (R Z7806 u40 40) u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1136 118),Z5083,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2170,Z6736,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7233,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z495,Z4508,Z495,Z495⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨(R u101 Z2313 101),(R (R Z6857 u40 40) u46 46),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3259,Z7489,Z3259,Z3259⟩⟩,⟨⟨(R u77 Z705 77),(R (R Z4761 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1515,Z5799,Z1515,Z1515⟩,⟨(R Z2563 u54 54),(R Z6964 u6 6),(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3488,(R Z7666 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4856 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7077 u80 80),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,⟨Z3799,Z7848,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4228,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,Z5295,Z1184,Z1184⟩,⟨Z2223,(R Z6780 u80 80),Z2223,Z2223⟩,⟨Z3076,Z7276,Z3076,Z3076⟩⟩,⟨⟨(R u27 Z531 27),Z4580,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z5467,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R Z6887 u6 6),Z2389,Z2389⟩,⟨(R Z3289 u56 56),(R Z7531 u40 40),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z781,(R (R Z4787 u8 8) u72 72),Z781,Z781⟩,⟨Z1542,Z5982,Z1542,Z1542⟩,⟨Z2642,(R Z6985 u6 6),Z2642,Z2642⟩,⟨Z3550,(R (R Z7706 u40 40) u46 46),Z3550,Z3550⟩⟩,⟨⟨Z1010,(R (R Z4887 u8 8) u72 72),Z1010,Z1010⟩,⟨(R u34 Z1822 34),Z6476,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u120 Z2890 120),(R Z7101 u46 46),(R u120 Z2890 120),(R u120 Z2890 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3992 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,Z4942,Z1070,Z1070⟩,⟨(R Z1868 u98 98),(R Z6614 u40 40),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u121 Z2934 121),Z7154,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨(R (R Z1227 u8 8) u56 56),Z5335,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2251,Z6804,Z2251,Z2251⟩,⟨(R u121 Z3150 121),(R Z7425 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z600,Z4676,Z600,Z600⟩,⟨(R u91 Z1425 91),Z5574,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2441,(R Z6915 u6 6),Z2441,Z2441⟩,⟨Z3326,Z7574,Z3326,Z3326⟩⟩,⟨⟨Z883,(R (R Z4808 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1591 91),(R (R Z6080 u6 6) u46 46),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 Z2679 120),(R Z7017 u6 6),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3642,(R Z7776 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4068,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1124,Z5012,Z1124,Z1124⟩,⟨(R u34 Z2132 34),(R Z6720 u6 6),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u57 Z2952 57),Z7210,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z465,Z4444,Z465,Z465⟩,⟨Z1324,Z5391,Z1324,Z1324⟩,⟨Z2268,(R Z6831 u40 40),Z2268,Z2268⟩,⟨Z3203,(R (R (R Z7462 u40 40) u46 46) u80 80),Z3203,Z3203⟩⟩,⟨⟨(R u77 Z660 77),(R (R Z4742 u8 8) u72 72),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1500,Z5736,Z1500,Z1500⟩,⟨(R Z2486 u80 80),(R Z6950 u6 6),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3412,(R Z7637 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z921,(R (R Z4838 u8 8) u72 72),Z921,Z921⟩,⟨Z1650,(R (R Z6318 u40 40) u80 80),Z1650,Z1650⟩,⟨(R u120 (R u118 Z2780 118) 120),Z7040,(R u120 (R u118 Z2780 118) 120),(R u120 (R u118 Z2780 118) 120)⟩,⟨Z3752,(R Z7813 u40 40),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 Z1140 118),Z5104,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2197,Z6744,Z2197,Z2197⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7240 u40 40),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z499,Z4524,Z499,Z499⟩,⟨(R u27 Z1365 27),Z5426,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6865,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨Z3264,Z7501,Z3264,Z3264⟩⟩,⟨⟨Z715,(R (R Z4766 u8 8) u72 72),Z715,Z715⟩,⟨Z1520,Z5850,Z1520,Z1520⟩,⟨(R u118 Z2580 118),(R Z6969 u6 6),(R u118 Z2580 118),(R u118 Z2580 118)⟩,⟨Z3495,Z7671,Z3495,Z3495⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4865 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6414,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u120 Z2837 120),Z7082,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3822⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4264,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1193,Z5316,Z1193,Z1193⟩,⟨Z2227,(R (R Z6785 u40 40) u80 80),Z2227,Z2227⟩,⟨Z3100,(R Z7282 u46 46),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6892 u6 6),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u120 Z3295 120),(R Z7539 u40 40),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z793,(R (R Z4791 u8 8) u72 72),Z793,Z793⟩,⟨Z1548,Z6016,Z1548,Z1548⟩,⟨Z2647,(R Z6990 u6 6),Z2647,Z2647⟩,⟨Z3568,(R Z7711 u40 40),Z3568,Z3568⟩⟩,⟨⟨Z1018,(R (R Z4893 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u34 Z1832 34),(R Z6504 u40 40),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z7109,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4008 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1089 u69 69),Z4952,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u101 Z1901 101),Z6650,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),Z7165,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4380,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u120 Z1236 120),Z5341,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2255,(R Z6810 u40 40),Z2255,Z2255⟩,⟨(R Z3181 u46 46),(R Z7430 u80 80),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z611,Z4700,Z611,Z611⟩,⟨(R u91 Z1429 91),Z5596,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2462,(R (R Z6935 u6 6) u80 80),Z2462,Z2462⟩,⟨Z3351,(R Z7597 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z896,(R (R Z4814 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1598 91),(R Z6096 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2686 120),(R (R Z7022 u6 6) u46 46),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3649,(R Z7785 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1128 118),Z5022,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2155,(R (R Z6725 u6 6) u46 46),Z2155,Z2155⟩,⟨(R u57 Z2956 57),Z7215,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z478,Z4464,Z478,Z478⟩,⟨Z1344,Z5405,Z1344,Z1344⟩,⟨Z2272,Z6838,Z2272,Z2272⟩,⟨Z3219,(R (R Z7468 u46 46) u80 80),Z3219,Z3219⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4750 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1505,Z5774,Z1505,Z1505⟩,⟨(R u121 Z2516 121),(R Z6954 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3432,(R Z7652 u40 40),Z3432,Z3432⟩⟩,⟨⟨Z929,(R (R Z4844 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1656 u80 80),Z6350,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u120 (R u118 Z2790 118) 120),(R Z7068 u80 80),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩,⟨Z3757,(R Z7822 u46 46),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1151,Z5159,Z1151,Z1151⟩,⟨Z2207,Z6752,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7261,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z507,Z4544,Z507,Z507⟩,⟨(R u91 Z1379 91),Z5441,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,(R Z6872 u46 46),Z2374,Z2374⟩,⟨Z3270,Z7507,Z3270,Z3270⟩⟩,⟨⟨Z724,(R (R Z4770 u8 8) u72 72),Z724,Z724⟩,⟨Z1531,Z5855,Z1531,Z1531⟩,⟨Z2600,(R Z6975 u6 6),Z2600,Z2600⟩,⟨Z3517,(R Z7677 u46 46),Z3517,Z3517⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4873 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u103 103),Z6446,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2845,Z7088,Z2845,Z2845⟩,Z3830⟩⟩,⟨⟨⟨Z187,Z4288,Z187,Z187⟩,⟨Z1198,Z5321,Z1198,Z1198⟩,⟨Z2233,(R Z6789 u80 80),Z2233,Z2233⟩,⟨Z3105,(R (R Z7405 u46 46) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z565,Z4616,Z565,Z565⟩,⟨(R u27 Z1397 27),Z5514,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R Z6896 u6 6),Z2414,Z2414⟩,⟨(R u120 Z3301 120),(R Z7544 u40 40),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z800,(R (R Z4796 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1554 27),(R Z6032 u6 6),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2655,(R (R Z7003 u6 6) u46 46),Z2655,Z2655⟩,⟨Z3579,Z7717,Z3579,Z3579⟩⟩,⟨⟨Z1036,(R (R Z4901 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1849,Z6518,Z1849,Z1849⟩,⟨(R u120 (R u118 Z2901 118) 120),Z7114,(R u120 (R u118 Z2901 118) 120),(R u120 (R u118 Z2901 118) 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4024 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1094 u69 69),Z4956,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u57 Z2067 57),Z6698,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7194 u40 40) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4400,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1248 u72 72),Z5366,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2260,Z6816,Z2260,Z2260⟩,⟨Z3194,(R Z7439 u80 80),Z3194,Z3194⟩⟩,⟨⟨(R Z616 u80 80),Z4732,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1470 u13 13),Z5693,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2467,(R (R (R Z6940 u6 6) u46 46) u80 80),Z2467,Z2467⟩,⟨Z3357,(R Z7612 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z905,(R (R Z4819 u8 8) u72 72),Z905,Z905⟩,⟨Z1622,Z6122,Z1622,Z1622⟩,⟨(R u120 Z2692 120),(R Z7027 u6 6),(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3713,(R Z7801 u40 40),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,Z5039,Z1132,Z1132⟩,⟨(R Z2165 u98 98),(R Z6730 u6 6),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2976 121),Z7229,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z483,Z4484,Z483,Z483⟩,⟨Z1351,Z5411,Z1351,Z1351⟩,⟨(R u101 Z2304 101),Z6851,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3240,(R (R Z7475 u46 46) u80 80),Z3240,Z3240⟩⟩,⟨⟨(R (R Z694 u13 13) u46 46),(R (R Z4756 u8 8) u72 72),(R (R Z694 u13 13) u46 46),(R (R Z694 u13 13) u46 46)⟩,⟨Z1510,Z5782,Z1510,Z1510⟩,⟨Z2537,(R Z6959 u6 6),Z2537,Z2537⟩,⟨Z3469,(R Z7660 u40 40),Z3469,Z3469⟩⟩,⟨⟨Z933,(R (R Z4850 u8 8) u72 72),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6374,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,(R Z7073 u80 80),Z2806,Z2806⟩,⟨Z3786,(R Z7835 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z139,Z4200,Z139,Z139⟩,⟨Z1176,Z5190,Z1176,Z1176⟩,⟨Z2219,(R Z6758 u46 46),Z2219,Z2219⟩,⟨Z3069,(R Z7270 u40 40),Z3069,Z3069⟩⟩,⟨⟨Z511,Z4560,Z511,Z511⟩,⟨(R u91 Z1383 91),Z5457,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),Z6879,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3277,(R Z7516 u46 46),Z3277,Z3277⟩⟩,⟨⟨(R u77 Z765 77),(R (R Z4783 u8 8) u72 72),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1538,(R Z5956 u6 6),Z1538,Z1538⟩,⟨Z2626,(R Z6980 u6 6),Z2626,Z2626⟩,⟨Z3525,Z7684,Z3525,Z3525⟩⟩,⟨⟨Z1001,(R (R Z4882 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1817 u103 103),Z6460,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z7095,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩,Z3854⟩⟩,⟨⟨⟨Z191,Z4312,Z191,Z191⟩,⟨Z1202,Z5326,Z1202,Z1202⟩,⟨Z2238,Z6794,Z2238,Z2238⟩,⟨(R u121 Z3132 121),(R Z7411 u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z583,Z4640,Z583,Z583⟩,⟨(R u27 Z1401 27),Z5536,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R (R Z6902 u6 6) u80 80),Z2424,Z2424⟩,⟨(R u120 Z3305 120),Z7550,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z830,(R (R Z4800 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1566 27),(R Z6054 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2662,(R Z7008 u6 6),Z2662,Z2662⟩,⟨Z3619,(R Z7722 u46 46),Z3619,Z3619⟩⟩,⟨⟨Z1040,Z4906,Z1040,Z1040⟩,⟨Z1854,Z6586,Z1854,Z1854⟩,⟨(R u120 Z2905 120),Z7124,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3980 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4937,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z1865 u98 98),(R (R Z6606 u40 40) u46 46),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u121 Z2931 121),(R Z7148 u40 40),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4336,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5331,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2248,(R Z6800 u46 46),Z2248,Z2248⟩,⟨(R u121 Z3143 121),(R Z7421 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z591,Z4664,Z591,Z591⟩,⟨(R u91 Z1422 91),Z5548,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),(R Z6910 u6 6),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3313,Z7559,Z3313,Z3313⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4805 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u91 Z1585 91),(R Z6074 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2673 u56 56),(R (R Z7014 u6 6) u40 40),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3637,(R Z7772 u40 40),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4048 u8 8) u72 72),Z35,Z35⟩,⟨Z1106,Z4981,Z1106,Z1106⟩,⟨(R u121 Z2106 121),(R Z6717 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),Z7203,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4432,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5377,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2265,Z6825,Z2265,Z2265⟩,⟨Z3200,(R Z7457 u80 80),Z3200,Z3200⟩⟩,⟨⟨(R u77 Z654 77),(R (R Z4738 u8 8) u72 72),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u77 Z1487 77),Z5718,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R Z2483 u80 80),(R Z6946 u6 6),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3386,Z7628,Z3386,Z3386⟩⟩,⟨⟨Z914,(R (R Z4826 u8 8) u72 72),Z914,Z914⟩,⟨Z1641,Z6166,Z1641,Z1641⟩,⟨(R u118 (R u101 Z2734 101) 118),(R Z7036 u6 6),(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩,⟨Z3727,(R (R Z7807 u40 40) u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u118 Z1137 118),Z5086,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2175,Z6737,Z2175,Z2175⟩,⟨(R u121 Z2981 121),Z7234,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z496,Z4512,Z496,Z496⟩,⟨Z1356,Z5421,Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R Z6859 u40 40),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3260,Z7492,Z3260,Z3260⟩⟩,⟨⟨(R u77 Z706 77),(R (R Z4762 u8 8) u72 72),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1516,Z5808,Z1516,Z1516⟩,⟨(R u118 Z2568 118),(R (R Z6965 u6 6) u46 46),(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3489,(R Z7667 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4857 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z6398,Z1773,Z1773⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7078 u80 80),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4252,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1186,Z5296,Z1186,Z1186⟩,⟨Z2224,(R Z6781 u80 80),Z2224,Z2224⟩,⟨Z3090,(R Z7278 u46 46),Z3090,Z3090⟩⟩,⟨⟨(R u91 Z544 91),Z4584,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5493,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R Z6888 u6 6),Z2392,Z2392⟩,⟨(R u120 Z3292 120),(R Z7533 u46 46),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z787,(R (R Z4788 u8 8) u72 72),Z787,Z787⟩,⟨Z1543,Z5993,Z1543,Z1543⟩,⟨Z2644,(R (R Z6986 u6 6) u46 46),Z2644,Z2644⟩,⟨Z3563,(R Z7707 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z1011,(R (R Z4888 u8 8) u72 72),Z1011,Z1011⟩,⟨Z1826,Z6478,Z1826,Z1826⟩,⟨(R u120 Z2891 120),Z7103,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z3996 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1072,Z4947,Z1072,Z1072⟩,⟨(R Z1870 u98 98),(R Z6622 u40 40),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u121 Z2936 121),Z7156,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4360,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1229,Z5337,Z1229,Z1229⟩,⟨Z2252,Z6805,Z2252,Z2252⟩,⟨Z3155,(R (R Z7426 u40 40) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z605,Z4684,Z605,Z605⟩,⟨(R u91 Z1426 91),Z5576,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2442,(R (R Z6932 u6 6) u80 80),Z2442,Z2442⟩,⟨Z3337,(R Z7580 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z885,(R (R Z4810 u8 8) u72 72),Z885,Z885⟩,⟨(R u91 Z1592 91),(R Z6086 u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2680 120),(R Z7018 u6 6),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3644,Z7778,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 Z1125 118),Z5015,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2140 u46 46),(R Z6722 u6 6),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u57 Z2953 57),Z7211,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z471,Z4448,Z471,Z471⟩,⟨Z1329,Z5397,Z1329,Z1329⟩,⟨Z2269,(R Z6833 u46 46),Z2269,Z2269⟩,⟨(R u118 Z3204 118),(R (R Z7464 u40 40) u80 80),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R Z4744 u8 8) u72 72),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1501,Z5737,Z1501,Z1501⟩,⟨(R Z2487 u80 80),(R (R Z6951 u6 6) u40 40),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3413,Z7639,Z3413,Z3413⟩⟩,⟨⟨Z922,(R (R Z4840 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1653 u80 80),(R (R Z6320 u40 40) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u120 (R u118 Z2781 118) 120),Z7041,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩,⟨Z3754,(R Z7818 u46 46),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1141 118),Z5109,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2198,Z6746,Z2198,Z2198⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7243,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z501,Z4528,Z501,Z501⟩,⟨(R u27 Z1372 27),Z5428,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2367,Z6867,Z2367,Z2367⟩,⟨Z3265,(R Z7504 u40 40),Z3265,Z3265⟩⟩,⟨⟨Z716,(R (R Z4767 u8 8) u72 72),Z716,Z716⟩,⟨Z1527,Z5851,Z1527,Z1527⟩,⟨(R u118 Z2585 118),(R Z6971 u6 6),(R u118 Z2585 118),(R u118 Z2585 118)⟩,⟨Z3508,(R Z7673 u46 46),Z3508,Z3508⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4866 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,(R Z6418 u40 40),Z1799,Z1799⟩,⟨(R u120 Z2839 120),Z7083,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3823⟩⟩,⟨⟨⟨Z177,Z4268,Z177,Z177⟩,⟨Z1195,Z5317,Z1195,Z1195⟩,⟨Z2229,(R Z6786 u80 80),Z2229,Z2229⟩,⟨Z3101,(R Z7399 u80 80),Z3101,Z3101⟩⟩,⟨⟨(R u91 Z555 91),Z4600,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6893 u6 6) u40 40),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u120 Z3298 120),(R (R Z7540 u40 40) u46 46),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z796,(R (R Z4792 u8 8) u72 72),Z796,Z796⟩,⟨Z1550,Z6022,Z1550,Z1550⟩,⟨Z2649,(R Z6991 u6 6),Z2649,Z2649⟩,⟨Z3569,(R Z7712 u46 46),Z3569,Z3569⟩⟩,⟨⟨Z1027,(R (R Z4895 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u34 Z1833 34),Z6506,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u120 (R u118 Z2898 118) 120),(R Z7110 u40 40),(R u120 (R u118 Z2898 118) 120),(R u120 (R u118 Z2898 118) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4012 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1091 u69 69),Z4953,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6656 u46 46),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z7168,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4384,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1238,Z5352,Z1238,Z1238⟩,⟨Z2256,Z6811,Z2256,Z2256⟩,⟨(R u118 Z3186 118),(R Z7432 u80 80),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R Z612 u80 80),Z4704,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,(R (R Z6937 u6 6) u80 80),Z2463,Z2463⟩,⟨Z3352,(R Z7599 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z898,(R (R Z4815 u8 8) u72 72),Z898,Z898⟩,⟨Z1606,(R Z6098 u6 6),Z1606,Z1606⟩,⟨Z2688,(R (R Z7023 u6 6) u46 46),Z2688,Z2688⟩,⟨Z3651,(R (R Z7797 u40 40) u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z5026,Z1129,Z1129⟩,⟨Z2156,(R Z6726 u6 6),Z2156,Z2156⟩,⟨(R u121 Z2973 121),(R Z7219 u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z480,Z4468,Z480,Z480⟩,⟨Z1345,Z5407,Z1345,Z1345⟩,⟨Z2273,(R Z6848 u40 40),Z2273,Z2273⟩,⟨Z3221,(R Z7470 u80 80),Z3221,Z3221⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4752 u8 8) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1507,Z5776,Z1507,Z1507⟩,⟨(R u121 Z2523 121),(R Z6955 u6 6),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3437,Z7653,Z3437,Z3437⟩⟩,⟨⟨Z930,(R (R Z4846 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1657 u80 80),Z6354,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u120 (R u118 Z2792 118) 120),(R Z7069 u80 80),(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩,⟨Z3763,Z7825,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1152,Z5175,Z1152,Z1152⟩,⟨Z2211,Z6755,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7265 u40 40),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z508,Z4548,Z508,Z508⟩,⟨(R u91 Z1380 91),Z5443,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),(R Z6873 u46 46),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3271,Z7510,Z3271,Z3271⟩⟩,⟨⟨Z733,(R (R Z4772 u8 8) u72 72),Z733,Z733⟩,⟨Z1534,Z5856,Z1534,Z1534⟩,⟨Z2616,(R (R Z6976 u6 6) u46 46),Z2616,Z2616⟩,⟨Z3519,Z7678,Z3519,Z3519⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4875 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u103 103),Z6450,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2847,(R Z7089 u46 46),Z2847,Z2847⟩,Z3833⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4292,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1199,Z5322,Z1199,Z1199⟩,⟨Z2235,(R Z6791 u80 80),Z2235,Z2235⟩,⟨(R u57 Z3106 57),(R Z7407 u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z576,Z4620,Z576,Z576⟩,⟨(R u27 Z1398 27),Z5519,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R Z6897 u6 6),Z2415,Z2415⟩,⟨Z3302,(R Z7545 u40 40),Z3302,Z3302⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4797 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z6044 u6 6) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2656,(R Z7004 u6 6),Z2656,Z2656⟩,⟨Z3589,(R Z7718 u46 46),Z3589,Z3589⟩⟩,⟨⟨Z1037,(R (R Z4902 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1850,Z6526,Z1850,Z1850⟩,⟨(R u120 Z2902 120),Z7116,(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4028 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z4964,Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z6710,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R (R Z7196 u46 46) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z406,Z4404,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5370,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2261,Z6818,Z2261,Z2261⟩,⟨(R u118 Z3195 118),(R Z7440 u80 80),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4733 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1475,Z5700,Z1475,Z1475⟩,⟨Z2472,(R (R Z6941 u6 6) u80 80),Z2472,Z2472⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨Z906,(R (R Z4821 u8 8) u72 72),Z906,Z906⟩,⟨Z1626,Z6134,Z1626,Z1626⟩,⟨Z2693,(R Z7029 u6 6),Z2693,Z2693⟩,⟨Z3715,(R Z7802 u40 40),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4112,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5075,Z1133,Z1133⟩,⟨(R Z2167 u98 98),Z6731,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2977 121),(R Z7230 u40 40),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z485,Z4488,Z485,Z485⟩,⟨Z1352,Z5415,Z1352,Z1352⟩,⟨(R u101 Z2307 101),Z6852,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3247,(R (R Z7477 u46 46) u80 80),Z3247,Z3247⟩⟩,⟨⟨(R u77 Z702 77),(R (R Z4757 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1511,Z5787,Z1511,Z1511⟩,⟨Z2541,(R Z6960 u6 6),Z2541,Z2541⟩,⟨Z3470,(R (R Z7661 u40 40) u46 46),Z3470,Z3470⟩⟩,⟨⟨Z934,(R (R Z4852 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6382,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,(R (R Z7074 u40 40) u80 80),Z2824,Z2824⟩,⟨Z3789,(R Z7838 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,Z4204,Z141,Z141⟩,⟨Z1177,Z5191,Z1177,Z1177⟩,⟨Z2220,Z6760,Z2220,Z2220⟩,⟨Z3073,(R Z7271 u40 40),Z3073,Z3073⟩⟩,⟨⟨Z512,Z4564,Z512,Z512⟩,⟨(R u91 Z1384 91),Z5461,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u102 102),Z6883,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3280,Z7517,Z3280,Z3280⟩⟩,⟨⟨Z768,(R (R Z4784 u8 8) u72 72),Z768,Z768⟩,⟨Z1539,Z5958,Z1539,Z1539⟩,⟨Z2632,(R Z6981 u6 6),Z2632,Z2632⟩,⟨Z3545,(R Z7697 u40 40),Z3545,Z3545⟩⟩,⟨⟨Z1002,(R (R Z4883 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1818,(R Z6462 u40 40),Z1818,Z1818⟩,⟨(R u120 (R u118 Z2887 118) 120),Z7096,(R u120 (R u118 Z2887 118) 120),(R u120 (R u118 Z2887 118) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4316,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1203,Z5327,Z1203,Z1203⟩,⟨Z2239,Z6795,Z2239,Z2239⟩,⟨(R u121 Z3136 121),(R Z7414 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z587,Z4644,Z587,Z587⟩,⟨(R u27 Z1402 27),Z5542,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,(R Z6903 u6 6),Z2427,Z2427⟩,⟨Z3306,(R Z7552 u46 46),Z3306,Z3306⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4801 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1571 27),(R Z6056 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2663,(R (R Z7009 u6 6) u40 40),Z2663,Z2663⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩,⟨⟨Z1041,Z4907,Z1041,Z1041⟩,⟨Z1861,Z6588,Z1861,Z1861⟩,⟨(R u120 Z2910 120),Z7126,(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3984 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4938,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1866 u98 98),(R (R Z6608 u40 40) u46 46),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u121 Z2932 121),(R Z7150 u40 40),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4340,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5333,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2249,Z6801,Z2249,Z2249⟩,⟨(R u121 Z3144 121),(R Z7422 u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z593,Z4668,Z593,Z593⟩,⟨(R u91 Z1423 91),Z5550,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),(R (R Z6911 u6 6) u46 46),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3317,(R Z7570 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4806 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1586 91),(R Z6076 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 Z2674 120),(R (R Z7015 u6 6) u40 40),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3639,(R Z7774 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1122,Z5003,Z1122,Z1122⟩,⟨Z2112,(R Z6718 u6 6),Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R Z7207 u40 40),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4436,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5379,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2266,Z6827,Z2266,Z2266⟩,⟨(R u118 Z3201 118),(R Z7460 u80 80),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u77 Z656 77),(R (R Z4740 u8 8) u72 72),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u77 Z1493 77),Z5732,(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨(R Z2484 u80 80),(R Z6947 u6 6),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3388,Z7634,Z3388,Z3388⟩⟩,⟨⟨Z918,(R (R Z4827 u8 8) u72 72),Z918,Z918⟩,⟨Z1643,(R Z6202 u40 40),Z1643,Z1643⟩,⟨(R u118 (R u101 Z2736 101) 118),(R Z7038 u80 80),(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩,⟨Z3729,(R Z7808 u40 40),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,Z5089,Z1138,Z1138⟩,⟨Z2193,(R Z6740 u40 40),Z2193,Z2193⟩,⟨(R u121 Z2982 121),Z7236,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z497,Z4516,Z497,Z497⟩,⟨Z1357,Z5422,Z1357,Z1357⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z6861 u40 40),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨Z3262,(R Z7493 u40 40),Z3262,Z3262⟩⟩,⟨⟨(R u77 Z707 77),(R (R Z4763 u8 8) u72 72),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1518,Z5818,Z1518,Z1518⟩,⟨(R u118 Z2574 118),(R Z6966 u6 6),(R u118 Z2574 118),(R u118 Z2574 118)⟩,⟨Z3491,Z7668,Z3491,Z3491⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4858 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6402,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u120 Z2834 120),(R Z7080 u80 80),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3820⟩⟩,⟨⟨⟨Z165,Z4256,Z165,Z165⟩,⟨Z1188,Z5297,Z1188,Z1188⟩,⟨Z2225,(R Z6782 u80 80),Z2225,Z2225⟩,⟨Z3092,(R Z7279 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u91 Z548 91),Z4588,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z5494,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z6889 u6 6),Z2401,Z2401⟩,⟨Z3293,Z7535,Z3293,Z3293⟩⟩,⟨⟨Z789,(R (R Z4789 u8 8) u72 72),Z789,Z789⟩,⟨Z1545,(R Z5998 u40 40),Z1545,Z1545⟩,⟨Z2645,(R Z6987 u6 6),Z2645,Z2645⟩,⟨Z3564,(R Z7708 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z1013,(R (R Z4889 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1827,Z6486,Z1827,Z1827⟩,⟨(R u120 Z2895 120),Z7105,(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4000 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,Z4949,Z1077,Z1077⟩,⟨(R u101 Z1898 101),(R Z6626 u40 40),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2938 121),(R Z7159 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4364,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u120 Z1231 120),Z5338,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2253,Z6806,Z2253,Z2253⟩,⟨Z3158,(R Z7427 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z606,Z4688,Z606,Z606⟩,⟨(R u91 Z1427 91),Z5578,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,(R (R Z6933 u6 6) u80 80),Z2445,Z2445⟩,⟨Z3339,(R Z7582 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z892,(R (R Z4811 u8 8) u72 72),Z892,Z892⟩,⟨(R u91 Z1596 91),(R Z6088 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u120 Z2684 120),(R Z7020 u6 6),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3645,Z7780,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4076,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1126,Z5018,Z1126,Z1126⟩,⟨Z2144,(R (R Z6723 u6 6) u40 40),Z2144,Z2144⟩,⟨(R u57 Z2954 57),Z7213,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨Z1330,Z5401,Z1330,Z1330⟩,⟨Z2270,Z6834,Z2270,Z2270⟩,⟨Z3207,(R (R Z7466 u40 40) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4748 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1502,Z5763,Z1502,Z1502⟩,⟨Z2488,(R Z6952 u6 6),Z2488,Z2488⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩,⟨⟨Z924,(R (R Z4842 u8 8) u72 72),Z924,Z924⟩,⟨Z1654,(R Z6332 u80 80),Z1654,Z1654⟩,⟨(R u120 (R u118 Z2783 118) 120),(R Z7045 u40 40),(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩,⟨Z3755,(R Z7819 u46 46),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4168,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨Z2201,(R Z6749 u80 80),Z2201,Z2201⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7247,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z504,Z4532,Z504,Z504⟩,⟨(R u27 Z1377 27),Z5431,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2368,(R Z6869 u46 46),Z2368,Z2368⟩,⟨Z3267,Z7505,Z3267,Z3267⟩⟩,⟨⟨Z717,(R (R Z4768 u8 8) u72 72),Z717,Z717⟩,⟨Z1529,Z5852,Z1529,Z1529⟩,⟨(R Z2591 u98 98),(R Z6973 u6 6),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3512,(R Z7674 u46 46),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4867 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,Z6434,Z1801,Z1801⟩,⟨(R u120 Z2841 120),Z7084,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3824⟩⟩,⟨⟨⟨Z181,Z4276,Z181,Z181⟩,⟨Z1196,Z5319,Z1196,Z1196⟩,⟨Z2230,(R (R Z6787 u46 46) u80 80),Z2230,Z2230⟩,⟨Z3102,(R Z7402 u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u91 Z557 91),Z4604,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z5511,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2407 u39 39),(R Z6894 u6 6),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u120 Z3299 120),(R Z7541 u40 40),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4793 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1551,Z6026,Z1551,Z1551⟩,⟨Z2650,(R (R Z7001 u6 6) u40 40),Z2650,Z2650⟩,⟨Z3570,Z7713,Z3570,Z3570⟩⟩,⟨⟨Z1029,(R (R Z4896 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u34 Z1834 34),Z6514,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z7111,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4016 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1092 u69 69),Z4954,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u120 Z2054 120),Z6676,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2942 121),(R Z7190 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4388,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u120 Z1242 120),Z5361,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2257,(R Z6812 u46 46),Z2257,Z2257⟩,⟨Z3188,(R Z7435 u80 80),Z3188,Z3188⟩⟩,⟨⟨(R Z613 u80 80),Z4724,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,Z5607,Z1447,Z1447⟩,⟨Z2464,(R (R (R Z6938 u6 6) u40 40) u80 80),Z2464,Z2464⟩,⟨Z3353,(R Z7605 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z901,(R (R Z4816 u8 8) u72 72),Z901,Z901⟩,⟨Z1620,(R Z6100 u6 6),Z1620,Z1620⟩,⟨(R u120 Z2690 120),(R (R Z7025 u6 6) u46 46),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3708,(R Z7798 u40 40),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1130 118),Z5029,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2162,(R Z6727 u6 6),Z2162,Z2162⟩,⟨(R u121 Z2974 121),(R Z7221 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z481,Z4476,Z481,Z481⟩,⟨Z1347,Z5409,Z1347,Z1347⟩,⟨Z2274,Z6849,Z2274,Z2274⟩,⟨Z3233,(R Z7472 u80 80),Z3233,Z3233⟩⟩,⟨⟨Z671,(R (R Z4753 u8 8) u72 72),Z671,Z671⟩,⟨Z1508,Z5780,Z1508,Z1508⟩,⟨(R u121 Z2525 121),(R Z6957 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3439,(R Z7654 u46 46),Z3439,Z3439⟩⟩,⟨⟨Z931,(R (R Z4847 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1658 u80 80),Z6366,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u120 (R u118 Z2794 118) 120),(R Z7070 u80 80),(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩,⟨Z3776,Z7832,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4192,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z5177,Z1158,Z1158⟩,⟨Z2214,(R Z6756 u40 40),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7266 u40 40) u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z509,Z4552,Z509,Z509⟩,⟨(R u91 Z1381 91),Z5451,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),Z6874,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3274,Z7511,Z3274,Z3274⟩⟩,⟨⟨(R u77 Z761 77),(R (R Z4776 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1535,Z5862,Z1535,Z1535⟩,⟨Z2618,(R Z6977 u6 6),Z2618,Z2618⟩,⟨Z3521,Z7680,Z3521,Z3521⟩⟩,⟨⟨Z985,(R (R Z4876 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1814 u103 103),Z6452,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2850,Z7091,Z2850,Z2850⟩,Z3835⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4304,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1200,Z5324,Z1200,Z1200⟩,⟨Z2236,(R Z6792 u80 80),Z2236,Z2236⟩,⟨(R u57 Z3112 57),(R Z7409 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z578,Z4624,Z578,Z578⟩,⟨(R u27 Z1399 27),Z5533,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,(R Z6899 u6 6),Z2418,Z2418⟩,⟨Z3303,(R Z7546 u46 46),Z3303,Z3303⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4798 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1564 27),(R Z6046 u6 6),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2657,(R Z7005 u6 6),Z2657,Z2657⟩,⟨Z3613,(R Z7719 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z1038,(R (R Z4903 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1851,(R Z6570 u40 40),Z1851,Z1851⟩,⟨(R u120 Z2903 120),(R Z7120 u40 40),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4032 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z4965,Z1096,Z1096⟩,⟨(R u121 Z2096 121),(R Z6713 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R Z7198 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4412,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5371,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2262,(R Z6821 u40 40),Z2262,Z2262⟩,⟨Z3197,(R Z7443 u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4735 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1476 77),Z5709,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2473,(R (R Z6942 u6 6) u80 80),Z2473,Z2473⟩,⟨Z3382,(R Z7619 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z908,(R (R Z4823 u8 8) u72 72),Z908,Z908⟩,⟨Z1629,(R Z6138 u40 40),Z1629,Z1629⟩,⟨Z2697,(R Z7030 u6 6),Z2697,Z2697⟩,⟨Z3716,(R (R Z7803 u40 40) u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4116,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u118 Z1134 118),Z5076,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2168 u98 98),(R Z6733 u80 80),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2978 121),Z7231,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z486,Z4492,Z486,Z486⟩,⟨Z1353,Z5417,Z1353,Z1353⟩,⟨(R u101 Z2310 101),Z6854,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3257,(R (R Z7478 u46 46) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u77 Z703 77),(R (R Z4758 u8 8) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1512,Z5789,Z1512,Z1512⟩,⟨(R u34 Z2544 34),(R Z6962 u6 6),(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3471,(R Z7663 u40 40),Z3471,Z3471⟩⟩,⟨⟨Z935,(R (R Z4853 u8 8) u72 72),Z935,Z935⟩,⟨(R u34 Z1726 34),Z6386,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R Z7075 u80 80),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩,⟨Z3792,(R Z7839 u46 46),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z161,Z4208,Z161,Z161⟩,⟨Z1178,Z5208,Z1178,Z1178⟩,⟨Z2221,Z6762,Z2221,Z2221⟩,⟨Z3074,(R Z7272 u46 46),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z518 27),Z4568,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z5462,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,(R Z6884 u6 6),Z2382,Z2382⟩,⟨Z3283,Z7518,Z3283,Z3283⟩⟩,⟨⟨Z770,(R (R Z4785 u8 8) u72 72),Z770,Z770⟩,⟨Z1540,Z5974,Z1540,Z1540⟩,⟨Z2639,(R Z6983 u6 6),Z2639,Z2639⟩,⟨Z3546,Z7700,Z3546,Z3546⟩⟩,⟨⟨Z1005,(R (R Z4884 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u34 Z1820 34),Z6468,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u120 (R u118 Z2888 118) 120),(R Z7099 u40 40),(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4320,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1206,Z5328,Z1206,Z1206⟩,⟨Z2242,Z6797,Z2242,Z2242⟩,⟨(R u121 Z3137 121),(R (R Z7415 u40 40) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z588,Z4648,Z588,Z588⟩,⟨(R u27 Z1403 27),Z5544,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2429 u103 103),(R Z6905 u6 6),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u120 Z3307 120),(R Z7553 u46 46),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4802 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R Z6066 u6 6),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2667,(R (R (R Z7010 u6 6) u40 40) u46 46),Z2667,Z2667⟩,⟨Z3632,(R Z7769 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z1042,Z4908,Z1042,Z1042⟩,⟨Z1862,Z6594,Z1862,Z1862⟩,⟨(R u57 Z2924 57),Z7127,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25866 ok25866)
