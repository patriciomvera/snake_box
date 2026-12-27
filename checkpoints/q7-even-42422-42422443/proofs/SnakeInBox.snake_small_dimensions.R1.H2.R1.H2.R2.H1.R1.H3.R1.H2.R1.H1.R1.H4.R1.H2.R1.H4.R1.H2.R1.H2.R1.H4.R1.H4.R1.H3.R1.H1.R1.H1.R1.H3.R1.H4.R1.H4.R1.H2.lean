import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s20236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080981567977685078) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 11812044848) (lf 57727649128457) (lf 57727649128457)) (lf 7047012361) (lf 141303956185273)) (node (node (lf 95667176464518) (lf 7084333437505344225310) (lf 95667176464518) (lf 95667176464518)) (node (lf 62126769446959) (lf 8781695110963702595632) (lf 62126769446959) (lf 62126769446959)) (lf 1007707) (lf 70926889394241)) (node (node (lf 101715094446217) (lf 9298167937122211463254) (lf 101715094446217) (lf 101715094446217)) (lf 12953526453) (lf 1892455) (lf 3359035)) (node (node (lf 8191075032088930599054) (lf 9127690248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8523358271) (lf 62129856946257) (lf 3416479))) (node (node (node (lf 1335443) (lf 7896161310237346398232) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 14898937936) (lf 128105521160329) (lf 128105521160329)) (lf 6375989319) (lf 2072701)) (node (node (lf 10134659219) (lf 8855401020266358947884) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1071984262045859944) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 105785658228184424395685918) (lf 9482770506746634698944)) (node (node (lf 102265185861787) (lf 9127223304) (lf 102265185861787) (lf 102265185861787)) (lf 12819341499) (lf 136904835916005) (lf 3227975)) (node (node (lf 123705863954577) (lf 9530114062) (lf 123705863954577) (lf 123705863954577)) (lf 9371810785588751483038) (lf 141303419363561) (lf 1080947480969019403))) (node (node (node (lf 4764852231) (lf 6641602571436743295004) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350181) (lf 7305757407988951777294) (lf 33538393350181) (lf 33538393350181)) (lf 1761367) (lf 115457138711704186634747966)) (node (node (lf 86321931657349) (lf 8265006135112823734324) (lf 86321931657349) (lf 86321931657349)) (lf 101716973625493) (lf 6510338081) (lf 3260687)) (node (node (lf 103914654638229) (lf 13289021510) (lf 103914654638229) (lf 103914654638229)) (lf 33539064438813) (lf 62129722712165) (lf 3195229)) (node (node (lf 1859747) (lf 96767358402586) (lf 1859747) (lf 1859747)) (lf 141300197744801) (lf 2056419) (lf 837753103238774808))) (node (node (node (lf 92919001391241) (lf 8855392004271011168284) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221927) (lf 891800692518862880) (lf 131403519221927) (lf 131403519221927)) (lf 991319) (lf 2105473)) (node (node (lf 10671546515) (lf 9371954901322555981888) (lf 10671546515) (lf 10671546515)) (lf 1564851) (lf 140752589668512) (lf 3211553)) (node (node (lf 88521357615247) (lf 891811142040076302) (lf 88521357615247) (lf 88521357615247)) (lf 103916399599773) (lf 110621361578709332567834670) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 10738303008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 680003) (lf 16980549861) (lf 1008893187614048286)))) (node (node (node (node (lf 155655) (lf 1080989264559079524) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 12617121852) (lf 97318121824393) (lf 97318121824393)) (lf 1477237857751449608) (lf 1121531563521933496)) (node (node (lf 97316511015049) (lf 9150593953745941037086) (lf 97316511015049) (lf 97316511015049)) (node (lf 11216124835161333678124) (lf 8781541995173441486908) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8389353557) (lf 70926084087873)) (node (node (lf 828746454143238280) (lf 9150666047623862812768) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953526441) (lf 131407277777095) (lf 3522875)) (node (node (lf 1318945) (lf 8781289765007005958152) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 70926084202577) (lf 3441023))) (node (node (node (lf 2483200005) (lf 8265105198911463276568) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 17180917840) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6375989263) (lf 8658067517)) (node (node (lf 7748434236364146507923) (lf 9371954890327439704108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 483379) (lf 139653010940118) (lf 3260675)) (node (node (lf 18143888236565) (lf 806232303356608520) (lf 18143888236565) (lf 18143888236565)) (lf 12819325083) (lf 136904835915945) (lf 3260747)) (node (node (lf 123705863938193) (lf 130851414065166) (lf 123705863938193) (lf 123705863938193)) (lf 35738221944865) (lf 140753663541480) (lf 1008900880973979692))) (node (node (node (lf 13355786375) (lf 9297933718055750565916) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 8781541969884674048014) (lf 11879686309) (lf 11879686309)) (lf 1108007568553951430) (lf 141304358985951)) (node (node (lf 117110136316053) (lf 9298239976024551850036) (lf 117110136316053) (lf 117110136316053)) (lf 6936804533563976614036) (lf 1056865) (lf 3195157)) (node (node (lf 103364831715476) (lf 1466448) (lf 103364831715476) (lf 103364831715476)) (lf 68723839311925) (lf 13429734148749317144620) (lf 3342685)) (node (node (lf 55528894341157) (lf 122056126218266) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728417) (lf 1859763) (lf 1143997877900525592))) (node (node (node (lf 756688309476966532) (lf 9298167905236374257692) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 1153009474127659040) (lf 11745419407) (lf 11745419407)) (lf 8120967253) (lf 70927023841345)) (node (node (lf 14429642887) (lf 9298276011418640646208) (lf 14429642887) (lf 14429642887)) (lf 1564823) (lf 126459139874978) (lf 3309861)) (node (node (lf 122606352326807) (lf 16576774224) (lf 122606352326807) (lf 122606352326807)) (lf 139101174472861) (lf 140203907735783) (lf 3359091)) (node (node (lf 11745435815) (lf 103365099356196) (lf 11745435815) (lf 11745435815)) (lf 1630279) (lf 16443547829) (lf 783720902826508332)))) (node (node (node (node (lf 548883) (lf 6346382606463792283672) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 130854501072956) (lf 97318121808009) (lf 97318121808009)) (lf 745539) (lf 8389615675)) (node (node (lf 96766755192968) (lf 8264925065921484406828) (lf 96766755192968) (lf 96766755192968)) (node (lf 97318524493969) (lf 1153030364848586822) (lf 97318524493969) (lf 97318524493969)) (lf 1567320846489042972) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 9372063005305799114848) (lf 32437673631771) (lf 32437673631771)) (lf 16711622825) (lf 127008828350631) (lf 3350935)) (node (node (lf 10625612834976808796184) (lf 846751502105542664) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953575583) (lf 62129722695761) (lf 85771571191836))) (node (node (node (lf 11074183301) (lf 9150593950447406153752) (lf 11074183301) (lf 11074183301)) (node (lf 12550774947) (lf 140752387571806) (lf 12550774947) (lf 12550774947)) (lf 14295916691) (lf 141304224768189)) (node (node (lf 83418980840616371656237074) (lf 8855301942174068244526) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1466531) (lf 139652943757470) (lf 3383707)) (node (node (lf 4093878299) (lf 12013748250) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 1117024664621465828) (lf 3211601)) (node (node (lf 123708011454609) (lf 103364025614356) (lf 123708011454609) (lf 123708011454609)) (lf 96718788228421268288241696) (lf 111830139851395718072385586) (lf 1080969471201927232))) (node (node (node (lf 13355901063) (lf 9297969746852769595420) (lf 13355901063) (lf 13355901063)) (node (lf 103365905588388) (lf 1044916484390387732) (lf 103365905588388) (lf 103365905588388)) (lf 9076798001593970114710) (lf 140204578824415)) (node (node (lf 7822230220957885309074) (lf 9298167921729048674362) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 9002857884217955877012) (lf 8657838113) (lf 3162395)) (node (node (lf 52229017165851) (lf 15570108467) (lf 52229017165851) (lf 52229017165851)) (lf 33538661785629) (lf 1957999) (lf 3342687)) (node (node (lf 99517145063587) (lf 140747824168986) (lf 99517145063587) (lf 99517145063587)) (lf 141300197630113) (lf 8121131109) (lf 837755302262030364))) (node (node (node (lf 221195) (lf 9298239962830412316700) (lf 221195) (lf 221195)) (node (lf 16040452239) (lf 7305757420083579682852) (lf 16040452239) (lf 16040452239)) (lf 8120868889) (lf 70927023743073)) (node (node (lf 2214797333) (lf 8855401042256591503444) (lf 2214797333) (lf 2214797333)) (lf 2023575) (lf 59930430971941) (lf 3260721)) (node (node (lf 87421577519247) (lf 87970057289736) (lf 87421577519247) (lf 87421577519247)) (lf 7084401006900703232156) (lf 139654084813030) (lf 3252619)) (node (node (lf 15503515811) (lf 127554355527716) (lf 15503515811) (lf 15503515811)) (lf 14362927238) (lf 974951) (lf 1135001673762045996)))) (node (node (node (node (lf 1204357) (lf 9297861658262689251352) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 127556637229126) (lf 128104447385737) (lf 128104447385737)) (lf 5436465223) (lf 17114833147)) (node (node (lf 1204243) (lf 7084387488397454164012) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1153043558988234832) (lf 132503030833297) (lf 132503030833297)) (lf 69825364451359) (lf 141303419248833)) (node (node (lf 85232590957989897410068490) (lf 9298276037806919712880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 11584834534455804051482) (lf 9076870067985174806694) (lf 3522881)) (node (node (lf 88521357631633) (lf 90169483231246) (lf 88521357631633) (lf 88521357631633)) (lf 17114325179) (lf 62129722499121) (lf 131951059927107))) (node (node (node (lf 1006706695) (lf 8264898035527627112476) (lf 1006706695) (lf 1006706695)) (node (lf 12483674284) (lf 15972810860) (lf 12483674284) (lf 12483674284)) (lf 696341) (lf 139105000128700)) (node (node (lf 99516071190675) (lf 8855446057362144362542) (lf 99516071190675) (lf 99516071190675)) (lf 93091568025198314593337380) (lf 8657838175) (lf 3293449)) (node (node (lf 4093878293) (lf 12616958003) (lf 4093878293) (lf 4093878293)) (lf 68723839311931) (lf 1117024664621465768) (lf 3342673)) (node (node (lf 11208532131) (lf 9932996628) (lf 11208532131) (lf 11208532131)) (lf 106115691421873) (lf 2007251) (lf 1144037459110920259))) (node (node (node (lf 9740061028098481635332) (lf 8265006121918684200988) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702695) (lf 999883785980477466) (lf 11879702695) (lf 11879702695)) (lf 5839167513) (lf 9445881521099734106302)) (node (node (lf 10268893331) (lf 9150548936441364922432) (lf 10268893331) (lf 10268893331)) (lf 1564857) (lf 70925010214945) (lf 3326235)) (node (node (lf 52228882915343) (lf 2023532) (lf 52228882915343) (lf 52228882915343)) (lf 95509714816837451367415836) (lf 69826572574767) (lf 3244397)) (node (node (lf 6641602578041397330052) (lf 108862389141536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 16980582645) (lf 1080949682140479516))) (node (node (node (lf 9961593105864873598986) (lf 9372080982320913285148) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1450033) (lf 1044931877553176624) (lf 1450033) (lf 1450033)) (lf 991257) (lf 70926889590881)) (node (node (lf 84122774184073) (lf 9150666041026793046100) (lf 84122774184073) (lf 84122774184073)) (lf 8120639541) (lf 16443580645) (lf 3391797)) (node (node (lf 122608365592731) (lf 108860778528776) (lf 122608365592731) (lf 122608365592731)) (lf 1564735) (lf 139654017630382) (lf 3449251)) (node (node (lf 1384489) (lf 108863462883376) (lf 1384489) (lf 1384489)) (lf 663623) (lf 2023639) (lf 1080966174814896186))))) (node (node (node (node (node (lf 155653) (lf 1080987065535823968) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 130853695766576) (lf 97318121824421) (lf 97318121824421)) (lf 860241) (lf 1153058410315284712)) (node (node (lf 95668115996815) (lf 8855220868584682405918) (lf 95668115996815) (lf 95668115996815)) (node (lf 62126769446957) (lf 1071953475720282160) (lf 62126769446957) (lf 62126769446957)) (lf 745499) (lf 70926621089889)) (node (node (lf 101715631349897) (lf 9150666042126304673878) (lf 101715631349897) (lf 101715631349897)) (lf 12416622761) (lf 61029942616163) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 130851011411976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341807) (lf 62129856946225) (lf 3359103))) (node (node (node (lf 89070240841860) (lf 8265096191712208519192) (lf 89070240841860) (lf 89070240841860)) (node (lf 6789194545579406164104) (lf 15570108496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7449731143) (lf 8389615725)) (node (node (lf 10403094675) (lf 8855446056262632734764) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 140202833862871) (lf 9482770504547611443392)) (node (node (lf 102265051635858) (lf 12013600776) (lf 102265051635858) (lf 102265051635858)) (lf 12685107355) (lf 128108608659625) (lf 3375433)) (node (node (lf 88521223381137) (lf 122055320911886) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 132507192074417) (lf 1080947480969371672))) (node (node (node (lf 9597689991) (lf 6862963500321660567580) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 846754800640425998) (lf 59926672416805) (lf 59926672416805)) (lf 6376054855) (lf 115457138711704186634616894)) (node (node (lf 117108525703317) (lf 9298023803242437673012) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 70925010329681) (lf 3293455)) (node (node (lf 87971467575444) (lf 13288529990) (lf 87971467575444) (lf 87971467575444)) (lf 68723570860077) (lf 68727060930667) (lf 3244381)) (node (node (lf 1351717) (lf 103364428267546) (lf 1351717) (lf 1351717)) (lf 141300197728441) (lf 2056403) (lf 1008889889079164952))) (node (node (node (lf 6198790635083801870468) (lf 8855401011470265925660) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015240155279) (lf 8191246169420499304480) (lf 105015240155279) (lf 105015240155279)) (lf 712729) (lf 70927023841401)) (node (node (lf 14429642899) (lf 9150666030031676768320) (lf 14429642899) (lf 14429642899)) (lf 1466535) (lf 17181712544) (lf 3277089)) (node (node (lf 105014166282395) (lf 1112497969141694478) (lf 105014166282395) (lf 105014166282395)) (lf 139100906021037) (lf 110620845065368920025317422) (lf 3211631)) (node (node (lf 8412526040113757855876) (lf 130852622024736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 811075) (lf 16980549845) (lf 1080950781652107294)))) (node (node (node (node (lf 286727) (lf 1117024658647875696) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 122058407919676) (lf 128104984289447) (lf 128104984289447)) (lf 745551) (lf 1153058410315186360)) (node (node (lf 97317584773263) (lf 9150666011339979096094) (lf 97317584773263) (lf 97317584773263)) (node (lf 11216124835161333678120) (lf 9445624781828193304636) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 8389402709) (lf 116061638501487749844697152)) (node (node (lf 828750302635278472) (lf 9298240000213807661152) (lf 828750302635278472) (lf 828750302635278472)) (lf 12953526425) (lf 131407277777063) (lf 3277117)) (node (node (lf 35736342749213) (lf 666607517010395144) (lf 35736342749213) (lf 35736342749213)) (lf 8523341855) (lf 70926084202545) (lf 3506559))) (node (node (node (lf 10000343173) (lf 8855401009271242670104) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034107016) (lf 127558247841886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7449731087) (lf 8389566573)) (node (node (lf 1220629) (lf 9150666019036560490540) (lf 1220629) (lf 1220629)) (lf 417811) (lf 123160269340830) (lf 3326211)) (node (node (lf 33537319477275) (lf 806241099449761800) (lf 33537319477275) (lf 33537319477275)) (lf 16845889723) (lf 132506789388457) (lf 3293515)) (node (node (lf 123708011454621) (lf 140747018862606) (lf 123708011454621) (lf 123708011454621)) (lf 70922862567473) (lf 132507124957360) (lf 1080958476085649452))) (node (node (node (lf 10134610055) (lf 9371720694350722990108) (lf 10134610055) (lf 10134610055)) (node (lf 12685025453) (lf 9445624756539425865742) (lf 12685025453) (lf 12685025453)) (lf 1108007568553951382) (lf 141304358887647)) (node (node (lf 117110136348821) (lf 8265006138411358617658) (lf 117110136348821) (lf 117110136348821)) (lf 9002857885867424759972) (lf 794657) (lf 3227925)) (node (node (lf 1302559) (lf 974928) (lf 1302559) (lf 1302559)) (lf 35738221912093) (lf 13429788193594314407980) (lf 3162463)) (node (node (lf 88255274414894044227608610) (lf 127553684439066) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 106115288670369) (lf 1728691) (lf 711654512695427100))) (node (node (node (lf 756688309946753158) (lf 9371954881531346681884) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040452263) (lf 9445732852826087604256) (lf 16040452263) (lf 16040452263)) (lf 6510256153) (lf 70927023808625)) (node (node (lf 7895918115861830975622) (lf 9372062987713613070400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2023615) (lf 1876069) (lf 3326245)) (node (node (lf 105014166282383) (lf 78074452492296) (lf 105014166282383) (lf 105014166282383)) (lf 103915996946589) (lf 132507192058031) (lf 3391859)) (node (node (lf 11342766215) (lf 108862657576996) (lf 11342766215) (lf 11342766215)) (lf 98531217821735768159698950) (lf 16443416757) (lf 864785696119324716)))) (node (node (node (node (lf 548899) (lf 7084252369413516525592) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 140750105870396) (lf 128104984289445) (lf 128104984289445)) (lf 876611) (lf 8523833451)) (node (node (lf 96767761850510) (lf 6862999537914772619308) (lf 96767761850510) (lf 96767761850510)) (node (lf 106114751783057) (lf 999907976175927366) (lf 106114751783057) (lf 106114751783057)) (lf 1567320846086340636) (lf 141304224686305)) (node (node (lf 85232590831888008332066826) (lf 9372081019704308629600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16711622809) (lf 131407143297191) (lf 3375425)) (node (node (lf 10625756950164884652056) (lf 1044909887320621064) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 17114341567) (lf 62129722695729) (lf 94567664214060))) (node (node (node (lf 1220741) (lf 9298167903037351002136) (lf 1220741) (lf 1220741)) (node (lf 12550791331) (lf 15570141288) (lf 12550791331) (lf 12550791331)) (lf 14430134419) (lf 141304224719037)) (node (node (lf 83418980840616371454885892) (lf 8855392014166615818286) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466515) (lf 1843297) (lf 3178761)) (node (node (lf 33537319477269) (lf 12013830180) (lf 33537319477269) (lf 33537319477269)) (lf 35738222026805) (lf 9150666052579048063144) (lf 3244369)) (node (node (lf 8265006124671624773784) (lf 108861583835156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 96718788228421268288176160) (lf 2023669) (lf 1008923970718318603))) (node (node (node (lf 13356032135) (lf 7084387479601361141788) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7305757414586021543962) (lf 1433647) (lf 1433647)) (lf 6510272597) (lf 140204578693311)) (node (node (lf 7822230218758660702340) (lf 9150666026733141884986) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 516153) (lf 8657838161) (lf 3195163)) (node (node (lf 18144022421519) (lf 15570722920) (lf 18144022421519) (lf 18144022421519)) (lf 68723570810909) (lf 69826572574827) (lf 3514795)) (node (node (lf 125905424130211) (lf 90170691190816) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 8121131061) (lf 864776900026302492))) (node (node (node (lf 1171471) (lf 9372026939125384740892) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 891802893421166628) (lf 131403384938639) (lf 131403384938639)) (lf 991329) (lf 70927023743041)) (node (node (lf 1677893641) (lf 9150548947436481200212) (lf 1677893641) (lf 1677893641)) (lf 9076653869361316282518) (lf 64328745918501) (lf 3309873)) (node (node (lf 122606218076311) (lf 90169080578056) (lf 122606218076311) (lf 122606218076311)) (lf 9298023808194401697964) (lf 131957436235950) (lf 3375481)) (node (node (lf 15503581351) (lf 11006738468) (lf 15503581351) (lf 15503581351)) (lf 15436669062) (lf 2040055) (lf 1008901983707070510)))) (node (node (node (node (lf 1335429) (lf 8264852997332330070040) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 13288439878) (lf 101716705222793) (lf 101716705222793)) (lf 6376005711) (lf 16980598971)) (node (node (lf 1543675923) (lf 8265006130714777223212) (lf 1543675923) (lf 1543675923)) (node (lf 106114751733905) (lf 127550597431376) (lf 106114751733905) (lf 106114751733905)) (lf 105785658228184424664186958) (lf 9482770506747171700960)) (node (node (lf 102815008776339) (lf 9372063014101892137072) (lf 102815008776339) (lf 102815008776339)) (lf 11585104751533025091634) (lf 1908841) (lf 3547567)) (node (node (lf 88521357598865) (lf 96766553096206) (lf 88521357598865) (lf 88521357598865)) (lf 12819226783) (lf 70926084153393) (lf 954846689523949592))) (node (node (node (lf 4764803079) (lf 8855193845887406506012) (lf 4764803079) (lf 4764803079)) (node (lf 12483657890) (lf 17180917868) (lf 12483657890) (lf 12483657890)) (lf 14295916693) (lf 140754468896956)) (node (node (lf 117108257235091) (lf 9150666020136072118318) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593337364) (lf 6510338081) (lf 3162383)) (node (node (lf 88521223397525) (lf 12617932860) (lf 88521223397525) (lf 88521223397525)) (lf 33539064504365) (lf 1117024664621449384) (lf 3211609)) (node (node (lf 1351843) (lf 130851816718356) (lf 1351843) (lf 1351843)) (lf 106115691421857) (lf 2007219) (lf 1117024657037197323))) (node (node (node (lf 84122371432583) (lf 9150449837458353291292) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819243183) (lf 792721500716531744) (lf 12819243183) (lf 12819243183)) (lf 794711) (lf 9445881521099733975230)) (node (node (lf 10671562903) (lf 8855446067257749012544) (lf 10671562903) (lf 10671562903)) (lf 1515687) (lf 141302345490593) (lf 3408159)) (node (node (lf 86441664369572614550798358) (lf 15972810803) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95509714830349899516968988) (lf 69826438324271) (lf 3260781)) (node (node (lf 8412526040113757855906) (lf 10738073632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 9445602264933327044768) (lf 16712114405) (lf 1116978479159509020))) (node (node (node (lf 96217938927759) (lf 6420223629252828135454) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 96764271657008) (lf 35737416622125) (lf 35737416622125)) (lf 12691900407449786155032) (lf 70926889590849)) (node (node (lf 88520954929289) (lf 8412724221582542372950) (lf 88520954929289) (lf 88520954929289)) (lf 4362543145) (lf 15638241445) (lf 3424565)) (node (node (lf 122606218043535) (lf 9127460872) (lf 122606218043535) (lf 122606218043535)) (lf 4362592315) (lf 1974385) (lf 3187075)) (node (node (lf 26940786647049) (lf 11811815472) (lf 26940786647049) (lf 26940786647049)) (lf 5436399625) (lf 2039929) (lf 1080969473349779520))))) (node (node (node (node (node (lf 286725) (lf 1117015862554853472) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 140749300564016) (lf 92919941079177) (lf 92919941079177)) (lf 663561) (lf 9445854497302812360888)) (node (node (lf 95668115988614) (lf 8855301933377975222302) (lf 95668115988614) (lf 95668115988614)) (node (lf 62126769446953) (lf 8191246184813662093372) (lf 62126769446953) (lf 62126769446953)) (lf 6376087579) (lf 70926621089857)) (node (node (lf 720660063086346376) (lf 9298239994716249522262) (lf 720660063086346376) (lf 720660063086346376)) (lf 12416622745) (lf 131407277777123) (lf 3440955)) (node (node (lf 8191210140627843104910) (lf 140746616209416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341791) (lf 62129856913489) (lf 3383707))) (node (node (node (lf 1409359877) (lf 8855392002071987912728) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 884816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5302181903) (lf 8658067565)) (node (node (lf 14161191059) (lf 9150593961442522431532) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 123710025162911) (lf 9482761497348356702400)) (node (node (lf 102265185853586) (lf 16577003528) (lf 102265185853586) (lf 102265185853586)) (lf 16845873339) (lf 136905372803303) (lf 3162443)) (node (node (lf 123705863938201) (lf 127552879132686) (lf 123705863938201) (lf 123705863938201)) (lf 35738356162593) (lf 141303419363505) (lf 1080949679992627228))) (node (node (node (lf 10134560903) (lf 7084324429206577840156) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 8191246159524894654478) (lf 59927477755949) (lf 59927477755949)) (lf 122609976631495) (lf 115457138711701987074490430)) (node (node (lf 99516071190661) (lf 8855401024664405458996) (lf 99516071190661) (lf 99516071190661)) (lf 134702859460773) (lf 53332689952801) (lf 3326223)) (node (node (lf 103364831715482) (lf 16577511494) (lf 103364831715482) (lf 103364831715482)) (lf 35738221977645) (lf 68727060930661) (lf 3277149)) (node (node (lf 55528894275619) (lf 108861986488346) (lf 55528894275619) (lf 55528894275619)) (lf 106115557105825) (lf 2056371) (lf 1080947483117223960))) (node (node (node (lf 684626317392527492) (lf 8855446047466539712540) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131404458762415) (lf 8781541979780278698016) (lf 131404458762415) (lf 131404458762415)) (lf 8120885273) (lf 70927023841393)) (node (node (lf 10671546503) (lf 9298239982621621616704) (lf 10671546503) (lf 10671546503)) (lf 1466519) (lf 15504023779) (lf 3326241)) (node (node (lf 122606352326811) (lf 891811143248035872) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472885) (lf 110621361578709332567638062) (lf 3285391)) (node (node (lf 3154452519) (lf 140748226822176) (lf 3154452519) (lf 3154452519)) (lf 1876181) (lf 16980549813) (lf 1008898685172187176)))) (node (node (node (node (lf 548871) (lf 1135039057157390448) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 127555966140476) (lf 128104447402121) (lf 128104447402121)) (lf 876623) (lf 2056315)) (node (node (lf 97317584773257) (lf 8265105207707556298792) (lf 97317584773257) (lf 97317584773257)) (node (lf 11216124835161333661736) (lf 999902477678149692) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1567320846489043028) (lf 141304359002361)) (node (node (lf 828750302635262088) (lf 9372026976508780085344) (lf 828750302635262088) (lf 828750302635262088)) (lf 16711688377) (lf 128108608413863) (lf 3309885)) (node (node (lf 35736342749209) (lf 738665111048454152) (lf 35736342749209) (lf 35736342749209)) (lf 12953575611) (lf 62129856716849) (lf 3539327))) (node (node (node (lf 11074084997) (lf 9150548914451132366872) (lf 11074084997) (lf 11074084997)) (node (lf 11745468579) (lf 14899052638) (lf 11745468579) (lf 11745468579)) (lf 1513271053890756686) (lf 8389500989)) (node (node (lf 29139004497941) (lf 9298239971626505338924) (lf 29139004497941) (lf 29139004497941)) (lf 1482931) (lf 139653010940062) (lf 3449251)) (node (node (lf 2214830107) (lf 12013649934) (lf 2214830107) (lf 2214830107)) (lf 16845856923) (lf 136904835899561) (lf 3342667)) (node (node (lf 106113677861009) (lf 84672327663636) (lf 106113677861009) (lf 106113677861009)) (lf 70922862567457) (lf 140753663541424) (lf 1116987273641484332))) (node (node (node (lf 11208351879) (lf 6862999529118679597084) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 8781650056275731136526) (lf 12684992677) (lf 12684992677)) (lf 1108003719927611542) (lf 141304358887615)) (node (node (lf 6641530511650192507012) (lf 8855401027962940342330) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9002857885867424759956) (lf 8657838161) (lf 3293461)) (node (node (lf 18144022454287) (lf 2023504) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311917) (lf 13429788191944845590572) (lf 3211615)) (node (node (lf 88255274378863047984037892) (lf 10335649818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197695665) (lf 9224480056518695862450) (lf 774704907478728732))) (node (node (node (lf 756688309946753156) (lf 8855464061865049227292) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12819226767) (lf 1044923081728786464) (lf 12819226767) (lf 12819226767)) (lf 991317) (lf 70927023808609)) (node (node (lf 1253401) (lf 9372081002112122585152) (lf 1253401) (lf 1253401)) (lf 1368215) (lf 59930162520101) (lf 3178801)) (node (node (lf 122606352326799) (lf 81372987424776) (lf 122606352326799) (lf 122606352326799)) (lf 139100905971885) (lf 140203907735727) (lf 3424627)) (node (node (lf 15503532199) (lf 11006509092) (lf 15503532199) (lf 15503532199)) (lf 127008023044231) (lf 991351) (lf 1008900884195442732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264843990133075312664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 13288210502) (lf 101716168319113) (lf 101716168319113)) (lf 876635) (lf 8523833435)) (node (node (lf 792721505079378056) (lf 7084360466799689891884) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030849681) (lf 1071965570348187718) (lf 132503030849681) (lf 132503030849681)) (lf 1567320846488993820) (lf 141304224555201)) (node (node (lf 85232590957989897477251082) (lf 9150666049822886068324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 9150449853405299277976) (lf 9076870068535266394278) (lf 3408193)) (node (node (lf 10625756967207516225564) (lf 74774039101448) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12819325103) (lf 70926084186193) (lf 123154966773827))) (node (node (node (lf 1351813) (lf 9298239960631389061144) (lf 1351813) (lf 1351813)) (node (lf 102266259734690) (lf 130857453863016) (lf 102266259734690) (lf 102266259734690)) (lf 117661972979858) (lf 140754468946164)) (node (node (lf 83418980840616371656237060) (lf 8265105211006091182126) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1482805) (lf 794719) (lf 3227913)) (node (node (lf 2214830101) (lf 12013928496) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 1080992019110461608) (lf 3260753)) (node (node (lf 8265006124671624741008) (lf 9932767252) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96718788228421268019740704) (lf 2056437) (lf 1080987063388209163))) (node (node (node (lf 1122313) (lf 8264979100320919928860) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 891797393983979546) (lf 61026184060943) (lf 61026184060943)) (lf 712789) (lf 140203773386943)) (node (node (lf 7822230220957683957892) (lf 8265105220901695832128) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730989123072213014) (lf 6510223393) (lf 3244315)) (node (node (lf 34636831121423) (lf 15570231400) (lf 34636831121423) (lf 34636831121423)) (lf 68723570745373) (lf 62129856929839) (lf 3178861)) (node (node (lf 99517413531813) (lf 96767761055776) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595545776) (lf 8389566565) (lf 954848892573876252))) (node (node (node (lf 9961593097067773902854) (lf 9298275991627431346204) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458745999) (lf 90167201890340) (lf 131404458745999) (lf 131404458745999)) (lf 794649) (lf 70927023611969)) (node (node (lf 2214797321) (lf 8855446078252865290324) (lf 2214797321) (lf 2214797321)) (lf 1515577) (lf 15638241507) (lf 3326257)) (node (node (lf 105014032031887) (lf 96766150443016) (lf 105014032031887) (lf 105014032031887)) (lf 9298023808194401632412) (lf 139654084812974) (lf 3408249)) (node (node (lf 15503515783) (lf 130852890460196) (lf 15503515783) (lf 15503515783)) (lf 126458200121478) (lf 2089207) (lf 1080959577745129518)))) (node (node (node (node (lf 1204359) (lf 8855148807692109463576) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 130855172161606) (lf 128105521225897) (lf 128105521225897)) (lf 7449747535) (lf 17114816699)) (node (node (lf 1812111379) (lf 8855301941074556616748) (lf 1812111379) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 1071984262045827152) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 105784551419033653416149022) (lf 9482770506747171700928)) (node (node (lf 837756402579759250) (lf 9372081028500401651824) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 66527500738601) (lf 3162439)) (node (node (lf 123705863954585) (lf 103363622961166) (lf 123705863954585) (lf 123705863954585)) (lf 17114325167) (lf 62129454063665) (lf 1008889885857349643))) (node (node (node (lf 1543626759) (lf 9297915703657241051164) (lf 1543626759) (lf 1543626759)) (node (lf 12483674274) (lf 140753461313646) (lf 12483674274) (lf 12483674274)) (lf 16443416725) (lf 2089087)) (node (node (lf 117108525670547) (lf 7084387492795500675124) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447589) (lf 6510338129) (lf 3211535)) (node (node (lf 103914654638235) (lf 16577429564) (lf 103914654638235) (lf 103914654638235)) (lf 33539064504349) (lf 7449976939) (lf 3227993)) (node (node (lf 15235063971) (lf 87971265249306) (lf 15235063971) (lf 15235063971)) (lf 106115691323553) (lf 2023635) (lf 1117024657037197379))) (node (node (node (lf 92919001325703) (lf 9298023790048298139676) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702671) (lf 8191147090228696973344) (lf 11879702671) (lf 11879702671)) (lf 8120967255) (lf 9445881518900173848766)) (node (node (lf 10268893319) (lf 9150593972437638709312) (lf 10268893319) (lf 10268893319)) (lf 1515671) (lf 17181712606) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 15973376110) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115557187757) (lf 69826438094895) (lf 3309933)) (node (node (lf 8412490009117514285188) (lf 122056528871456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602263833815416992) (lf 16712114389) (lf 1134992877669023772))) (node (node (node (lf 783713206245908614) (lf 7084306415907579953182) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622121) (lf 8781650074967428808752) (lf 35737416622121) (lf 35737416622121)) (lf 778331) (lf 70926889525345)) (node (node (lf 88520954912905) (lf 8855446079352376918102) (lf 88520954912905) (lf 88520954912905)) (lf 4362543129) (lf 16443547813) (lf 3359031)) (node (node (lf 122608365592719) (lf 122054918258696) (lf 122608365592719) (lf 122608365592719)) (lf 4362592303) (lf 62129856946281) (lf 3219847)) (node (node (lf 57727649128485) (lf 122057602613296) (lf 57727649128485) (lf 57727649128485)) (lf 860231) (lf 8658034793) (lf 1135012668878323776))))) (node (node (node (node (node (lf 90119) (lf 1135030261064368224) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 108864268189756) (lf 128104447402149) (lf 128104447402149)) (lf 860169) (lf 1153058410315284664)) (node (node (lf 88520417992841) (lf 8855401012569777553438) (lf 88520417992841) (lf 88520417992841)) (node (lf 11216124826914795126824) (lf 891816087560699964) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8389402715) (lf 70926620958785)) (node (node (lf 828750302635278484) (lf 9372026971011221946454) (lf 828750302635278484) (lf 828750302635278484)) (lf 16711622837) (lf 128108608643271) (lf 3506491)) (node (node (lf 8191210140627843072142) (lf 8190993954647226564616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8523341883) (lf 62129856913457) (lf 3408255))) (node (node (node (lf 2483101701) (lf 9150539907251877609496) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 15972810832) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7449862223) (lf 70926889492541)) (node (node (lf 10403111059) (lf 9298167914032467279916) (lf 10403111059) (lf 10403111059)) (lf 434227) (lf 140202699579551) (lf 3162371)) (node (node (lf 1286173) (lf 806222407751811080) (lf 1286173) (lf 1286173)) (lf 138001394393243) (lf 132506789404841) (lf 3195211)) (node (node (lf 106113677893777) (lf 9530343438) (lf 106113677893777) (lf 106113677893777)) (lf 35738222010401) (lf 141303419314353) (lf 864785690951942188))) (node (node (node (lf 11208302727) (lf 8264916049926136627228) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 891790798793261070) (lf 59927477723173) (lf 59927477723173)) (lf 122609976533143) (lf 141304358985967)) (node (node (lf 117108257235077) (lf 9298167918430513791028) (lf 117108257235077) (lf 117108257235077)) (lf 134702859460757) (lf 794705) (lf 3178773)) (node (node (lf 103364630364308) (lf 655411) (lf 103364630364308) (lf 103364630364308)) (lf 35738221977629) (lf 13429788193594314408036) (lf 3293533)) (node (node (lf 55528894308389) (lf 10335420442) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728433) (lf 1859795) (lf 1134990678645768216))) (node (node (node (lf 756683911430455428) (lf 9150593952646429409308) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403519221903) (lf 999887084515360800) (lf 131403519221903) (lf 131403519221903)) (lf 794709) (lf 70927023841377)) (node (node (lf 14429708439) (lf 9372026958916594040896) (lf 14429708439) (lf 14429708439)) (lf 1564839) (lf 15504007331) (lf 3195173)) (node (node (lf 88521357582479) (lf 891811144321777712) (lf 88521357582479) (lf 88521357582479)) (lf 106115557073053) (lf 110621361578709332299202606) (lf 3309935)) (node (node (lf 11342766243) (lf 96768029491236) (lf 11342766243) (lf 11342766243)) (lf 15302557828) (lf 16443547861) (lf 1080956279210246184)))) (node (node (node (node (lf 155659) (lf 1144046256412147824) (lf 155659) (lf 155659)) (node (lf 101716705222821) (lf 12617351228) (lf 101716705222821) (lf 101716705222821)) (lf 647179) (lf 8523849851)) (node (node (lf 87970662170760) (lf 8855446054063609479208) (lf 87970662170760) (lf 87970662170760)) (node (lf 106114751783081) (lf 108858899562566) (lf 106114751783081) (lf 106114751783081)) (lf 1567305452923551772) (lf 141304358969569)) (node (node (lf 1269787) (lf 9298276029010826690656) (lf 1269787) (lf 1269787)) (lf 12416524441) (lf 131407143526599) (lf 3326269)) (node (node (lf 53330676293657) (lf 792708306576998408) (lf 53330676293657) (lf 53330676293657)) (lf 12953575599) (lf 70926084186217) (lf 3211649))) (node (node (node (lf 1122437) (lf 8855446045267516456984) (lf 1122437) (lf 1122437)) (node (lf 12550791341) (lf 130856782774366) (lf 12550791341) (lf 12550791341)) (lf 14430150867) (lf 114852675792889672658419772)) (node (node (lf 83418980732527781374738436) (lf 9372026947921477763116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1532083) (lf 1144037465621446814) (lf 3547567)) (node (node (lf 1946378261) (lf 10335182874) (lf 1946378261) (lf 1946378261)) (lf 9224227824150620029082) (lf 136905372803241) (lf 3178833)) (node (node (lf 123705863905425) (lf 87970862596116) (lf 123705863905425) (lf 123705863905425)) (lf 70922862469153) (lf 140753663492272) (lf 1080959575597277230))) (node (node (node (lf 13355835527) (lf 7084360458003596869660) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 7305757411287486660628) (lf 103915728511141) (lf 103915728511141)) (lf 1108007568553853078) (lf 141304358756543)) (node (node (lf 7822122132367603810436) (lf 8855446063959214129210) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9002839869819446395028) (lf 6510223393) (lf 3326229)) (node (node (lf 34636831121435) (lf 14898937907) (lf 34636831121435) (lf 34636831121435)) (lf 68723839311901) (lf 13429788193594314358828) (lf 3318163)) (node (node (lf 88255274414894044227608580) (lf 130852219371546) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 141300197695649) (lf 8389599349) (lf 810733704497758236))) (node (node (node (lf 122891) (lf 9150666010240467468316) (lf 122891) (lf 122891)) (node (lf 16040583343) (lf 792723699739787300) (lf 16040583343) (lf 16040583343)) (lf 696345) (lf 70927023808577)) (node (node (lf 18143619751945) (lf 8265105231896812109908) (lf 18143619751945) (lf 18143619751945)) (lf 2023591) (lf 64328745951333) (lf 3211569)) (node (node (lf 122608365609119) (lf 84671522357256) (lf 122608365609119) (lf 122608365609119)) (lf 139100905906333) (lf 140203773452463) (lf 3539315)) (node (node (lf 11745419427) (lf 122056797306916) (lf 11745419427) (lf 11745419427)) (lf 15436792007) (lf 1040503) (lf 1080958478233501740)))) (node (node (node (node (lf 1106053) (lf 8855139800492854706200) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 122059079008326) (lf 128105521160357) (lf 128105521160357)) (lf 12175328519692063621130) (lf 8523833403)) (node (node (lf 96767761850504) (lf 9297969755648862617644) (lf 96767761850504) (lf 96767761850504)) (node (lf 106114751766673) (lf 122053039210576) (lf 106114751766673) (lf 106114751766673)) (lf 1826911) (lf 141303956250849)) (node (node (lf 85232590957988797898440714) (lf 9298240002412830916708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 9076843046387410583718) (lf 3440961)) (node (node (lf 10625756967207516209176) (lf 87970459942926) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12819325087) (lf 70926084186161) (lf 131951059927051))) (node (node (node (lf 1105927) (lf 7084306414808068325404) (lf 1105927) (lf 1105927)) (node (lf 11678351522) (lf 140753058660456) (lf 11678351522) (lf 11678351522)) (lf 1744981) (lf 140754468946108)) (node (node (lf 86321931657363) (lf 8855401021365870575662) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 6510338129) (lf 3260681)) (node (node (lf 4093911069) (lf 16577331248) (lf 4093911069) (lf 4093911069)) (lf 35738222026781) (lf 1117020816129425576) (lf 3293521)) (node (node (lf 1335331) (lf 127553281785876) (lf 1335331) (lf 1335331)) (lf 96718788228420168508112928) (lf 2007267) (lf 1080987063388209219))) (node (node (node (lf 2751668233) (lf 9297996768450533867548) (lf 2751668233) (lf 2751668233)) (node (lf 61026049777679) (lf 8781541976481743814682) (lf 61026049777679) (lf 61026049777679)) (lf 8120885333) (lf 9445881521099734106334)) (node (node (lf 7822230220957885309060) (lf 8855401031261475225664) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515699) (lf 8657838113) (lf 3293467)) (node (node (lf 52229017165839) (lf 1466476) (lf 52229017165839) (lf 52229017165839)) (lf 95509714830349899919622172) (lf 62129856897071) (lf 3195245)) (node (node (lf 125905424130181) (lf 103364830920736) (lf 125905424130181) (lf 125905424130181)) (lf 9445602264933595545760) (lf 8389566517) (lf 1008892088102420508))) (node (node (node (lf 9961593105863866925062) (lf 9372062967922403770396) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715618958) (lf 8560181059691454447664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8120967193) (lf 70926889590897)) (node (node (lf 88520954929301) (lf 9150593983432754987092) (lf 88520954929301) (lf 88520954929301)) (lf 3825639449) (lf 15369789605) (lf 3375413)) (node (node (lf 122606218076303) (lf 103363220307976) (lf 122606218076303) (lf 122606218076303)) (lf 9298023808193998979228) (lf 1144046262788341934) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 103365904662576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 126458200121478) (lf 2023655) (lf 1080962876280012852)))) (node (node (node (node (lf 1335431) (lf 8855301930079440338968) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 140750776959046) (lf 128104984289417) (lf 128104984289417)) (lf 5436465167) (lf 139654890217658)) (node (node (lf 5570207763) (lf 9298023798844391161900) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827497320616) (lf 130849266565200) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 105785658228184424664121374) (lf 9482770506747171569856)) (node (node (lf 86871888846994) (lf 9372081032898448162936) (lf 86871888846994) (lf 86871888846994)) (lf 11585104751532957909018) (lf 132506789404901) (lf 3211591)) (node (node (lf 106113677910161) (lf 108861181181966) (lf 106113677910161) (lf 106113677910161)) (lf 17114325151) (lf 70926083956785) (lf 1008889885857701912))) (node (node (node (lf 2617368583) (lf 6420241642551826022428) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7305631307199385174030) (lf 1417261) (lf 1417261)) (lf 134154714497172) (lf 70927023726687)) (node (node (lf 117110136283283) (lf 8264979113515059462196) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 8657838175) (lf 3244303)) (node (node (lf 103914386186389) (lf 13288128563) (lf 103914386186389) (lf 103914386186389)) (lf 68723570860085) (lf 8255283307) (lf 3178845)) (node (node (lf 1368227) (lf 90170288537626) (lf 1368227) (lf 1368227)) (lf 141300197744817) (lf 2023603) (lf 702645114417414168))) (node (node (node (lf 92919001325701) (lf 9371810766343270563868) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040468655) (lf 7305757417884556427296) (lf 16040468655) (lf 16040468655)) (lf 6510272537) (lf 9408965512754617893054)) (node (node (lf 14429659287) (lf 9298167925027583557696) (lf 14429659287) (lf 14429659287)) (lf 2023609) (lf 15101313184) (lf 3178785)) (node (node (lf 88521357615255) (lf 15972884590) (lf 88521357615255) (lf 88521357615255)) (lf 103916399665325) (lf 110621361578709332567834702) (lf 3342701)) (node (node (lf 8412526037914533249156) (lf 127554087092256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 581699) (lf 16712114357) (lf 1144000076923781148))) (node (node (node (lf 86871083442310) (lf 8855193846986918133790) (lf 86871083442310) (lf 86871083442310)) (node (lf 62125695688745) (lf 1044931877821808688) (lf 62125695688745) (lf 62125695688745)) (lf 745555) (lf 70926889525313)) (node (node (lf 101715631349909) (lf 9150593984532266614870) (lf 101715631349909) (lf 101715631349909)) (lf 8120705081) (lf 1099005867797004452) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 127552476479496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4362592287) (lf 70926084202605) (lf 3391869)) (node (node (lf 57727112224777) (lf 127555160834096) (lf 57727112224777) (lf 57727112224777)) (lf 581641) (lf 113643749955258445950943288) (lf 1008923973939626070))))))
set_option maxRecDepth 524288 in
private def p20236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b45104191947e10640c88127026204e44e38ad513691bd638886f4832328fc20c8a25147e2ce420c8b4503221034316854b0eae1d6c3be87650dde1c2c1448253148a021259cca3f083210845108a3f168a0eac0958a3f08322ce45144191848a06425a2c4230832289a592c60105e52bce5a2854a93230ffc4c8412b947e10640958a0894c709441388b248ed71dac2d84a478c96291a3a9c01f03b91d161388af2825728fc2108419144228fc2128419134228fc20c8a25147e10644ed81370752103420582450ea6052c0bb81450c5a152c3aa87570eb61dec3be87650da21b84385874514c604aa3a9ca3f0832108c51382790dbb09c45a1440f8ea61b720c8c23f04822d0453a412b881e102c4e3812b14ca044c1ad8191136a026415a80ed01a11ade3b286b696ab036c5824b5382a2130407a819296a3123c5a7ca490e612d360bb8ad496971d5c3be8730947f28fc50346c98efa1b225a4c0f1015d1b2e3b886ca968f06ec0ef4b3b8da21dec36f4b3584e215d2372c7110dc92bc62fc8af0947f2cd451f4b3982da2c8a59ac62d14352ca61d4819495e708f400f8084952b0f0417986010d492a4e144819504a6052c0424a8b8992123251fca3f14292a2632a84ac950f192c2ba4a8583760762539c30b07a529c625c849087ab0c241ea4a65881e102c5794a63886e124a52fc7650e15295e1228a1a947f28fc520c41f133d28fe51f841b148205b450b4a41940e290420d8a6315261d6c3b2874514bd294e2d086470ae9293e3b286e29483107c20e8a71147e052c0bb8a4113b228fc0a5841f083a29c413c8a4f02562712527c9c5081a29cc207840b0eaa1dec368811504e20c5c525c23d165208e2524c77d0e81291e2d08574948b007c59c4a41883a103454a8a6514ae152c1d4812b0eae1df437084d5032928fe20f841d14e2106c2068b3b149e29245238a4514962904325854b0eb61d943a28a5f14a628fa52fc40b168d293e20f841d14e22cec20d840d15122a145458a87166a152c3ad87650e8a293c52f8a5389b612b2527c40b099e1244093812d026a294c56a8a4e9647136c5914a8988362d245448a169693107420f8a711676287a544ca8909b610745918a1c9513107c20e8a7115112d1e2678b3e968b1d6c5668490951309e44ec83a915121df4377828904a62d0e04180850086025a544c40d0eae29ce2a58a1a94e329c45238245148129c611f8a73150e2a241218b4114e129ce11f8241048a29cc54a8b4184e218ea59fc13709212cee20f899f081a286c2a587570efa1bbc2028b3b12f22cf6021808700fd2cee59e80431676021259ec279012e020c59dc25305120eac1d78a5e96730d5c59bc31704792cd6545864b15112a4e2068a93150a09142a54b338de61cda598c5f90bea12a2597c1bb00452cb62d18572965708540344b2983760942593c5a50ae92c960dd823c9647192c2564b21805e01a258fc6310c6617323c2c78507612c7612681bb03b92c6e2758b19886e0f9a58bc24f05392c562a583cf8eba1d1a1e0c3c1079e0bca589c2b30562008a588c10300c92c3e1388084961b09c404046f38e9e1bca585c4c7099212d454c4b09954e0fca583c221020201a2582c06700ca0c3c0834b0382ce05ac179475d8e9e1d72580c03507cd2bfe187810a95cf038c22546bb8bea0e64573465b8bea196a359c6bb0ef61aca396c72d082d1ad63b886b48c1717cc3054afd8d7a2bee3be8756863b0aa418e4af985ba0b640bf47858e261e0e3c287828c0b17cc188860495ef12140ac811295eb0ba41ed4af3813a044a578c42f08991c16176817e8e031d2c3bd872e8df71e1438046ad8df60c6c3568704953f17cc29686048b17167c2cb858b153d2bbe1c883da95db0e742b947778bca0b3a15dc2a705751c5e2fa86190cad1be638b87790eed0b4615682d0830b1be43ba418183020ba40c24aeb825e26f238cc77d0dc11abe35787188ed317cc2ef83070c091ac635887690b612ba627285168df31e0437c4ae78c3a196a572c6190b992b8e15785f50c3a1732165c2ad05950b3e15682ce95c3184418dc2a9063518ee0dd823685930ab416446378c7616d431b4adf8bf2037c217844a95bb17cc2ed845695b7178431c8ad98b8213fa37ec5f315b10ed62f1863886fb0df41da82d50dfa1c4a234c5f308d10f762fb81f109ce1452086c5b50b8610fa082c10d05ba04121ecc3dd05b20f6256cc3110bba182248dc8e3123219a448d4ad782ca2b56051811e95a70f341df82f2904f17cc188860a8457037c0854227844e0b6c115445786221822229c457104e20b4229883090430c4c30544698626182222bc45d1052115c411445d88ba11a44104ad18bb6180a567c07f0102019c03280e707360c3c5534acd8eca1d12565c0fd01991ba63a786e89593095403bc06f00ed2b1e12e8080958b007c00d821f00cd2b0e033806515830c3c1124abf86160f6a38ec77b0e392af62c185488dfb1e1437e4abb8422019a55cc47d093d2ade00f8ab58a120fca559c04100ed2ac610c8066955f1dec35d4aad81f60bca555c77b0da12aa6369877d0d7903062788548816f02dc0608022954f17dc0f682f283af0e6430e832e83a7074c0eb8022954b01241f94aa383da145245dc0df0895082e10e820b05e50a0e141827b1175) (ReplayFast.packedGroup 6 0x30fe3628738987b053403a46eb8dd61d7a61dcb4f092930e62418724986f2abc3764b2b82022caa61ac50d05e530ce00e806898631b143964c2f81da034a616c75d0dfd30ae020842500e9222623c8888982f03d460b4c29893a11041f84c2787e2111c5824c2584aa01e2322c04907e619141f84ac988562b22611c62509a21252610c2f90bd9302604e8c08983f052c07f474b872e048a317c74b0c5d30760a581928bcf179c60dc42f087d299601c8a6496ab2d540324c19829a03fa60bc03917f13056073844e957b14f455e40898086022259cc20d16712e962418c0909762aac5d24c13884e1aa2608c30505991e3e367874884d309a43c74c0f82f605f41794ac788661132044c089158d303605284450869302e38485b098130544242811282eb012c02682f282e305d40b84b3b890605340898b3b0325301e31b84e3100d30160808b5a9807007c0ef4c018aea147c2bc4bff896212ac5fec64b09c52d2621c8b4897f711bc0c94bf982ae13045f58bf783262fd652786c097e700b403280690422024a5f8c0f905e52fbe02982f297d710a45f54a65829a299403a4bed813a02ba5f5c15700e92db60dd8b6c97d3026409246d58d961b52274c1c109d11a9e35380b2965f177c5974be7861208925f2c259046d2f8e214815900f1074605180cd03a2008a197c61b065d2f86218843e97bf05b459e4bdd810e09cc5818b3c97b7021c0218b0c97b30c0c1654bd78a020fda5eac27104792f4e392874c97a30cb409146b397461acc02c4bcd88522f32597c3070c0d035e0518b2e81a3035c00c80d0979f05840424b7f82c22dfa5e6c15900e92eee0178bba979708240314bc98d4a1a8c5e3c6190cbd2f16040819901092f0e27285149783094c1434bbf80fe012c1794bbd885e112a5d1c42b1745045e2418116955b040c5564bad888e03aa3abc47d17590e561ca87568f17103c3c58642977701240324bb98c9612a25dbc09d025e044a5dac2f301c203940114bb3813a044a5d8c6250b2e153a5d7c50907dd2eb625a848e975701240114ba98c4a165c2a54ba795be0fc25d2c73f091d1c463888788974700e45644ba18c96097c2ba4b9f956a005c1f34b9d811a087c07e806a9737023410f802f00cd2e662fd80ed08f52e5e046821f05452e5628083f28e2b0ec438187149727010c0438b64895f15e425785011723110415c4b8f809e2e361298084971706e40114b89890604525c3c43b0b992e16384878c9707152c5c0c41509211de609d877896ff04ec56a4b7d89ee13f42e64b7b887a033a5bcc5db0a42139427f4b778c961a825bac0fb041114c6280853096df00c45b74b6b805e012403347819556120c3c08112960f0b543c44af78872123a567caab0906045c3c0c0110d510f2e1de83ca8eff14242b9477d84b20bca07fc03900e903de07b80ff05e51a9e0e286a68ef7013c04247798146033a285c50b03ed1dc612a8ab28edf056423b876d801201d23b5c53d04aa15923b0c04f1569086e03582098412086c1794727809e01fa38dc04916d519160218ace8bff00ac583447780e22bda22ec47708b90c7e154831e86330aa418c45ed8bda17fa321c5ef0c8519062f7864487d717bc32042b987be0faa08cc0710231045e0388116822b01c408a411380e2044a03cc06f00f10a9e15382b880eb01bc03a47098e361c22388c7790e4d0b563bc82d48d571c44355470f8e221c3a375c7110dd51b6638886d88d9f1c4436746c58e221b12392c77d0e491b9e3be86e68e9f1e043b5474b8f021dfa381c7810e051c363a7870c8e7b1dc439e47218ee21c82354c77b0d511a9e3bd86a68e571dec3b047298ef61d2a2d8c76f0b611c9e3b685b0882f1ca420b47258e4e105a37fc72b082d1aa6392841685ab1bfc16a40158d520052355c6ab00291a9e3538014956710940378ab295cf10cc5734a9f86222a7a574c5f715d120862f9882095a317cc56844578be6115a32bc5f50cad197e2fa865e8cb317d432c46098be61822301c5f30c0519762fa865c81530acc05446078be6181a166c2ad0599145e2fb8516954717dc55145158bee145245dc5f9117511262fc844888a317e4228444b8bf2112a227c5f9089d2b762968adc8117022c0278ac696e7023455dc049005a2aea5b8c2490c752dbe17980ff058203325b6c24903b9084e10981dc96d700b45974b69843608240b1815f05e52d9e046804916cb03f401580648ecf1d3c3b34b6389ea13e42e64b618c7e15925afc2530ac50f2e1e58b5b808a2d6a5aec3bd04ca0a8a5adc04705e52d6629e856480db00a4057406b80d6005c0364b5784be08da5a2c62d0921085e07a84cb032d078e10b82f283b7078c00d81da84e70134139808082e305c41794b3984420bca371c849034e227a369c77d0da51ade35b86e28e830bcc026826901091c6638c87408a3314ec29c84e50a312a360bb8a8c95e7275c09689c283af0abc0eb4a8d823e291600e807e948718b42a5478f84da0bca345c78f0d150cbe1578397065d28fe09b813113792646206840b0c5a2bca3b2c4d109211d5e157832e8da309c411b444d8bf2113220cc6d1015e1dec363419187520a22095ca3f032204ac20c842514861084546816d167a26420c8ca3f084a10640c889a08e1706ec11d4191825628fc21084190322)) (q (ReplayFast.packedGroup 6 0x34f657d86ee9a77028c09f845e87230c8c1ba418387220f4a08dc3970236060a69cc13709762d1438c8b289a6f1cac3764d3589a20eb40ca4d33808600b45894d31841e0b040ed4d2f829234740a24d2d878a0dda695c5f70bf2013c1fb4d2982c20482535c4b7099a29aa693c5f707ed3496241847d14b1348e0a5863d093d0e5611d8395046d324e2628c929a43008408e4cbf8282058465f4d1f8e62325245ec031058622f268ec0a302492efe2f482ca96072c0c5df4ceb8bf2039c17945338bee14ca5f7cad3053d2d862138b608e03036c08342fb881a1c0210dc08d0435079617d81e4967704b459d4acf80e22b3a3c0c0710f011c5e38b8cea86832fbc0c0433786820cda5d2c12d17491dae2c1876a830b0be40c24115825a0452666c4db199929960128a6498c700ac6314d1b80a22eb264dc02b193532760168c9c99bf0e0466f4c87849a321a109c24904252c8e0b28b2299c70d946714831860a20c268cc0df15e12b9e2fc8ae6953f176c54f42c58b9a0b140f04d17811a0f141524d1581b6061a689c3af051134461c782769a1f160c2b14d0d995a008a685c21900d5342623e849c8ab3156424f470188fa12dc2aa855b192a1c0424f4d0784be0a820e8c02b01462d9407e813b011a01a4066830303a20892155c25f19190aa601580fd0ef1045e15582a9022d2bb657685709a0b13942918aa298c303dc6304cbf814632fa64fc031193d340e266842c9a0313ec5804b75899e123a10dc21b00ca2dd4033421b808e0114556821a99fb059467e4cff84960c8412d823499fb04f408f4cfb864208e267cc0090dc21b240574cf78626181a67ac4d5196533ce06f83f0817302e40114cf188fa1242604c12918112fb60948bec9953292457d848f082a1522614c4291851304e0ab8429097611f46544b85885e11221f5c47d18250a9e1c3861706362e141f54185854e06142384cef814604725c5c053171533b606f810699d7197435d839306e933a612f8b7095e728fc5794c118bd603246084ce78df62b822ebc5d7057533962978826854f174c1534ce3860217941654ce18bb2180a66fc66919bb183c3214cdb821a031a2b2c42b0ac9336661f8be299a7177c6694cd7807a00fc16a42cd860e0b3266ac10d0769334e183860899a3094c1514b558736019403380e516aa04040f482f2999f177423441f383e609da666c64f02de12b2654cca909391d46362875099970c3c1794cc9805a0af410a81d8998f0ca40904cc5850e0bec1444cc384820642660c2f304d20c8411a4cbf8646047265ec1fb050d316e09f8c5a99772e8c12a8c36994f329c11e4c37986e0a1a65cc4cf0859085e1d48216996f0c3c1114cb5860a0b22659c0f103252cae0168b2a9933013c39b8c990ece10542af45658aca01da658c329046932be5a7849082a700f40a980748ea7005c3a945658d861d9c2b24cad803e0f741f94cab805a2db2654c7510d8a01d2653c6bb0af10456241814d0229329609280210469328e053815f023d328618182c8993f0b0c0ec463b849a18ea5a6c13f1699327610281b903b1326e05080f901a5326639b872f0ece1ca424f849b0296110404283f704a614042b34c97810a06840404c95896e324e20d842c992300bc1f34b2d84ce2cb2647c41d0b0210b2646c3230471322e3c486429913120c0968112968b04dc25d847d168930a623e8729155e12ec5f58157006e30a2643c1bb190b0c8c11d4c838bc610fa5f7c021014e20a40c343d580a22fba14dc29b07a922f60dd81e091332d1c12843d7809e0fc2185c30b07ad224e00b8c0280c7300c03147ff88c21ffa421c70d06b5031e2f186348177031c05d802286830d2c1a8834111790cf6421833710820ccc422433790860cdc19e88949087210c4498347113132060eb85749063032441840d981ba03640114c7f883e01da63ec26b04de0bca63dc4f50a0a13a23b7caab155e10a43b74c21880627fa47fc0e3004523de0dd802d03bd23ce2fb85f50af120c62f582ce88ef11dc507882d848227ca414c39b072e08f21bec37d106220a4239882c906311e423a88fe86fb116c23084631061079613e81e506f923be20f807888ef090c12289e888e3174c610446b80922c82232c05107e5117e01880cc88bb0a2461b8ab288b32f8c554847688a7114c22e846508be116447b446591e611ac47f445d88e2117423288ee98f32d6c0344c778a7a10743544c758b3210b2593c64b164d31ce33084e298bf04f462f4c71829611042504c6f8eda044a636c04907e131ae23e841b0e49039607280db00c931a639f849098cf18fc24f4c6582ca12aa322c02f0c892f2e5568bca976f120c5db470f88721d5a2a2c70f0e9115062a28541082d1b6636c874898c70404630c2bf01992f2e0468bca98bf0c8c0918c5d804208ea532c0ef0252027405786c7155e2aac5324c5b81460c8c0914c59969e10b262bc56b18ab07cc28a41ef80462c4c0f782f298a70e241f54c5184ea05ac0414c4f80922ad2626cadd0dfa0f9a22bc6a30d42176422b4c4b809e0202624c60f07d50ec61c083b086ff0dfc1d84c478c32196a538c47d14e1084e01a81bb09f6084a32fc39f0cbd311635487550a951d2e3a58ad4970f10f45c34417882e310e566848c95af04ec56b45338be614ca620c0f3015d) (ReplayFast.packedGroup 6 0x123a131c445088e2524695857b0afe28a41e3879f163e098a0a8c0ef062a05440968c5b138d0c56504882301ea132c09b862d02a21e744e3848309221d24372831482a303bc02783f30a020f5c220853d0aa2288426f84271bca054451489c70b4e17a20a8c4bb02a2357c69f80111ab61d32419c0a3064e355a40ec13717651e7e1e3864f963e193a2f4c04f00660fcc28683d7162617a46ef4263894a128c3bd869d04c62c923cec177172d193e35286a10c02193c1794295852a1c9a077cdd3011203bc3cf897881df03bc2c080890f3e1e74082896d01e2207426a8832903b0224094881d02ee25ba3cec79f01de14f4044810512da13544be80f109be04d43ce4c83880625fa40fc47d191e013c1f9850107ae11042c0841d0e6e1cbc3b387291b022e3c24e4295852a1dea40ec7270ef60a54149881d0316207a419c04f172a0a423cfc40501dd0a462c08c8f0e6e1ce4372876703262e3c6c040ef852203bc5288089080e262a077c08901de25ea20cc0991a1903be6e98a15004a03bc09a879f08722e5c0a58177138e027420c8bb68f3f04d429e8089144212ec08284df0f3b1c3c3cf879d1b91208e2038a228bd3039c5cb4291811225ec14889b4862b378c0c94291826a03bc0448dd3142a013c1eb84cb07e6141c2868949129a37a42238445020a10e441185a715a620cc3bd829104c60bcc6f08601062a192429d85e90b9920ce56985a702fa129c1058de0904728a427186251046320c4194de99ba628541eb84cb088228842138de31bcf064c68487290dbd379623e84270a7a15fc31f85f10abe1cac39f4de382962e5a54cc4bb1531378617986010a761a7418a84fb09f22c7c1684ddf809e34ac5698ddf0c022f243518263073e1dea6efc17105e6098c0424ddd814a03526edc177010937660bb84aa8e6b1cd465c4dd78c421252148c085052201fa6e9c3ff07f2374a6eac31702492fa60a58be89ba702244bd44d989b216242164dd182ee34726e7c0a31aad3736241812d0be1368e3128da29b970f1c3524c8d849632326e4c3eb0e7d371e19181489b8b04e45d9c62d09292c1e3698bb2874f0e9c58346eb8dd615226e1c02f16252d7e3b38b5e9b830ff45114dbf8f021cfa6dec44311f936ee06f844e9afb2d2c6be4db9899e12dc4ee4db7883a106c5174db5894a112a6d9c24b046d1f7e1a48848841f1f643e986730fbd080e12d820f04060bca658c25b19611db60a6876d191135c6191837092c70c8c092496192c2258c2e64a4d883a2932633c42b090a05646334c058056019c602806a86172b4c185426184c235c26d8c13f15a914e62fb85f30a7136be1298b6e9b5b0ab415881d88773096c1dc829c9ae309941794cff837633fc64f8203037600c464f820f05e60f546b8457584a615d25b7c5a716dd2e5e12e877a96df0f1c14f42a18b4e0f1c15043d187a2169c5cb48af82762dba3b4c769113b2274457866f11552c5e1e28b169b5714245d784650ae22bb422585c30cb536a63128d9a96af092c5ab4da7959a124a1fac04907e936962e1863489d3141c2744cab842232aa3fec3d5088e0fda0d5c80703561ff26d1c53d0afe151a6d0c4150919367e313880c96df028c5b74d9d849208ea683c24b0b46341a6cdc57f1ad536662f985f50d45365e2a1848c9b2b059469dc13d06460482668c5a70a1234ec2328cd10415364e29e85810a9535f629e85810a9134ee2d38509156a14e423280530c020bcc668c2650c9a15da3b2c1f919a117c631287648bdf17bc2f8855e99370b0c69d44499afa112a165c4490b7210bc6ac8c9b02820b2a6c8c4271a7d35562608d5499e312ec6784d8f8086021c5584d8d879204f40d94a9d8b06164c54e4d8b875e065a6c0c41d1b01362629385aa956300b45584d878e7e124a6c2c0f3025e02ba6c1c16d0109360629e85629aff0f3c2a74d7d885e033a6bdc441029634226bccb39155a01aa6bbc2710ae503de07b80ce9aeb05b4138877a9ae718b4098849083af075c5254d718142008a6b7c62d1a99108e29e84230d5104ce07881328de3293c378465d872619726b6c0a11981348e1388b351a460212115cae701aa033c182822a9abb01c46ae4d6b8a7a152a6b4c2450c5a2e0e09b8b829acf294c2e642bd8376093415e81e0985f02646174d658bea17dc6b1c2710af1358631e8578966f008404c8b369abf01c46af4d538202354a6afc48517a634fa6aec48318ed06161a4818486d7029c01142c9855a0ac40ef41d583aa0c0c1b582c89ab71b4c6444d59805603e405080ce9a27010c58742158b3e344a102c215040a0bca6abc13f024535562218d3e9aa70b0422f4191848a064264fc1bb193d046e07c80a101d50386070811a993f093464f4d51849a2d02540c5910b022a02550c58d0b3a2a8261ac5ff186a0fca6a0c02d042a35025c7c14b171d22f612688bc948709145214a4582ee29140924d4f95ce008a5d9c12917652cde59b81189a93120c6a44d3d8b2e0ebc69e8bb09a9b065c38c8494988b14f42c18c449a9734f42a74d49825a123a6a3c27502fa0212285c1bf0a15351639f8b44846b06ec11a420780e2120c65c8c770e5d078e10381e29a8732e43c0872e826704cc0cb42358646093411a4d418582076269fc151090a127269ecd3d05192c565a2862d1629))) (q (q (ReplayFast.packedGroup 6 0xb22678cb4b18e91146253839f01ce196c2e1845094bb33c452e461787f225120f5c61710ce07ac43246178c2e21d433e886e8c2f1a0c30b4d4f8726196a2dec5bd087d351655786c695d7351457589ae9a8b04d409689ac9a5f34bc4e54d43805a1d4c0334d2f825a277a0fac97513fe07fc4f341f183e207d4011407d808601f2687c69507b133e633c866710ed33ce2158c4499e312ec25b8a5a90f319b443c4ccb90ce21a4331886a8c2f19e443841eb8cee07aa062c0c50c2d30562f985f50d3507ae43a868310d1031609c8131135902e606280b883cf07ac0f3476f804a10e46c2425d829a1dbc12e4bf99776019c1878cf3020d15660ab847d083e133c35e87310e9a01e42ac8cb8978f01241f8844702f230922a1c54319e129c63128a7092cb055c5fc8cf912c909ce0ab88f881bb010c139806500ce181c06e8cca95b3097c11c41e783ce008a3bacc1515ce0492317c39b0959156e2ad82a68ba7174c23881cf8c5e1dd20e5c02700b100160e78005039516d62da8ad8918f231c19988de8c17292457d860a96a7369c3ad43ed95ce008c1f680e9089d258e0b4816f0409230e0968b52915331dc454489f88fa108c6a248978df60e1a44ac253186914760a58cf486ab052c4b143539afa323a1a8c0f117d90d2e11e8021024909d613a8084868f10c409141c7838e0d1c1aa835111850d1e0e3889f06a622520e3c34b069e0d1c44b41858a3a071c0c246978a4a315a19ec69706790ede156830305e50ece1ce8bc685a70edc16983b2959719cc489491b8cd6246c56588e682170b6c176810a987f2fac61f8c929a1b013c6258d83012d32ce1fc8a06955301240344aa183f608044f8466b8c7a19aa54ec66f15510ee612583b89503166454e4a6b8b322a82285c599150109ae135850a8ed7133c535474b88561daa1fdc0a30e950e1e1c383fa8c8b17c43224ac78376367208dc0450235038e0718ac68d4f00a43534b0987aa2c2264cc4271931116604e812f08b12bde2638af698a300bc27d821907ce076c6088b20986f10a40378aaf0d5200345f54b0384e631445814c358b023602612c0491869306e29e84271a1d108e1ef842282f305e41948d1c980708146024bdd84e205dc28b4b1180862f740438b10977b012410c84fb16422e9e5d38c90969304d45a4476d8e621db43974bb3814a2df25d5c53d185a2af25cbc5c709fd2e0612181cc95fb2bf43b84b778b8e16dc21f48f988563092232c46517790aae12582aa904b209423c88f88e1709343854b3380320074033401b803e006c0334b259596246c58ccacb164919ae335891b15962c62335c66b0ce619944744b258cfe247a565c6850cde2b2a58cc66b0cc62392565c67b12392aa6331866d11bd259e61b807692cb13046594961826a2fe24aec159176e2aa4615495380ee1d4424d49338af215cc32585ae926334bc090476d8da62abc3b6492b80920fcc6828066925314f42c18a42924f05dc256489189b62dda429c4cf0b3232e43988a4915f635a240fc58d083a10b228bc0430109139e0f884e70a2d1ec60a68c2a8c172e042a642cb8596113a301c5dd1835061633d8184867b1494301860b0b6e0b6c28a4337867a0cdc3d8884d066a213a3d8c3450676214a06ec0db01ba01fa30bc9b1025e270a303c081073601fa2e5c9df026a26da2dfc02d180601a21fdc61706350ac62688d8a855f10cc07180a8852b177430341e1809e0fca03ac02b1595017e14a807512ae166402f895d0be2248c2df825303c20abc49981fb050e0fec37689410e56013c5ca8d80855f0abc2df41e184f20b8c16b82b1055a08fc1218933006a07840ec84fb045116fe03a85f1052a09e403a80971246312c1fd894080bf017c03a42af80ea0b8416b85bf05ca0acc6998035124607bc1fd804f1281017e15882af17a9017602f805d004508565998214825304a467a45c985620abc11d45bb882a124a14ac29500eb1ec403a85c90b9616ec2e2881f062a0fe44b0481f80ea101449340759122207c4ab8075155e1e7c20f872f197216444a984cf191e257462780ff87f2250203ac41f00ea03fc4944891883e053409684831122133c36f873f032611bc2474929924600dc6e148a98e5e323a448caaf15561db240fc14b055e0acc09289308f631ec401783f90f3a25923d8c40512510a5614a80890f3f1014491479d85620acc5d545f18086370a2aec85d067e214a18ac0491b850a5614a840512550a566e1804907f2259a0a8c0cf060a0352077c0ef02a2374c0448293880a25e2077c151011203bc18a8c828523013c1eb8cad1a9d03be027815101120fcc28080ef0f3a1354202896f025a160420e853d0456081c148814b031a1c9c3bd829505261ec2115c12d1a8503be07781510112133c115881f12f908ae02783f30a020f5c01985810112323c39b87671b02094c3bd80e709be112c21d83e70456147c2918127111e015c1484315880a0542003c007001a31da131cb19103905466e98a15011225ec0a8882284bb1b7c0c94151862a03bc07a80331292013c69583d707e6141c28684cb02a22d3422389c7025a120c131855d047e09743bd814b02fa064c10586e116de29242f88a288abb120c09683d70a7a17a412e824b0ef6052c25284a70f0222442ae88a88bd31d5439f85491636) (ReplayFast.packedGroup 6 0x2d225a5c4cf071d195632a816f09612d1e65188ae967f18b46d08a4295f313ec6488219005a010c57c4b31805a06ec5e58b25846a0dac1344b198646291257cc06911032c746088b46842f04dc10b440f8c5a103c4404af58c7a15da250c14b0c7a1282574c52915da2ce2099c3a902652b8e123862d026e182a541c253191918762cc861c9503092c1918ca494d726ec04c8029169127664ec819282e3010c0b849d984d2052c28b48d98c5a133c65c873114922bec5c148d58e621ce452486c90dca12540018349032d22163a186cb1691220e21d883316c501fe021807e8ee7091c6bc46b18d621dca440c62d167d006600c8c328ba712042e9487f856e000a1a8c02906a121f60388c388ea71d4c628487b992214d421d843d0a0a359a1c7c3f913b10a8e5fe84b084cb09941c782a290af092c5b745378bee17cc29b44af8296094c2574841850215ca416c2811aed1c1601784fb04322ac46858c910036224c064830506fd05c60fc820d04420a1c0b88b8c8dd736a45a58d5e8183164406044138caa15e21cdc5a51741004e00984130dd6073213bc39b0e0a09da3fec4f108b517ae3a186cb0005077612389d6837b07740ed81bd0bd617323efc0a30066008a38acc1b1a6e0a1a2b7c56f0765148e09d8cee859f0ffc50a407d810e01f2142c5eb06060b3a140c1ed0a462ba213ec27d10fa220413f888484fb09f443d828110fd09f613e82851105116e3168d9c816b10dc64840b18162237422d88d8816311cc23088d4800702d400180b08a43148457447019b0a1a9211ec323027a348411e435f847a0d7c11b4673848e36022f6c4430b9d154e0ab85528b9f010460942ff95f21c020e7c5cf05fe073c2f6450b8a1629e45408a9a8a1729ac2858a7e890f121c392461d8b02280a2ecc37b0e2a176230cca0f105a2802176c2dd05da08a203fc07f010118460f48d108bb318441bd833906350b9617285d88733167c1cc45c78746171a2dac6730b6918262108d548bc312ec6f342078b02081a2ecc2dd0ff9146629c85188b8f19ac59245b58af62c6226cc41d09b103be0c480ee8abb04dc69a45118bb2186431a44ff8102067c04242d18bd60b42255c4cf1b9112a61048bee88670124022844c88630b7457a439d938e04bc4da43998b2a162454143338aba0ccc1a48856835b27c41238a0c81cb03f407281a5033a16d40108cc7055e06b425842b390821f7c42240e5804203940b784ad035b0e641ce40e596620acc00e80fd020600bc556821b01ca10c40d1819b035a12ac07182af08660fcc289850d024214442d5861d15c6196425483e7199e178c35244a98c121784352443196620acc00e80fd01f6040c0178067198a2c2410280e318ca02a42dc85c7086213fc1f340e596620acc08184ad0952066c07280e28b6b0acc00e80fb020600bc0d78067154e16d42588aa501c516d607d82b3020600bc00e81af00ce2a9c26d80fd0bea128c556821b198a08140f4893319a619642da83e699a712ac25884db021a19621cec39d04792fd6241812f15ed2ca609e8165024126be5fa8b288aab26bc09b85548dfb334c37e80d2999309bc11e823706420942304c5db16c618225d4cafb149213343128da1175112662c184991b252f2e0dd824d199126be2aa8139135d296e30d86388def131c52d45d785b20b6c16b82df05ba2f2a2aac55513ad0dae022836a863b039c6da4109861e036402e810885ef1bdc17b411182220c720bac17501090bde17b85d6957f0c2403447738ee611c24d8c1ad157d1bde67386f68ab31ec46a28bec83072be40c14555826a04dc4d840e58092019c0728b088aa711f420f806f099e156463585550aa601e43a8849e9b93107c3b6842c9b4f13ec45e4cf1899a33c45d84cd999b232526cec4830262091c6bf84909b172424485867b11b536162b4869e8773023410f802f0772086a489c21909f62c72488caaf0a7a1aa40068ac887df17e42fb83ee8e0f2444489867b11c10e3e1c6838f04790c06180830903bd103e20a8546863b0e1418e815b081e1c1a6c1c3ab04820a221fac63f16c2159c20a8501093611041fa4b5d8b46087c0468b5d1989360612189f696ab090c0fd8b5499ef021c3224b5186520492536c1e919ee08a2162c03516fa0b1243bcb5118e921ae2018a6c90cf327c050820490bf0c94385485b90ce216c42f866d10b1219e43588770cea219a435c66f0d0e21aa6bec1bb07d933de16c82768a27014c28983f2869f11f43ab834f0919310e23e8bb10c4a12e4621875a96ab160c65d474b84aa16643aa875f0eba126439586f50e6e1d2c1448675191d0dfe06c810680ff2d5403f418b85fe062c1bf4bb587362ed22efc5dd19ed079e01781e716410b362ef82cc91ff177c18382ce81d303a447f4d798c5a364a6afc41d0b12340a66bc0cf01a60b0c0a24cc5998a011c0228d78998b0194033820d1559322e20f841d13512cee04e8b3a92cf14f4215872c8f3f069c472476f813a1dba18ac66b164a23b207fc9490f3e0c5407f461589763422307c2550856259a24cc41d0a7a1d5439585ef0ebe1bd455782550e962b2403c8289198a0e04003849919ae185464542ad883a14f42f78aaf04aa1d2c5648079051233143078381000e126466b8c8a80eb0ab415980749ab7131c6474d57806a)) (q (ReplayFast.packedGroup 6 0x12429483f287031e8c23c87bc831710241c1831b0312078c0c58949142a268451484430c020fa4450825106620f2446b822f1056200450a81af00b619ea117c47505fa23f4348868f120a241c2ec838107622334389822f0f0622dc12a8c4887d317cc0178dbb170a113c1f382e90a5a31e20c5c3830636146c0f18a151452110c2388dbb1142240c239825108da23f419883c911e206940ce88d71062218c44383e90df2062a238c471170a113c41282dd0596197e21c89b488e320ac23c890288130c6c01781e319ee021c02180651b76021c017804300ca33dc25a8a15088623f40ce8b3c863700bc18d84fb0432324429d8af901262ac4685801b11260c4c064837e87d3240c23888c4850b20c414280688637078c25a838309be228c1288331005e015428d88031196024c1f48c4f07ae078420483ed06361c8a1c1c24313d90c6e37d8231045a233c3bd88b90706225c18d890d0c1a197a465c4df096a200c0498a150086137c33dc02f096a110c47e8dbb170a01a441783e70a5a19ea3e8c0490e362b9c1f841e39442078c3e8486789e20d4a148c02f05211f462018a2a8c0f2b7c64841e383c627f2224cae7089111962848465175d078e51081e30c0d1f3601a8d7c83c728b451081e30f9a33dc5de8c4f134627bc51784c70486107c2cc842d129e0ab639b82ad0e5d1f363e68a208f9f095461a449989be131c40141e393fa28c40f18a2c855b126437987670559181e202897c83c728842cc867d14421f3c1fc80970b32017c3e88a171a56013c1eb81e10e4e181c28680e719d6180443389ef09f6078c29d48678386090c3f782510786137c5e447d18ec21f323e7ca210f9a2ef44f785990f9e19f626f84c70cf91f3e510802f0f9a0f5c5de8c4f0b32090c2e1c1e109be131c1f688a3045a08c4128877b119e0cc4073844b0b8610bc32f83e7121a13ac1a982a68f9b0fe450b441599922ce219fc415064d05ae3bd8c9702ce05ac19f46c5995a0fb2331c6bd11f1130e36288c6882b119c2494315862a06c4331433986722b2c46f412f937604bc4e743f58e6e0fd439743f7809e18fc20d84c30e5e105464c872904a614043bd8c7107ed19f60498802882b013c2c484c3084e18fc39b872f19321d9c394850116c20fdc20a8d2087eb1d9c39483f48cf711bc412433b8f9e1f4419d87cc839f19ec0e7434d8cfa0d3219cc67f067121562fa88548e170864433461184321c2a147c28f0c210ab62c182ac87eb109c1fa433f982a2a5217bc06f122100c60188cd6840f107410341e7867e0bda023c04703cd231e0378966918308640168c7916b62ab40498ab0917f06a40d2806a8aef09bc2bb42ef85be0bbc11448af871e2982452c2cd060e03f463c484f936604bc4e2476b909e1dac25c84d114cd226e02483490a262ab403446718cfa19c2427c76b153229a222cc9c7136a11644d0484d899e2972331c80b101e198c4064669921a242c33488da8d1319ac50446838a26355233bc2af004519c6341868911d119966c58665121e1a1446f46658cfe19f433b88dc869b1a2433888ec8673199433e88e086670ccc42688510672213a1a1c343069a232a43cc8a7114a19ec44d4875999633e443c88748e0f00c40518b8b115d17e63838a9d121e19a446e43498bf2349a164c2c9118e2342164c2c906920cfc46542c9917e0ce446041df999e28220dcc0310592077c01081b9019a354c5f841318262284a42ac5e315c919ae09c89b48b6b192c26d86a2826304c44e8433590aa211c19a8858862b19ac18a891b0b6a19dc4754d5599d60f541f84c4789a628121cfc39f188d20f633084dc907320f434088389a8b101c4bd4c61828231826a1c04f18962f3c04b455d8c5215741d6814b1baa0d5a69bc253006e31fa69ac4a309c13486220849a9a3f29246a44d1b944617f45144ac1989e2b025fdcbfb1a9131be37086df0da62abc6374d1180562c5a10ac2151741340e0b48d1a97831bcc5e04cef88d6089416e844a95832eec5b585131581339e2018a1899a7100c4f841f583ea25fa00acacd0029333e09889c6998f2f343a8849c951305bc5444caf875e13440ca434f896a0d3a549c3af152507d60fa81fd12e52c5e05180228dab1b545db4a6f94de2c5c4c94ca587f2370258bca6f131e07f44c64a6f954229e40ff8a6e83eb2a840fa42e385ae0b8c1148dac857b07e458e4269857a09a431d486789f6350a074c21101d11d4e07f8cb116b61f7a22fc2c30282117a385c4fb0ea503a60468b1681b30b0c01881bb049a1c2c5e5863b193a0c8463e8bb516b6219c06c80e901d52ece0dd885f117a2ecc0114a6389062702277c62b09de151a070c089008600b40dd8d131aa22d0401180e114c50c9e2418d72824304f419381209947260c04489a898d73744119851696a3058c5a84275873e09d2628c5810b1228ea61ccad712d930ce0a587809823065c0768c7896bb05243eb45398b4603fc10f802f0a722d72298c4eb0a612ff66358d1e8bb30ce42ec4bef805e290e0438cc500fb09b40b5807c8b772bec524862d148604e42dd44a1966a12845874ba18b3e340a57ac32d170d1c7638f874d15e912be0208aaf0e3a01dc2578c2a899b133463a80b58e6233c45d484eb01692bd615c849b0a022bd25c6c47d096e32bc64a4b838012) (q (ReplayFast.packedGroup 6 0x11c20d810302362ef4627816b096e278451d89f3147211f42c6881f0cfa1cdc39783d70c8a078437987290882089c24d8d3f04a601ec31e89cd1986283c19184df0bb22b9c34d840906d204720b5c1030236313c5de8047008a078c67b89a7147212dc2c6881f04aa176439887370e5e336452486f3155e273447c814b1a76283c128861911560a24236834e82370c6c081c047008a01f6202898080c316cc2de4045808e16640f1841b02d60114030838f098a324c1fc872f155e1ca403e89eb0486040c049899f0fde055c13982510fc60cc40c083230ff20a9c55c410380860e3c1fc859919261cbc39484c5083611f46918a1d09be1ed43db8c7680fb0e3c2cc83f9005e01f4049899f02ae30fc3f1803703760d04011407d871e166464987310da60fe402f841b10a6281c0218945005e06ec1d08bcb1366302459289c480c3011402385990cfa078c23e8047096e01840b58049008a00bc2cc841b07ae07842208501192a1cbc394820d00fa07c462785c280fb090c25089f480c305ac02280470b32088433e4045808e0fe40f1804702d601840c5807d08fa00bc2cc841b143e25144a0899f13d6325403782430e5e0bdc50e819d008a1fbc662879904a209bc326832117fa0cc43fa880f0ab61fe2022c04703c632543978aaf0e6229244a08945143e12dc0818941128a06bc0d081b1008a27145fa8be302b226cc129827d0596046c14041038312228c12883310792236c117810301f603f40d1819b18fa219411e884e845f20bc14984630c020fa4117407d80c200bc2f8808700fa067430b8cc4882307f42788b808317078c023816b00c200bc2cc83f9097a32543988a4915f6067410c84fb19222c74440818b140d06761fc8ce683172cfc1938437087227143bc89b280c3166420d8cf70fa212f40308243133207c40378c4f18ea27d4397853d05ee10445fe412f9256181a030c7d103e2176425e8599083631d43978c4f084203f403081a5035e06743ec87970fde062c0978d3b04a10186401890900c211b4230853b11ea179c47e442188fa106c63a872f0e521cdc379873115f6292467b859908d62eec1c081f9050e094c14981a1084231dc4d4844f02b2273c11e8251142222ac2368b3e889f222c2308d0888431e8423c87ba852720bc23c890883eb25c4082896d01e21f120b5c04702d6166404b849882d7011c0f1816b0b3207d420284bd192a1cdc39787670e522abc1fc89790b320a4c048896b0f2e062c4c18ab51a6e1dfa149c41b0ec2078411389830a022252113c3d71af61dea0fac3f90b32089c0fa87e7012210144bf897312f2090c27884bd009e0d4c447898304e2325a0b5c421008e078c1fc829309f616640b58b01012211943cb8c95080a1cbc0c58982885f0fec5a34421808e101464141f5954207d2204c6a50ade1a8a148c42f18d9011e0238a2484432ef40708290808f08844bd80471045100636a876e874300d45d942cb889e0b741654221808e088418dc7d103e3012401783f1154a2b9c0f8831b085e0c1c648431b917633ba183c5b9172d0b3e0ab8d3884ff288c4bd840114290886023816394460ff450a410b88fa12d4316848c808f011c0f18163021613ec580846512f6289c2c184270a7a11f40b5809113421e5c3cc8c31174505ae1eb87cd03c1042e085838302c6011c0f189ed145225ec0fd847d096a05ac5138baf0ec22ad42848441134200dc3bf85710852094c31e895282d725242c1853d197626841eb81e1009e1104280850d041a1d54376854b050e1884129816a841b109c394872b093a2e3c60d410b808e078c04b89ed12f6276c0fd84c101ea137c3e187e5021632da0c5c5830a7a1e641f54163808e0b3c4bd415f87fe22ba06ec76b1005011e0f180470b06037427d8bbd192210dc50a8a2707be108423e8b85096a110c0b1815f09bd058e47d87b30a81057e27d82190a76355c299802f11ee2c7459782cd114a09bc43d40dd808e160c06e8c4f144d037602381e31452037425a8a150b06289c5ed89a10082110c210894d1292057c4da80fd008a271c0ac8bcd0ea234220afc4b508fa28545ed89a1008201bc221842107be25344a4843912ba271c022810301f631f438e8a491b2e1c92022c02f02be01a40358019003e0114664844f16b618041be88bf0342047a0afc20d0442057c63e83c1167219340b1415f805e01140af836b014e03ac5c2877507ce08cc42040dd942a078c22180470b06289c4a6894913b6130406e85cf1341037601780dd09be062c6dd8061111a09fc13888b485032ce41408c9115d22bb41be850509ba2e1c1378a52850314b4140837d09ba19342bb416382c60ca41d041cd8086021c03240b1862602c20c5c02f0086019403484df03162e141be85f30a521774574857300f603ac08d8be0831700bc0218069105a0f9a065c0e71a25011e18d818b09f6324410c802f110213ec6488bbd170a086429d8d570a66363c01785bf0032011c18388c1039a117c06583fb03be218c2318816839b2c74166418b8636078c1c184090316313c2ec89ed1342289c214853d04aa073463680fd005e2b9c56f83e71256066c0d1811f08b1073612a802f155207e4143860f0dde1bb400580010dce1cac0e685310ac517661d8846b08e22b7c6364471805e0f9c5bc8aa48763) (ReplayFast.packedGroup 6 0x31c46480ad1069034603784c90156197c31285970cc228541ef804101a20e744e38495013a1d1c39f87430eba1b2c3538bb08507218466d887081a328546ca832309ba28843ba8dbc80eb01d407e89b480eb26d401781cd00f2165c1c184570c4a19840a083e900ea012423589a1138e01bc264848306da0e0414984dd07e2128c18a80d1189e33cc51340d193da19845118d1b050613c448a83e501a10db6017845e852b11ac0248141005e205c23a8479076221ba03ac0790b2e0e0c22b814100ea1984312802f07d207344a689a1142a271c03783df084a0ff42418c451446289c63d846306ca318c06780cd052a10ec42a836d19c62272231c83508f2118c48c8905165e038c06644578cc22824313825108ad127663e863a88af18dc45644158cc2282431b8d9e87d3050456b80a310662c2c26e8b7b0c6a242a1b2c0210142105400c42838cc20db41b28768845f21c40d4890a82571e7c4384079825601e40f18a05126a0fe449b89f900922a941f88ccd088e0da4610412b80f2078c095895707f2286c4ac8a3b00922a941f88447199a0da40f9c403146504ae03c812b03c62f7c1f48aa50a0207cc4d5841f045e28f43e787670e6e131c63a422f809208ba0f9caa517be333414181f3199a01241f8844706922a945ef8457125a0da4243c4031349115e2cc8283199a136c02483f1088e0d2455284c71172100c6e1825506d228d21f4c3f917be26cc4cf8a1f083e0fa450e84db07f22f7c4cf806f0b32131c21c8c8f08121cc424185bb138a118450343e987f226cc59189c507f2131c21c884f090621da1b4c50d16722ab4235428380920d240178b13050509be6cc864e8263100c53f412b8256280409581e300f2281456b84db126a03f45ef83f9126e266c4e089f9093a01bc24184c704de0fa2095c07903c604ac0988a3b15ae2f7c0b780491356274420f8483098e31d439782f7147a08be55a836882df0fe450f413181fa136c0a083c9036605bc0b48d9900ea04c41178102826303f426d8141079206cc0b781690296366403a8ad717be04c4117c04908d630941f884a708ad04c62cc83f9138a267c26380710906107c216822f0e5e2874557864b0aea23ba095c1e315ae03f403c812b14260fe431b8131090e2eec50f44879476166431688710352131c485412b80f20fe40f184db01fa00ac0958a1b08d6121c250412b80f20fe40f184db15ae2f7c0958a07127626744e1893d050601bc2418a11098e1022095c59909b62b5c07e802b025611ac250c4c708be0a4a095c59907f2271409584c718b20c9a243c58d0b3a28e46278a3288db0fc4656867680f301e44fd446189b633f40b280e51b190cfe31683df09061aa439f833e8507136c24e851315122ab203cc1e317be28944d08a2905061184513858304aa1284513853d024e136c23983c9090e2f7c4d08a27085603f456b81b3138e052c0b780790d7a21f423687ae8943285424cc473089e121e6ca839c889f0f7c5ef89a115ae113c4e3447383be2b5c344446185061264591894d129212841ce4283944a118425784bd07922f7c4d08a270856095429e85830092136c03784c10cbe2a941f88501199a158c0f9876311661ebc45c88b115f6121c30184730506152a260cbdf134210ac07e8ad70282271c3d281b310fa052c33144bd97be26842578a27085609545128461141214f42c1804912521d543958b950ac512be230894d1292313c25783c90b6a22443198469093912be2578a2508c2313c511859316462824512865f028e18b44308cd510e112be2308949129a128607e849d989e192c02484db08d60fc42898457088e0f02230ca2517be268450a842500820f7c26d8461144e160c29e82550ee2159435e86c30c7a2bec379849d141221f424fcd95138d12762c1849c88c311844da8bdf1342285421284db0c962c8c4e3865f0906127c50483c9112212bc3108d86893f1094241862d0872124c257873e88c32f7c4d08a150082136c07e8499144e160c29e82550ee2159435e86c30c7a2bec379849f14120504230449f8b06136c24ec24505120e8c35086211ad512665ef89a1142a109402084db0c962a1c2b882530a022acc35f872117222ee223ac0fd028201a440b882708f221ba236c1f31549118640b847510c9117e1d88c4c841b00b410644598b0e142a227c48300f5108657e8928874f32045254369880628da1a0c41f1499078e02281e3140100fe21484bb08fa2d1401f873f0a7a30da01fc15708fa2d1409b873f0e922abc3948c370dca2fac0a98079093e14fc0ca803f18a60e241d341e3808a078c1a083690502275426283f913f209bc017867d09be11f41eb81e10f6a08bc20183ed14062adc4ff44098b0208ba1b4c341008a0a040f18341008a0da41378cf7133611f425b806f06362ef40978c4f0bb2280c454822f035e0e021f4c7b71152280a137c59104dd0da60228341069f0fe44fc412f977601240178c4f025e0fc21a0c04513f50a06202897484fb313c4ff426f93fe313c30e422f8f6e22a20ebc27103ae2cd2110c2c3008600b40dd824d1796008c64e8d6c841b081444d41a387f2267a0c5c3fb1a2a326a0c3c219155105ae56a83fb1ab2061a08dc637101901ee2618770808f094c1134045808e011403d810387f2286a03dc04503c6))))) (q (q (q (ReplayFast.packedGroup 6 0x16842308a27138e113c24c853d090626d4211872d188a2eac014809d0d8e17a424586ab038a02ca066cbb1145101ee0a080fd005e2c8400c843318c6195463c4061822201e401789130222083403d834f022201ec10680cd00c601842bd83f9025501ee088820d019a018c03089fb144a285451089a1144e0f7c23e807a80c300bc07f808700860182066c111041a03341a780cd00c604442d080c7841a031a066c0630222168426e8b0b17b6083403c802f145227ec5128a151442268431281af0886033432f81d118860c8c275877507ce336c48040cd81fa0504165837d19ca2cbc00c80cc8257285c4cf8a1b03522872063c3f9143627ac12180c68223018c03c812b044a16bc0ce80ff0b5604440f842258636067409541f180920d240f8412b80c616ac03c8dc1142a018c2d7894d025607c6552850f0ad201241f883c9005e03fc0f884db088a12b458f8a890d061c04188889a83a3271c4ae89b480f301e40218087005e018c07f81d100c32e4c033852b07ce018452141d180c616ac5ed807983a201e4106cc4f041901e603185ab00c616bc0e8807913ee03fc552856905162a942b489f701fe0892141c34f13f5074603c89fb069e01e603c81d1041b00bc03180ff0b5616b4141846b01f62a942fb851f06d20f9c6368ccd15bd074603c806301fe313c2d78aa50ad215ac14a81d1041a1984024834907e2144c627855103122b040f8847704a2125c26d8b23088e12b406281470782066c425883f108a20441c4864105fa1e120e8c285009203f4590836d0a26313c0e88aa503e22f9c26d84ad0e020cbc5254295844a0a2e1068aa500920d241f88513189e00bc0f8825109b62c8c22384ad028e33341e0889b076e0db419b832f0e01089611282858fa2012407e8b210692136c4b184ac844b012407e8b2106da144c62781d116ca2a940f8825117ce089426d84ad0e020c0c0cc832f066d0a0e2938aa4841b1f44088c04907e2111c666820c80f3018c03c85ad0506068c33083f90222040c1fc8a1d127e0ab46ad42839342285403c8a09144e1084512407980f2058c03185a107f20444063407993420a0c0b180630b422824335802f0cbe289451482450c4e01e41d584c9043213ec308849511321d1c15a88428507285403181630b4228a42648a0900c6168451483ab144a189c122894d01fe15ec22e825318f6292c18b828303be271c1ab8545064d0a0e57a82a882c706740b140c787f2287c0638a1a80f3282403c8637144a28a434482510c5a0eac37187f084fb106c1a0420d80920d2410641b3976a06ca0e9cc5d17a106be1c18a248353107c64a847d05ee1cba088ca57140d034663e841280f309041228a7480c7018c500807901a206a403189570cc2044414281f28223167c67b80490cc2062426981f3189e27cc4ac89a71472322c12a881f07ea1cc439b872f145a29243798767155e360c56488f9154a0fc4507803d0a02111c6ca85630ace0da44e6861306422fd44dc80fd08d607e41b682950516044433788d283530344031810281a3018c512407588aa0ae2031c0790c4a01e4330807503520a0c2ca880d0c6e018c0248b6b16ca074a031c0790cc200bc03a82850352018c06882830b2a0fe440585fd14ed06a603c862505060fe406880790cc2311c2ca8075035e04ac1fc8661188e16540d441af80f2198431b890b035e27e4024846b06da09f2141c9fb01a301e431280d084fb198426e831509460fc2095c049005e1f4438d879d1b2a0d241f883a1055d034603c807501a20a0c2cb80790cc209f2068c28300f2198403a859701a204aa0e9c04919b6324427e81d307e218d457382af0c362ca2068c0d1058904ae09583f9050601e433080750b2e134c0d4c24d01a2242c11784dd035206c46ca83770586213a141c0790b2e198431b880d00f2165c3308637025601d414182c58e361f44072883508d60db423c891885070fe433086370b2e134c48581b111ca0eac503427d81a22032095c0790c4a09f4095807900ea198406885971019018e4108b2f104e2b44031427d84fa04ae03c80750cc204ac068807902560a0c03a4285843213ec680853b165e177c2df42838c4a09342cb86610992242c11784dd035206c46ca837705860e72095c5970cc218dc50486270756239409581b108e62c2c485427d80f2165c20a40d190be03442d9863481a306ec12685c910be18d42dc85b7058901d603c80d100ea19841418c4719ee266c20f862513ce1654017842d0e62292457d827d047e19cc6108c4f1406368c27583e7086e317c531848c84fb18942ca86eb0a9e280c278827c8507034403a834e81a327ec03ac07500f203441418cf71332107c5d087370ece334c62789f50f9e1404552428387f227aa068c07500f2034467b8243099a322c20f81cd989e121a068c24300ea01e4063c02f07f225044a286eb018e2c4450e40c787f2290426640ad8bfa13c448a407580f201d4056838313da165c22b8079099218942cb8661018e33dc4d080d1189e289c21582550a7a366c3aa872b05ee2d84241849f144103464108d1b121206bc40540c7929a252403c8a1501a20ff44d08bef144502b603a80ab00f2165c1c184570c4a00bc33081cd13da197c4d084c901a202ac0178049177611ac1b68293104a06a408682850506) (ReplayFast.packedGroup 6 0xdb46c48c91101202ac553880b01760324061837902f217440e087f70fb22e1c17c8af3147e183419282bb0d5a1fe203ec04700be01241f881190486091403e818580920d244e989d7029f1c6c1d08b31055d01f6023805f0232131c63a87390dca1cdc3b38731149209141218aa50a021664024834900fa14f42b1825304f6145c6ed814b045606544df89c307422baa03ec04700920d24508807d13ea04ae59889ce8233131c0238c750e6e1d9c39886d315f62a9428084970b32012409589e30a7a1bac6c9855f0ac624a431183890c86094c3c385171bb61c0c0a589bd070e21f42418011023104ae023802f18ea1ce437287330e7a1cdc3b386f30e622bec524804907e2111c5528501092e166402f834910a604ac29e83530bde1bac6c9855f0ac613ac2ea86230712190c1298c910f0e145c6ed843702fa352449789c304d226fc06084ed13961d3c612847f15d62bdc4d6412b8d922924023804907e211042cc807d139e031c6ed89bb04a604d421c80f100060a1c1448ca9092a061423d407d808e01241f88447154a0d240968d4917ea10dc4dd8c911a0a2c84076810113b1011e023840505f5011e023814f080a0edc095896b12fa11f425b807d0b3206a44c18c950e5e0c0c641414f80fa04ac023840512d6107c2638c750e5e2abc3988afb149216640a78973038a25dc4298327167e25c44b78439187107162028923124a18ec643825312de31fc5fa8037074225b20a7c047080a01f44b5812b098e053c20f8c750e62090c201897f0a120e644c28cf1175213ac21b8b9e829f011c20284c712d604ac4c183e9008e10144c1896b083e04ac03e859907ee1cc439786c9155e0bdc56488f909060004004814b12de36c46ca896d169225c2023c403008d045e20e853d00e2045c0e2814f0f01011e20280470ec225fa023c4050596260c4be8db703c2140403e812b0b32325425b87370e5e1d9c394804718690b2e0f08501080a04ac13c807d130634341298c35098e0b2a139c27303c510ce5c78286885f104c50f4421826e264220ac23f04862d044f544138b42078a204c5090b420e640f143f7825610b440f841f13110fd657581430f7d0fbe251869c87d326044908977048a18b43a58d92876f107c1db43c180de14f45e98c66876f106c4c342b9899e0ae2181cab5175e142401b83028733192c2d085708723107420d8a7c86370c6c0f14383812a04143e0438188ca3402094c14d02510df60a68bf718310dde12380c084072db41018b708503100c51a412b82560a021b4c57b0b12078a18dc4d90b120fda0b3c04f18961dec5e2816703360c6a1b2ca0307ee27f21a0c3c9163e0dd2197cb870c9212b2067c5ab03c61984067431b80661122119c2330fbd0c5626786f68607110418143118af616540f14303955e1ca403b849b04a6358217ec57b0732078a139c83d100504ae202812b05f500fe09b8273007d074e55781d285f70fe44bc412b880a0bec095876119050bee202812b1306022c4c080ef12e10b2e3b38737191d081e2a18190825703fc0958983044a320a0facc6f0325074e0ab82cb0321062e09e83c504960c8c14583710bca074c31a412b92d601bc07f812b130214f42c0820712fa07d44b78483095625c42638c8f0e62292457d8bf512da00cc201897f031626143128da3163612320fac0ff025625ac4c08581083a316c64182fb011e25c465c8731149225b44b8813503ea10e42d38c2313090bee4c0853d0b02081c6ca897c840f01bc5fe8c95001a1cbc5578bcd18fe2a0c4b7412b825625dc4b68139130218b426384391876323a095c2fb02562bcc04781450f2225bc4b88207130104ae17d841d124a25dc4b884cf026e26042c0862d191e23645c68731047e091c4be817914922bec4b9840f037613ac09587de85f7260417d897712de131c6478b4f064d0bee4c0813b01462b5c2c08033124a25dc4be8c950e622bec3b98973171610ba165c2fb11dd0546051803317a22e1c0a842c59492207215ccc8f169e2072154c1c1046d0a5621d8c0c851704f41c842858962136c32c42738c4a16545c6422584e60892141c595143d08961f7822484e7168c5d7850907de111c222857115da19441058b630a6908962d18cd11b5508366a481f18f1e2fb20e8c1350bd620720e2c53d0906107464788a90e621cbc1f183e114922b3c24881af95c218ac3118c0a832311f461b418b8b4e136c204412b9a620f52088cb171962014438340fd8e721b9439886d3149204b46a48c89032610dc61740dd831636c2067c5af09c20372066c583125209543af86f50321031e021817718d63442031c1370976018a03dc245144901e60fe84f11a95018e0ab89af04e50186088820d0506044403c802f1226018403d80c702210186088807b00c20834031857b0b422f7c6458661098e0fe42168a1d127e267c50d89eb04860ab203dc9ed035e01ec03c89b5022228940318061041a28540958a290c4a2f7c4d0804100de0f7c6ca89c7073a120c04e865f099212343a3873f0e861d7436586a7019901ee03c8111144a018c03089ed035e083450a812b145218942d680ff129a00bc2bd80fd02822b5c4e384c9090631ec1b280cf086e10ec5c3848d00f619443a381f90a4e2f042bc412b97be2684212804100de0f7c512802f0af6)) (q (ReplayFast.packedGroup 6 0x1f46828b21134e314451980ed0a1a2b4c0838187139901f62c2857b008e131c02483f1088e1104552805f0692324421b8c511466087c286853b16422b4c076810700fa273468f873a82d7011c0248aa50112017c017842d02d6341459089a701da12ac4e6817f195a2f0c68882db06fd05fe39c86e50e661cf43988a4900920fc422284410692146c5b18bc70c1a26e409a8439032e125423d88d5039d05ae0f980470e62292464884371a92273439c86e50e661cf402483f108820d2428d821f178e2c844dc80ed026a235457b847b032e125424081ce829f011c0248349005e01845cd80ff011a086c5b28b6b05ce2a945e18aa316ee3242036c14f00da05ac18880cf8126033c023416b829e01b40bf895b008e09f402a8db9145e328c4f1895f02ae00fc0b58a11146a1644216872f155e23bc1298cad1b6505fe023806d030a2ef40bf416b899e256c13e805f008e01241a48055043e2c845178ca312be03b40918157007e28440b581930dc21b7c5278a49040e1cd20b5c127026a04b44dd89cf110605aa0c2c06d029e011c0c281530b02011c024821f164227746dc899713a6048c23e8c9509d61cc4397835315f62abc003823f03ba368c63f8daf13c906162c0814f00da09f40238cb90e621cbc5248afb02a6133c2c0853d008e012410f8b21024613ac6d18547081e18840c285a7135606445184185808e160429e84df0bb21edc3da83eb1462372c505417f808e054e024802f154a1b141f8412380922e9a03ec5fb08e210dc23d406d82a6011c552805f029e01241a4802f1916131c4d489e300fa27d4036842d095605fc0918739139e00841ee82470dca2f1c50889bb064604d428e812480db053c023805f02a601b450184c713c626a4645804907e2111c55283490af616542c88a3d146a143410f8ad3164203b40ca810780922c841a483f1088a111c5e381070c0214ec5b1832d0c92187c3518631094a24c2091c9f5008e012421684ab11b205fc39c89cf142200841ee86e506462f1c09181251376049c28e407d808e054c4f184c700da280c0a78c8b00920fc42208abb030a08fc14c824f142223642c88a351a0201f421b82c50e7506564e78187829a120c09681f482ff011c21684ab0e62273c3648d1114d6008a05dc093017505f6124818482a705f42c0841d0a7a011c552850100be053c0248349098e323c39b872f0ece158c1298153047e06140bf89d303ba06546488237047232340e08317064a26f45c38aeb159d05fe0a7817d02a608fc20e853d0b02011c552850100be131c64787370ece157c31e856304a61cc4524804907e2111c1a481951922061c21b8661046e08e461184e307ba12b41cb8c2502fe32342aa419580920fc42228447154a0d246828b21046e08e40df83dd0a3e2d8c14f832506560c2a0c3c5010a7a160420e8c8f0e6e1d9c2b182530e62292402380490692324421b8237057235241ee821f030e27445b789c2830f08dc0df8239191a0ca450985a709510616023804907e2111c552805f005e08445f9818509ca13ec656851503b20b6c05c8106830b01241f88445069200bc64881bd03b603240864153883a14f42c08047154a14042638c8f0e6e1d9c2af85630712094c3988afb02fa125c03686eb1b2618b466e878d0d5e054c4eb89e505a60f1c1258c8d0f4e21f44de4153883a14f42c08047154a14042638c8f0e6e1d9c2af85630712125c375873115f6364c66e835309d6324421b87890c5a18f42f7872f155e29240be814f1a92011c6c9862104a614f4655815313a226fc0c280c10b4e272a0a9c253083a14f4023804907e2017c1a48c8d133a24e44f4815304ae030416a8a0d05ea2f1c10f8ced1641061602389d1137e270c1e380c104961a744e583b116dd05f62c0804700920fc42238aa500be053c0368349005e024c18a8bbb16d624ac5828c8f020236245848c910e5e1e640618d5d07f627020a7c06d008e02240a782fd072204ac426842d06ca078a0a7c047011201b40a7841d1405053e036814f0b0214f402381e10a0202240248315191e1cdc3b3856304a6145c6ed814b13aa08ac4e0414f808e02240368a0280fb00bc10c84fb1a02061c29d8437173101b602382790b3201b403e8093019f04bc067407d80da36dc036807c8257011c0f083d7009216ac6c4814e80fb011c0f0850107ae110402f859900920d246dc8c750e6e1cbc3b3872900fa090c1228185025614f42b182530ef6089c0a58a0b13de08ac59889c8825728bc4fa8a111a7e04aa03ec0471b7209e40f083d7009205f4375835303c613ac6c4807c82fb09e40238db918ea1cbc39487370de607841eb85990092278c517822704a6085414381e303f216ac0a7c51f00fb181c590406d8b3209e402f804700920d241f880bb012601f420e806d048609144fa814f142104660be826d0ef501b6023805f04f2166405d809300fa1074206840b00920d2426389e30842284403680c702ee2cc419189bb13ea049409a8af700520264442406d808e01241f88599005e273c09685e9155604644dd82af17ea10e404e80f10e361d0c4fa86cb00d90466023804907e2111c1a4802f02321dec1368c250501046602483f1088e0d240a5817d1912309420c40bb808e00bc02f804907e2111c552834917762dac4958b050202) (q (ReplayFast.packedGroup 6 0x11c00381cd0169035e0bb82a31bb102d6023803f00c2035c1c783f900fa267c00384150b32067406f8a17085e106c05a8c9281bf011c0ce803f00c2001c03e838f07f2267c26a805f01bd03ee21c80f103e22fd206fc0431a8e25146898bdd029605ec4e28b39025a120c1358b21181e03b42ff819313662c1c37040d7807e0d3a03ec10301ae011c0038c4f00fa037c2ce8a3281bf011c06b803f00c2045c20f8cb90e5e30a4255807301f601241a483f100fa017c0498bf3139a28b45b580df021205e4102411780fa011c01f8061000e035c627886a8207011c06b8007007e313c03e813081af040c03ec00700fa011c03980fb00920d241f8803f00c2017c095811700e601f407d804700920fc420f803f00c200bc0498bf301be2c14094859910a612ac06b89c28253001c0238107807e313c610407d820e01f408b84d507f2107c023803f00c2017c00389f9128a31d439c80d9190e1b944d981291389041e03e811709aa0fe420f803f13f227ac2cc8c750e621ce436486e507f2041c1918dcf136604d40148b4917d233d203ec3f9083e00fc03e412b81262fcc5b580df061e127208bc047000e00fc030838f189e00f2084c04700920fc4223803f00c200bc0498b0481f7001c023803f00c2024c56040eb805e03ea01fc0ff000e00fc0758225020500fe02380eb000e03fc11280890346011c00380eb0a7200fc07f8225071e0fe4023821f0496097c1558b6f0506041a075c047007e03ac2638089000e092c1558ad9062e100c4ef89a5139634bc20f8483022a05346378aab03261cfc2378b74820f12ac1fc89c481d7011c046803f01fe001c0ce80490a262eec1a480eb1559030612f88f3018103ee10d80eb84960c8456c40c1878a0234125825f16ae2b6414e8021003e139c0df8321041215e4556816901d6128c0da406d82ae178201fc03f19d2001a01fc06d008e03fc0448007018208941c78cb302060fe449f8943133e27ac20f803f048e285c46c839b050503060f98107000e01b40238089080625444aa89df134a06b420f803f11b228ac1cd80c0819f10e415b80f103a101b600380470a7207cc02380ff011a01b45b58abb000e14e402483491776144c556802f0bae03ec13080e9019e0ef45b28cb507e20314083c4031419031631680c481d32da4194834a818b051c06282af06662174428810904620d1442440cf95b618dc1cd812280db001c0368046818316442ca8a3680db14e40ce403d8806277a003c3f9000e01b450e400787f201b40238007011200f420e807d808e01841c789f9140e214c50d403d87f2001c036803d0662011c044806116960e3c2f889f9128a250c50d89eb103e1cc439786d304422cc44e28aeb022d00f60368047000e02240308b4b007a27e450d8a190486219a01ec047011201845a5838f0be2010c4fc89451436163440f824306a61cc439b873909d6292436486f30dca324421b8d49138a05c41918c5b164226cc0768135005202bc5f48192806f04f46b8400780da0fe450e83f900da286c1fc806d133e131c2c0853d07f201b403e838f008e01840468c8f0e621cdc3978afb0ece00dc060823f019e041c0038cab09d6151c3168a06800f011c1088aaf00de160429e841d01d2345c12985a916b231fc4778661001a00f4003838b17fa056c240878a820f08fc57d853d07f2271462f81ad140e0ddc4f540cf991e1cbc557858107f2120c6ae80070f321e545e685a909b6285a060cc8f0e620e3c57d8d930c5a188429e841d07f2011c0468a07049602ec3c9887d138902ee1e2824b051500de647872f155e1cc457d841d008e023407f8b9b043e00dc03b825307a205bc3758da3047e13ac14e8537079501f603683f9143a0fe40368a1b07f201b44cf818900fa024c03680bb018216ac03784cf0b021e64454847f0902323c20e876d0a7a1cdc3b385ef0e5e2abc3988afb07f227e449f89c51432214c3e788f909de281c28181550b620c8c38483190ff103060c48705008d02ee2678c8f07f227e449f89eb04861bac156407d80fa01b41fc8a1c80fb01f42c0806d020502ce1d183bf079a304203ec06d07f202ec4cf84ab083a133c216873115f629241fc818900be011c0178a1b128a271403e8249195606ec275836b1962103c503823517961df203ec4ab07f2271450d853d14321074267842d0e721b943978aaf0e621b2457d89eb0ee613c40608a071b46151c11f8c5b0646287c31089b3078e04d40148373056a01f41298c7f0012001c24480b281770fe44cf821307f227ac255841d099e10b439c86e50e5e2abc39886c915f60fe450d89c50ee6281c62d89b3026a00a405d8253170631fa05dc3f918b626cc03ec51d150101b603e814f00da278203ec14f00da28e405d807d029e01b4067812b063628b2067c0bb00fa0da405d814f00fa033a05dc14f00da27840a7804700be131c02483f1088e110403e806d069228e4500858d103e1cc4399873914921b2439e86e5017604640f980470a3630944dc813501e204cc21c8003092a2dd415885d308f501f60a7806d1472053c03689e100fa053c0368047011228b44d381d30e5e32542a9800d18261104636407d829e01b451c80470112053c0be814f00da27840a78047098e107402483f1088e2a94044806d00be0d240b5857b0b0a) (ReplayFast.packedGroup 6 0x2bec49481ad015a22f40a740ad97461afc35a8039006a03cc01282bd00b1017600585510202017403081030122064412a8587040216ac3fa8a6d0fcd0176056815b02020ff408b8b730322065429e84b508fa03fc07e8035085609240dd805d19fe04440d6818503a60564057cdbf064d017612481950a7a10ac037814f087203cc012805d035a0f140be8c87037902b60ca8ca5022e2dcc0c881010afa14f407f80fd006a10ac2a88249037602bc0568ad719fe06145b881ad03a6096c3168ac7072a0c5c2e08acf18aa1d54172854709d6080a056c53d085601bc0a780ad087203cc012805d035902be0dd824901fe03f4241818502ca32c4563832d015e0a1463240af806a111c2228b7d040502b60a783c51b2a06f40be405d8c5a04e4249873f0e861aa43658011015d00de31280ad09e2338448b40218d460ecc352400b8016061a009c29509b612b43248b630175002e083800b00c2040c0c88b550329002e0ca800b020e004c0a08037032200e407f80fd0856154462d824b030a00840ad84b507fe045c203810100ba05fc38b84dd016a18fc3dc405d82b2120c12580b9014a10ec21a8441198d008607e8c5b030a120c12580330a7a05041e280ff00ba101c08083ff022e0a5405c817f0afe13240108437091a1d1c3ae854709d602ec1928371047208ec15f80bf0192096c00f8d0303dd0086125803302820f9c5b18325047208ec12c825b004203da05cc14101aa2d8c27a80b881ab050427480bb01730c941a0405d81fa092c0a083c501fe18843128d2d06ea05fc192832109b6077415f82c7049600cc0a083c5052a0f542e681c101722f940d9835e802700dc0c88195006606b4123862d01fe03f402e813b01462b5c5e8815b07fe11f408b8013020202ec27a8151170e2efc06a40bb806613a45c383e680bb06b4123862d0a7a10ac03781d3030a120c19f81170026040402e815b02b212d43c08c6880bb120c019853d01fe03f414a805d0922124c25984c9086e05fc1f384eb16c615343248755186612b202ec0330a7a03fc07e87470e7e1d743c0854d1b36052c275817f09d20f9c26d832e802714f4013842b00de13c42be81ff0a9a004c6164037973a0172005c1870016041c0a7803700c2040c0e68190806f03940c88107029e06740d4843901e6065409483c50a7a10ac037824b02fa049c0de8d9503160c8c05d803702b61884319877708fa12d418284170f360d1c21f417d866203cc21c81a9033a05f40c28d95006e056c15a85eb0ead05f629e843908561dbc24186c70d961b3c4638acf0f021d0c1f183e1070a06bc24941298a7a073c0d681f3048e0adc31686cd0d961d7438687430a9a0d6c1ac849309e613b41bd848308fe1204605831e81cb065407f80fd077214f4046821f01fe03f4215806f039e06b40178b6b1666331408b833f16a20612005c0e500c2002c4f8817d0256073409440fb81f60402072c101080e03920f9c1cf10fe06b2072c19100bb02342a88ca5022e2dac5dd8cad02a6039402e41cd81e607b20b7c3ff02dd002e0e6800a83e30ff40b741ed804e00e40fd86b283bf03d4532846706f9055607a80f102a904ce0ab81328263053409841dd87fe045a0edc19100f7101c0804007800e01ea0ecc00704fd074e00381de839f001c34441cd800e29ba0e2c0071a4906fe0038d1a837b001c1ce41b5800e25a20d6c007141106a600389468347001c513419d800e252a0cac00714490646003897a830f001c4ed4185800e271a0bfc007145105f60038a5082e3001c54d416f800e2a3a0b5c007152d05a60038a7a82b7001c5104155800e262a0a7c007136904ce0038a588263001c52a412b800e29e2094c0071325045e0038a148213001c5484107800e27b2081c00713f504060038a2281fb001c4a640a9800e2682005c407000e263c4c689950486001c4c7898b131a265412a85870052183c143800b01521bba07dc00700c2351205ac42b097e02d2060c1bf0181037e1df825b053d0306286825903ed02d624283c081531b9c208407d87e607b4561405f88723712023c3c501fe341c060403d888a2c7c1e1869f0d3a129407e400787f2001c01e80471436313c0f9403f80920fc462780df01f500f6023807d000e00fc030803d01c2011c01f8061016a01f401e800700920d241f8851300be351c222844705e62cac05440fd98ae1dea054c71b17ba02a201ec047000e02d4627807d01be01241f8803d01f7032c22540df860e0a44648403d808e00fc0308007016a313c03e80df00be131c01e859900920fc422083490a2600bc6a3844705e603ec39887370e661ce45248afb0de61cf43728d69080627c4506824302062d3408082bf139611ac07e81f90865040e121895512a21b2452484c70b3226dc2e580f108722bdc24a8a931952000c23d847f090218ac27686b081f7011c01f806100be02d4024800707e2111c1a4851300fa351c1798c4f01be131c01e8599005e100c65c89f1081610341218421141a03ec5a68101139634bc23585e917ce2aac02380b5007e018402f8049000e0fc422383490a2601f46a382f3020211ac1b68445189e09c4689814b063a129c5c48b3705260c5c63185af04720dbc34f40fb808e02d403e8007189e26dc01480fb17ba272a06fc047000e041c05a407d80fa)))) (q (q (ReplayFast.packedGroup 6 0x10ec0d68c91060e03745f98185011e03b412e405d95ce00bc22588bb01ce11ac37e8889103500de00181a3001617b408b401b8006068c67480410036041c08084f10006068c26580370af616940bf81bf0c4a01740d683ad15c61a2a02ecc5b04962b640c283171b9a1b6408a40378006068c265839b020205fc0df84e30b1e00dc56889088037010407e8003034603fc10f85a300160174562801a80bb045c00181a3020e0e6c07e80030346087c01784cb02fe138c312806b00ba018c61580ed08de1af400c8a491b9a12540c2812707f6318c63c406b835a18dc12383ad114e0a5c46f406380ba016c155808e80bb052c0a68db103090106020800319d2068a02dcbf718550106020814e808b00bc0248bf88083000c0d184cb020e033c0d680f116760aac0c240378b1e00da010c021005b06440ee800b03b5008600181a280370994602400b81fe0892001c05d030e01040014001887204d40788961000203c44b24003800600840c8855100e60174049801b02c600bc552800b16d5006e036800300420644017805b035a01740398093003601140318075029e06540838117005204d43b886bd0d8229243648a4f0059018e126870a80b703340ca40458092309a00dc003004201b40c884cb005e1544039805d0126011426f806f025e09cc2d6805b06461dd4056852f0c0201ac00d837e80b7073c5ae40318066321c1268c9f117a217c17182ed05de13dc5be8aff170e0294018404180da000c010819100e6017404982550aa2016c03185ab00fa1fd402082770fc6029e0a6818480fb154422c40418146321c38d81ad019a0102031c4fb1a0208645588d0b0192224a02dc4cb000600840c8803300e6017404982550aa2016c03a804916d6018c03e4075811e01d435e86c1149e01da047c12d030901de52484cb030a05345fd40758ee204c447c406f80e6137c0c087e1029a04ca031c033009204bc5b58bbb0f3a17fc1a480f9161224ac1f380bb0186032419586530c3e018c0d6863109c618bc3f94063866204dc128833a80b7000c039805d012600840c8805b18b606b202dc2550aa201cc1988063000e0ea4066825102d606d44ab87e90fd605e41478c04804301740c3800300de040c07a842b032a132c02d80cd00420612037c0f500da07b4083406d8006040a029c3230f8101060f88170805b132c078805f1692064c0d6809906a9002e5518d0516ee0f9a001c003042600b2001c42b0006002c07a84cb00b6010402e8107080e04041ff8117030a316c0ca807300aa023c26580f5035a04dc3168c1702b60a5402985a7180d016e096837c80a7009c01980fd01fe04dc1be818500a610dc1f384eb16c62b8c19686bd183e3472029c62d026e00e440e8d4d0e7e1d0c1d18aaf0d6a01dc3b280588083000c1ff802d00ba015408280730016132c07a842b01fe041c047819501fa06740d4814f022e1f0c21c81350252077c26f84e3030a092c1e385a705420a9412d821d04160f540b980a7175900b603d80028043321c0d640038042000c0c8805d030e132c07e8187042210ac12481bb193e35043a98195035a0614579802c8043000c0108190805b053429e80ae8043008400584cb032a14f407e8107043e00ac07f842b005a045c0248aa900a617fc07680f905e6096c02081ad049633ea020c049032a03f409b83f1088201b40ad8bc7030a0c9c0a68dbe805b065429e842b07be0104016805b18b6061202dc87d0d7a30f2016c4cb032a14f407e821f005603fc215806f035a04dc123862d113e0cfc0ad8185014605e401680751b5215342a5817f09d615ec02d826280eb04dc07e821f01fe1d543ad8aaf149e297c55980b504a605fc2d380b3053d00b607f821f01fa01bc0ca81ad113e056c29e8041085604dc19f818502f230143168247099600ac14c802d0afe05fc02d881d086e0f9c2758ae30d7a1c7c559855700e9016e051802b0e8e1cfc3ae8aaf0a9a30ac275814b07ce14ec08f8601018631e2016c0a30c5a04dc015854b0eaa1d6c5578a5f159a30ac40e814b086e04941f3831704620cb427c83570fbe18e40c6805b1069008608081950afa041c278853d0016132c015842b0aa2329408b8049195a008c3ef8099154a0614280812d0906116c0a68113035a1b5c5af8db28007000c0c88213032a040402e8187029e03c421c84cb042200b412481bb150a0ad40e881ad17960dfc1fe846b022d000e0c880ff00ba15440058195020e03f40ce81a9029e10e407881290496000c0bf83c70272037c0a984df043e169c5b785d90041037e02483c7049600bc55283f1088e111409d821f0b4e14342838aa901be0bcc1378b1f06260fba09dc049005e32b4642846c8273002c083814f087203c4001817f0352067409481350052132c2a881170ab20ff40c281010646087c09c4003826a14f42bf80028273092c2d38857078e094c12c8ab30a321af447f8a491bae0dca001c62518461d1c3a1875d0d9636a42a381c9000501162bd858b0089044621c876f0f1e1252072c13901c903de494862d16a501760c4807300b900f62fb803c81bb04fc06e4079848601e2072c025188103560e382b2818334cc59840b99a660882029c0530181011613c8044816b04dc2ae40ad8ffe201202ec00b00ba13ec1098195020601840c88ba30d7a) (ReplayFast.packedGroup 6 0x14f426587470e7e1d0c3a4875d0d961b942a585491692065c0c9862b0c4613b4008800f013e026c1d283eb0e9e1b6c0ae4027834600640038013030e06542f8814f030a10e42658071090602746a48ba50e7e1d0c07e815b1556108c3658bb7022e0d440a583d70232041c2238bcb0e81004e0038019020a061c0aa8097004e2c640094019834600c4003818718b6065400c80fd0171006604784cb00320612019c5830512337c5ac4019820e090c24180710b0614f40158019022e108c2f4401981fa090c24185830a7a00ac2f8804307ae2a942f484410e5236440ad8119088e30942d58101195a13c40fe801910da341441d40198056008c05b80bd003234141f34031800e061c0188c5b0346023c04b84cb032a0644083858301ea090c0fd81dd0e4e312c0a5825303261bc41434027812e0fd2009c09700b900361b08a450285001e08181ad000e061c26581950346053c49483cf00bd001e0d68187099604dc0ca81a3000e24a429e85830eb62c5452f8acd02b6000c19383171ba20612004c009032a003400981030346009c0ee80611a86094c0b0804f027a160c64383231b2a041c08e815b03f6090c5738bd70e29009e0a7843901fe160c29e81bd030a01c4241876f0d9a1b1c36587671556108c3a18bb7022e1c3c0228493091e052c3bd815b02fe188425982530792101c08081e107ae14042868507088e11142b0826f0c7a1a5c34f400d80260034081401380c20642006c1a3197e00340a08061006500360c281dd032a160c083824301fe34ac006816d00e61bbc57d8abd1b5213c4009817e801b120c03881950b0614f4083815b004e07ec1218427096a018c35c86ff001a016423c81e100a61eb43d4833d0f55018e121804f0b061bcc031828680e71dec1298cbd020d00ce161803310be22f464f824d09f613f427b82e305de17345c38ddc80c70fc4129816680a70f5c0f0803307da08b40b34009834601840398103032a06440d689290eb62b3452f87590d961ad43aa872b0b060914316818900ea05840ce81a9039e053c0798439004a017c02980e5092612cc264815b0132002404d840b124e049431e831716b2018c1ab4075830a1dbc0a74073832a01cc5bf818480e7040c0d689290eaa01c4241842300e6045a009c013020101ce0d6810312521d6c5668073030a074c241832708ce03da039c04f00c205846a182330a4501be3ec836f101901b6278810680d70ea4316806c80c7079402c403789a200da02dc3d90c6e2172001c3a90c5a0d5a000c0030002068a029c4390215011e3308412800300040ca40418c5206b2005c3ff02110006000800b00c206440ee8041008e0004005806100e602440c88103175e2ad42848513003a0e640bf86250992014c024805b035a074c31b83ab03561f7202dc44701fe03f402d82d901a1016e00b801d18c20f52029c17f09922b5c0b28cfd023e053c31b80f3100e06943e3400b808e014c00581dc80a7000429c819080a316e46d2404780f6011a024c185029e06f40884047800201240288049008200040c88101011a014c0c2839b02fe163c2648ce9008e041c3fe81ac80a7023456b8b23029e05fc21c858f0c4a13246748047020e06b427882471afe3712024c0410002064407e80ff00c200bc0468b6716d62eec0248b7301d6086c65083f10736097c0d68637077a03a4062404180820652028c06103b10106020800100c206440ee805102b6010408184b508fa10a41c0830308ca041c3aa8b9f048613ac5d8840902fd014602080fb0001010600080ff0082089429c80528083076c0008539011a01040b140458c4a2a2a000c001030d01060248abb17760fc40918307117500e609b84cb01e210e40204001800600040d1401b825a373438c8cae8003065401c81ad0036011409b84cb075209e403980950c5a00040a287d70fa61f7434a84e2800300e400d827900e6011404a81ad0752001c265862d00b60b3c000805100a707740c8405184f209440dd87df00660144051827904a206b431681370996001c07e80ff0322056c07a821702f2010437083d5086e182c16084eb01a62bfc44c4039803601140298063011e132c0c2814d0322041c01c80f503f6064c35b81ca80c7006c000804504f200c66d38030808b018c035804480db164c03c404595e6006c13c80730126051402280a70f9501ae00d806304f201cc049800100d62b0408b8185084a023c0a684830f6231bc03b86bc80d709342e480fd01b1018e000801b00a6132c0ca81ad000e0ea413c8073012618b402d8251035a0b3c01981bb06d6056c0bc80fd01fe300a02dc7eb0fda343c3f8405398b60002022c279035a2bcc0c183a90fa500060a78195003603c4022810504f201cc04a800109961f0c271864b0f92198421c81350f7e050c02081ad00060a9c1918382808b000400d80f104f2000c0398093008a132c09a8439008206b402d87c30f7e138c0a186610c961f24153805280b7132c21c813504f201cc049805b02860bfc3ea87d71a320a8a02dc0f1026a132c21c8041035a0c8c08b805b029604940718bfe80bb137c26587c2800300040ad4041875235ba01bc3af0c4a3532010c4d70cc9006e08181950042132c03980410036137c0ad8157085200dc08083fd022e01241f884410c2a1d34524805d168a)) (q (ReplayFast.packedGroup 6 0x1f4c107868501561f6a006c005107a00343ec87d30cfe1f72017c661005202d4017806700ca2a7c2ef83e6801b001c00640b5807a02d405180590b2e02140b740b58ff601bc340880280bf0b7c175805e816702cc01086810cea2472059c02111ce199c472409983d20142007c099001d02c616b82e100bd02be02a80758006061a02ac05500e902b602a810480a30154028404f80aa013a032c0650321019e0338190805f00bc0c8404b80960642021c04303210036006814880fb018c03e40ab8d1a1442054c005039d029600281bc8147162c01e406580860192033c04300cd00ce01f8120804700140a7401b805a0d740514017807e08f2002c01b000e009c002811700c6029400b401b800a045c01c81870006015403a808d004d0016002818707fe000a002c0050035003e0078022803300640194013802600ca008c00f0021016e007805a801b00340194047801e011a053c00f15dd02960b3803281472f540194059801e0162050c2750065027e27f803281372c0c01940999aa200ca04bcb0f006502560078430812705d401940918066003c5a1408f979e00ca046cb0d0065022e3bd8032811334a40194087989600ca042c7610065020e66080328103325c019407f978a00ca03ec00f149501ee59a803280f31d140194077810200ca03ac00f012d01ce0428032809b0134019406b801e16ba034c00f0b59018e138803280c3003c1ec405f801e0f6a029c00f04a101460078228809f003c1114043808600ca025c087006501160418032807f0584019403d801e040a01cc04f006500de6b18032806b00d41804031801e0b6c17383da805b1b44019402b8bf200ac33c866d0d0e23b2015c02b0cea1a0448f402b91d2199c475400f806602240c881dd006600ac045800e805700cc044802c8053199433880290d0219e447140298ce22394343891880430ce4334401787ae00ca005c007028600cc0038a451b8e2a32000c0330002001c0bb86dc800300cc014804f0112076401980290096013c003800101ae11340bb826701062bc4026801f002e02240c885a307ce30045968b271a6a14840288237052e057c010800a805300cc6ed8267004d008e0eb803280370ffc0c840138da20d8c5ea40078066009c5ef8007032100263128194800f35d40ee400580c202240194003804e00140c88003086e00cc0448009029e040c0ca810701e2001c0318029006e06140bf8bdd008d001e0838101032a13c401980890206164c0a7824301e2000c21b8063099632a43708c1d1a2500160198007035a009c6a881910066001c0d68027020e132c0ca80890206004c689814b00462d340028185003605fa011c007035a0644001843718b600c2002c1910066344c0a582710006001c0d681950112040c0558437169a2a1c5238185011e15ec0808d4903fa13c43a3873f0e921d7437986e915561b942a7828d000a2e240c9837b03cd004e01380330112040c0ca82431aa2041a004c007001200ca003c191000e041c009802b0066010c0dd80230142000c05e80bf1626009c6b28d13105208141f281b88027053c0198089020600e40ca40078322004c0c4803d09be00cc04481c3066204dc00382510292132c4234013807a00cc01385f1000610dc04481c3066210f421d82511aca09c411c8013065a00c201ec027031200fc271864b0066011401e8693166900f60e1803301120cc41288007008606240178003007a10f4063814501aa03245ec8068808b192c34c8b34807f009c01980431a8e06240178089066200fc1e98a73157d00fe0c48033004e022400181c30662011431b85e3076a191c52d810d124e2bcc0038251028a0cd4422803f066d01160c480330112000c01e80c70662062457981c3000e09440a280d5108a211c01fc0c9031e204201ec0330112000c0e1833105a20524003825101a9001e12081028003000400340099aa206b2001c033004e0024044806101c235441388bdd035a292c1d383170af6061c08181950996000a004c0010012011401780330086041c1f3805f007a00fc0b1403d805e0f9c019808902060654121804300c2061c08084f103fa34f40bf806b035a359468982710be2351c325893309ca058c1eb803d0d050116022802f07ce00040048033011201842f8802f01fa01fc0c3804304e2344c3b08c0104ea01cc59c805308a201a413584e3136202c417940738c96011a031c135029d017e0178c4d0bb611a40344045800200cc004805f000200cc0048063005e022403084df0196114c02280010066002417882e905ba17c40178c7900c7036c689405f82f6344a02cc05902e2165c09540598b36163c0b4405382060ebc0bf404595ba0f9a014c4cb01e200a421c820c8007091409b80030e1a297c3a3875b1ad100ce00080a8806300042658009038a023c247873f0e921ca437280a9030a056c30488c3022e00fc0c840278002002200cc01f17a9004e15485cc802316ac0f140098152001e0038009001f061c0ca80ef03450026044819101160772003c1030346002400c80070026061c01381950b0614f408784cb00860c8c0a78439026a06740d480fd0182041c1218029001e1254387848f0c56188c0ad840b08fe05dc6ed812504a602645a486cd0eba1bcc3b38549006613b4388400f8052090c07881350b06) (q (ReplayFast.packedGroup 5 0x1400180ad01ea0172003c187001a00240038011001e012c03181dd004600e4045808f029610040c2400f80c6021c03b811707fe010a006c009000e009c023817e8013003400486610c6d0036013800d001e016c00486610026018c00f809f002e01cc040807f014a0e7c01b885a801b0034025805a801f001c0174009801a006c0048309002a012c0cf800f009e01340f48072801f00540068009033e012c00d8309001e014404c804d00e5003e00a800d001200640d381b1001e007443a8c870149007600a800900320eec00681a70362067c003801b061219842fa865d1a9e00742e280a5012615b40f5400f8cc20054003801b0032002429785290042197400e800e804315c401340198cc200540068009034e06c400d829b01520e341c9807d00690056330800900be00c4030801b0612025405880750042013a004c01b0cc20054035805900322a7c30285dd001206540808b0100da245a00cc0590cc201ac01685c7005212cc00c800d0cc20024057822f003a029200ac03d0032006c006866100120654057859700660054015890a802b0034057800702b6008c0258025032a19840348527010a045c1ef803b00c6005c6538185014a06dc038809d002a29c2016c00d005a0024057803311bd00b6330802b89c6001c26e4019805620f400c402b8032001c639401980b6006c3308007005a1aec0158ce5003100b60168033800e12e40ad402d807a06b41d580a9000a006c42c88df05920d0c0ea82cd10f1006e0068661005a016c003804b004e1374585801b00561aec019803f00f1007601f8007027a0072019c0050012012200ec0330039006e006805b034e067c013801b00b6001c3308b0b09ba02a40208868803b1aec32b865b023a0074050401b812e007c00d402d801a19840228053033e00b2029c00d008a016c025819b0342066401f80a500a6015c41c883680a72064409868110290116330804500a61aec03c802680b702bc0064053800e009c0318090808b1984013803780f600dc292806a806b1984051806910ca21c43338872805f0154006402d861a029a010c1bb049a020a00cc0b30af60d34010400d801a009c016801f01190036017800d007a198407e819501fe00242cb8019035a18dc02983ab10e206ec02d885d00d201ac04d84fb0069006601e81950b2e0024017800d0cc2011400c83630fb9011603487d8805f003405480a5004604d40c3832301110036002800d005e051c0a4803f00c60112017c00d06c2006600c808c801b1984093806900ca18840208367001a00ba032c66100d2028c093806f0cc201a4051811a801b0034310836f00de) (ReplayFast.packedGroup 1 0x38189000601540038003000a062401380f5015a00240058001014a1efa004c0070312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20236 : (runProg 6 (evenMask 217) (s20236,get4 s20236 0) p20236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h44 h46 h85 h98 h102 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4879 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,(R (R (R Z6979 u6 6) u70 70) u118 118),Z1008,Z1008⟩,(R u36 Z1828 36),Z3096⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5224,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1210,Z7683,Z1210,Z1210⟩,(R u46 (R u37 Z2284 37) 46),Z3280⟩,⟨⟨Z605,Z5821,Z605,Z605⟩,(R u91 Z1421 91),Z2594,Z3589⟩,⟨⟨Z772,(R (R (R Z6728 u6 6) u70 70) u118 118),Z772,Z772⟩,(R u27 Z1560 27),Z2862,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5021,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R (R (R Z7011 u6 6) u70 70) u104 104),Z1035,Z1035⟩,(R u37 Z1969 37),Z3158⟩,⟨⟨(R u65 Z434 65),Z5484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1251,(R Z7849 u118 118),Z1251,Z1251⟩,Z2407,Z3314⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z5953 u6 6) u70 70),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u85 Z1475 85),Z2675,Z3645⟩,⟨⟨Z812,(R (R (R Z6893 u6 6) u70 70) u104 104),Z812,Z812⟩,Z1603,Z2890,Z4105⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5089,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1106,Z7119,Z1106,Z1106⟩,Z2170,Z3233⟩,⟨⟨Z496,Z5601,Z496,Z496⟩,Z1347,(R u44 Z2442 44),Z3386⟩,⟨⟨Z709,(R (R Z6066 u6 6) u70 70),Z709,Z709⟩,Z1508,Z2754,Z3743⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6920 u6 6) u70 70),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1642,(R u121 Z2939 121),(R Z4739 u8 8)⟩⟩,⟨⟨⟨Z184,Z5161,Z184,Z184⟩,⟨Z1181,(R Z7453 u104 104),Z1181,Z1181⟩,(R u44 (R u36 Z2231 36) 44),Z3264⟩,⟨⟨(R u91 Z550 91),Z5737,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1383 91),(R (R Z2485 u104 104) u110 110),Z3470⟩,⟨⟨Z752,Z6134,Z752,Z752⟩,Z1534,Z2828,Z3818⟩,⟨⟨Z934,(R (R (R Z6943 u6 6) u70 70) u118 118),Z934,Z934⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2977 121),(R Z4777 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4890 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,(R (R (R Z6984 u6 6) u70 70) u104 104),Z1021,Z1021⟩,(R u36 (R Z1841 u34 34) 36),(R Z3102 u108 108)⟩,⟨⟨Z385,Z5295,Z385,Z385⟩,⟨(R Z1225 u8 8),Z7703,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u46 Z2335 46),Z3284⟩,⟨⟨(R Z615 u108 108),Z5847,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u91 Z1425 91),Z2626,Z3596⟩,⟨⟨Z777,Z6746,Z777,Z777⟩,(R u27 Z1571 27),Z2867,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5029,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1040,(R (R (R Z7015 u6 6) u70 70) u104 104),Z1040,Z1040⟩,(R u37 Z1973 37),(R u46 Z3174 46)⟩,⟨⟨Z455,Z5493,Z455,Z455⟩,(R u57 (R u27 Z1267 27) 57),(R (R Z2429 u103 103) u109 109),Z3323⟩,⟨⟨Z672,Z5970,Z672,Z672⟩,(R u85 Z1487 85),Z2682,Z3666⟩,⟨⟨Z818,(R (R Z6899 u6 6) u70 70),Z818,Z818⟩,Z1620,(R (R Z2906 u104 104) u118 118),Z4343⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),Z7143,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2217 u108 108),Z3240⟩,⟨⟨Z501,Z5648,Z501,Z501⟩,Z1354,(R u46 (R u44 Z2447 44) 46),Z3413⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R (R Z6070 u6 6) u70 70) u104 104),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,Z1513,(R Z2776 u38 38),Z3749⟩,⟨⟨Z901,(R (R Z6927 u6 6) u70 70),Z901,Z901⟩,Z1648,(R u121 Z2943 121),(R Z4750 u8 8)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5176,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1186 85),(R Z7467 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u44 Z2235 44),Z3268⟩,⟨⟨(R u91 Z558 91),Z5750,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1388 91),(R (R Z2537 u97 97) u117 117),Z3495⟩,⟨⟨Z757,(R (R Z6620 u104 104) u118 118),Z757,Z757⟩,Z1542,Z2837,Z3833⟩,⟨⟨(R u91 Z967 91),(R (R Z6948 u6 6) u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,Z1765,(R u121 Z2981 121),(R Z4799 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4906,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,(R (R Z6990 u6 6) u70 70),Z1027,Z1027⟩,(R u37 Z1882 37),(R u57 Z3112 57)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z5424,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1233,(R Z7775 u104 104),Z1233,Z1233⟩,(R u46 (R Z2353 u38 38) 46),Z3302⟩,⟨⟨Z621,Z5851,Z621,Z621⟩,(R u91 Z1429 91),Z2636,Z3613⟩,⟨⟨(R Z798 u8 8),(R Z6831 u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u91 Z1585 91),Z2871,(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5039,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1073 85),(R (R Z7030 u6 6) u70 70),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u121 Z2100 121),Z3188⟩,⟨⟨Z482,Z5538,Z482,Z482⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2434 u103 103) u109 109),Z3341⟩,⟨⟨(R u46 Z681 46),(R (R Z6038 u6 6) u70 70),(R u46 Z681 46),(R u46 Z681 46)⟩,Z1500,(R Z2694 u100 100),Z3690⟩,⟨⟨Z823,(R (R Z6906 u6 6) u70 70),Z823,Z823⟩,Z1629,(R u57 Z2929 57),Z4539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5125,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z7268 u104 104),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2222,Z3251⟩,⟨⟨Z508,Z5691,Z508,Z508⟩,Z1358,(R u46 Z2451 46),Z3441⟩,⟨⟨Z728,(R (R Z6085 u6 6) u70 70),Z728,Z728⟩,Z1517,Z2806,Z3757⟩,⟨⟨Z911,(R (R Z6931 u6 6) u70 70),Z911,Z911⟩,Z1652,(R u57 Z2948 57),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5188,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1190 85),Z7513,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u44 Z2239 44),Z3272⟩,⟨⟨(R u44 Z578 44),Z5792,(R u44 Z578 44),(R u44 Z578 44)⟩,(R u91 Z1392 91),Z2554,Z3548⟩,⟨⟨Z761,(R (R Z6716 u6 6) u70 70),Z761,Z761⟩,Z1547,(R (R Z2853 u103 103) u117 117),Z3854⟩,⟨⟨(R u91 Z977 91),(R (R Z6955 u6 6) u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R u57 (R u27 Z3014 27) 57),(R Z4811 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4919,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z7005 u6 6) u70 70),Z1031,Z1031⟩,(R u37 Z1959 37),(R u121 Z3132 121)⟩,⟨⟨Z406,Z5443,Z406,Z406⟩,⟨Z1243,(R Z7811 u104 104),Z1243,Z1243⟩,Z2398,Z3310⟩,⟨⟨Z644,Z5869,Z644,Z644⟩,(R Z1468 u21 21),Z2646,Z3619⟩,⟨⟨Z805,(R (R Z6887 u6 6) u70 70),Z805,Z805⟩,(R u91 Z1592 91),Z2875,(R Z4035 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5081,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R (R Z7034 u6 6) u70 70) u118 118),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u46 (R u44 Z2130 44) 46),(R (R Z3209 u110 110) u118 118)⟩,⟨⟨Z488,Z5568,Z488,Z488⟩,Z1329,(R u46 Z2438 46),Z3357⟩,⟨⟨(R u46 Z690 46),(R (R Z6057 u6 6) u70 70),(R u46 Z690 46),(R u46 Z690 46)⟩,Z1504,(R Z2698 u100 100),Z3696⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6914 u6 6) u70 70) u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1634,(R u121 Z2933 121),Z4671⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5141,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1175 85),(R Z7372 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u44 Z2227 44),Z3259⟩,⟨⟨(R u91 Z541 91),Z5729,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1379 91),Z2455,Z3449⟩,⟨⟨Z739,(R (R (R Z6092 u6 6) u70 70) u118 118),Z739,Z739⟩,Z1525,Z2815,Z3813⟩,⟨⟨Z930,(R (R Z6937 u6 6) u70 70),Z930,Z930⟩,Z1656,(R u121 Z2973 121),(R Z4764 u8 8)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5192,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1201,(R Z7663 u104 104),Z1201,Z1201⟩,(R u44 (R u36 Z2243 36) 44),Z3276⟩,⟨⟨Z593,Z5811,Z593,Z593⟩,(R u27 Z1398 27),(R u98 Z2581 98),Z3564⟩,⟨⟨Z766,(R (R Z6722 u6 6) u70 70),Z766,Z766⟩,Z1553,(R (R Z2858 u103 103) u117 117),Z3861⟩,⟨⟨Z989,(R (R Z6973 u6 6) u70 70),Z989,Z989⟩,(R u44 (R u36 Z1823 36) 44),(R u121 (R u91 Z3041 91) 121),(R Z4845 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4885 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1016,(R (R Z6980 u6 6) u70 70),Z1016,Z1016⟩,(R u44 (R u36 Z1835 36) 44),(R Z3099 u108 108)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5231,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1216,(R Z7685 u118 118),Z1216,Z1216⟩,(R u46 (R u37 Z2285 37) 46),Z3281⟩,⟨⟨Z608,Z5832,Z608,Z608⟩,(R u91 Z1422 91),Z2595,Z3591⟩,⟨⟨Z773,(R (R Z6729 u6 6) u70 70),Z773,Z773⟩,(R u27 Z1564 27),Z2863,Z3880⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5022,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1036,(R (R (R Z7012 u6 6) u70 70) u104 104),Z1036,Z1036⟩,(R u37 Z1970 37),(R u46 Z3166 46)⟩,⟨⟨(R u65 Z437 65),Z5490,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1252,Z2414,Z3315⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z5954 u6 6) u70 70),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u85 Z1481 85),Z2677,Z3652⟩,⟨⟨Z814,(R (R Z6896 u6 6) u70 70),Z814,Z814⟩,Z1606,Z2892,Z4107⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5090,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z7120 u104 104),Z1108,Z1108⟩,(R u44 Z2175 44),Z3234⟩,⟨⟨Z498,Z5606,Z498,Z498⟩,Z1350,Z2443,Z3388⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z6067 u6 6) u70 70),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,Z1509,Z2755,Z3745⟩,⟨⟨Z883,(R (R Z6921 u6 6) u70 70),Z883,Z883⟩,Z1645,(R u121 Z2940 121),(R Z4744 u8 8)⟩⟩,⟨⟨⟨Z188,Z5168,Z188,Z188⟩,⟨Z1182,Z7456,Z1182,Z1182⟩,(R u44 (R u36 Z2232 36) 44),Z3265⟩,⟨⟨(R u91 Z554 91),Z5747,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1384 91),(R (R (R Z2487 u104 104) u108 108) u110 110),Z3472⟩,⟨⟨Z753,Z6136,Z753,Z753⟩,Z1535,Z2829,Z3820⟩,⟨⟨Z935,(R (R Z6944 u6 6) u70 70),Z935,Z935⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2978 121),(R Z4780 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4898 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,(R (R Z6987 u6 6) u70 70),Z1022,Z1022⟩,(R u37 Z1879 37),(R Z3103 u108 108)⟩,⟨⟨Z387,Z5307,Z387,Z387⟩,⟨(R Z1226 u8 8),Z7704,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u46 Z2341 46),Z3290⟩,⟨⟨(R Z616 u108 108),Z5848,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1426 91),Z2627,Z3602⟩,⟨⟨Z780,(R Z6756 u104 104),Z780,Z780⟩,(R u27 Z1572 27),Z2868,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R (R Z7027 u6 6) u70 70),Z1041,Z1041⟩,(R u37 Z1974 37),(R u46 Z3175 46)⟩,⟨⟨Z459,Z5503,Z459,Z459⟩,(R u57 (R u27 Z1270 27) 57),(R (R Z2430 u103 103) u109 109),Z3327⟩,⟨⟨Z674,Z5982,Z674,Z674⟩,(R u85 Z1488 85),Z2686,Z3668⟩,⟨⟨Z819,(R (R Z6900 u6 6) u70 70),Z819,Z819⟩,Z1621,(R (R Z2908 u104 104) u118 118),Z4355⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5101,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1123 85),Z7144,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R Z2219 u108 108),Z3245⟩,⟨⟨Z504,Z5656,Z504,Z504⟩,Z1355,(R u46 (R u44 Z2448 44) 46),Z3415⟩,⟨⟨Z724,(R (R (R Z6071 u6 6) u70 70) u104 104),Z724,Z724⟩,Z1514,(R Z2777 u38 38),Z3750⟩,⟨⟨Z905,(R (R Z6928 u6 6) u70 70),Z905,Z905⟩,Z1649,(R u121 Z2944 121),(R Z4751 u8 8)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5177,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 Z1187 85),Z7482,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u44 Z2236 44),Z3269⟩,⟨⟨Z560,Z5751,Z560,Z560⟩,(R u91 Z1389 91),Z2541,Z3496⟩,⟨⟨Z758,(R (R Z6713 u6 6) u70 70),Z758,Z758⟩,Z1543,Z2839,Z3835⟩,⟨⟨(R u91 Z970 91),(R (R Z6950 u6 6) u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1791,(R u121 Z2982 121),(R Z4802 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4910,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1028,(R (R Z6991 u6 6) u70 70),Z1028,Z1028⟩,(R u37 Z1883 37),(R u57 Z3116 57)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z5431,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1235,(R Z7788 u118 118),Z1235,Z1235⟩,(R u46 (R Z2354 u38 38) 46),Z3304⟩,⟨⟨Z640,Z5852,Z640,Z640⟩,(R u91 Z1430 91),Z2639,Z3614⟩,⟨⟨(R Z799 u8 8),(R Z6859 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u91 Z1586 91),Z2872,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5040,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u85 Z1079 85),(R (R (R Z7031 u6 6) u70 70) u118 118),(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u121 Z2106 121),Z3197⟩,⟨⟨Z484,Z5555,Z484,Z484⟩,(R u121 (R u91 Z1296 91) 121),Z2435,Z3351⟩,⟨⟨Z683,(R (R Z6046 u6 6) u70 70),Z683,Z683⟩,Z1501,Z2695,Z3691⟩,⟨⟨Z826,(R (R Z6908 u6 6) u70 70),Z826,Z826⟩,Z1630,(R u121 Z2930 121),Z4621⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5127,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z7344,Z1148,Z1148⟩,(R u44 Z2224 44),Z3253⟩,⟨⟨Z509,Z5702,Z509,Z509⟩,(R u27 Z1363 27),(R u44 Z2452 44),Z3443⟩,⟨⟨Z729,(R (R Z6086 u6 6) u70 70),Z729,Z729⟩,Z1519,Z2808,Z3763⟩,⟨⟨Z913,(R (R Z6932 u6 6) u70 70),Z913,Z913⟩,Z1653,(R u57 Z2950 57),(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z300,Z5189,Z300,Z300⟩,⟨Z1193,(R Z7536 u118 118),Z1193,Z1193⟩,(R u44 (R u36 Z2240 36) 44),Z3273⟩,⟨⟨(R u44 Z580 44),Z5793,(R u44 Z580 44),(R u44 Z580 44)⟩,(R u91 Z1393 91),Z2559,Z3550⟩,⟨⟨Z763,(R (R Z6717 u6 6) u70 70),Z763,Z763⟩,Z1548,(R (R Z2855 u103 103) u117 117),Z3858⟩,⟨⟨(R u91 Z980 91),(R (R (R Z6956 u6 6) u70 70) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R u121 (R u91 Z3029 91) 121),(R Z4819 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4930,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R (R Z7006 u6 6) u70 70) u118 118),Z1032,Z1032⟩,(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z5457,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1244,(R (R Z7812 u104 104) u118 118),Z1244,Z1244⟩,Z2403,Z3311⟩,⟨⟨Z656,Z5870,Z656,Z656⟩,(R Z1469 u21 21),Z2647,Z3620⟩,⟨⟨Z808,(R (R Z6889 u6 6) u70 70),Z808,Z808⟩,(R u91 Z1596 91),Z2877,Z4087⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5084,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R (R Z7035 u6 6) u70 70) u118 118),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u98 Z2152 98),(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z489,Z5581,Z489,Z489⟩,Z1330,(R u46 Z2439 46),Z3382⟩,⟨⟨Z698,(R (R Z6058 u6 6) u70 70),Z698,Z698⟩,Z1505,(R Z2699 u100 100),Z3726⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6915 u6 6) u70 70),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1635,(R u121 Z2934 121),Z4709⟩⟩,⟨⟨⟨Z172,Z5145,Z172,Z172⟩,⟨(R u85 Z1176 85),(R Z7426 u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u44 (R u36 Z2228 36) 44),Z3260⟩,⟨⟨(R u91 Z544 91),Z5734,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1380 91),Z2471,Z3462⟩,⟨⟨Z747,(R (R Z6093 u6 6) u70 70),Z747,Z747⟩,Z1526,Z2821,Z3814⟩,⟨⟨Z931,(R (R (R Z6938 u6 6) u70 70) u104 104),Z931,Z931⟩,Z1657,(R u121 Z2974 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨Z334,Z5194,Z334,Z334⟩,⟨Z1203,(R (R Z7664 u104 104) u118 118),Z1203,Z1203⟩,(R u44 Z2246 44),Z3277⟩,⟨⟨Z596,Z5817,Z596,Z596⟩,(R u27 Z1399 27),(R u98 Z2583 98),Z3566⟩,⟨⟨Z768,(R (R (R Z6723 u6 6) u70 70) u104 104),Z768,Z768⟩,(R u27 Z1554 27),Z2859,Z3866⟩,⟨⟨Z1001,(R (R (R Z6974 u6 6) u70 70) u104 104),Z1001,Z1001⟩,(R u36 Z1825 36),Z3052,(R Z4855 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4886 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1018,(R (R Z6981 u6 6) u70 70),Z1018,Z1018⟩,(R u44 (R u36 Z1836 36) 44),Z3100⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5264,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1219,Z7700,Z1219,Z1219⟩,(R u37 Z2291 37),Z3282⟩,⟨⟨(R Z613 u108 108),Z5833,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u91 Z1423 91),Z2621,Z3593⟩,⟨⟨Z774,(R (R Z6730 u6 6) u70 70),Z774,Z774⟩,(R u27 Z1565 27),Z2865,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5025,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R (R (R (R Z7013 u6 6) u70 70) u104 104) u118 118),Z1037,Z1037⟩,(R u37 Z1971 37),(R u46 Z3172 46)⟩,⟨⟨(R u65 Z441 65),Z5491,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1253,Z2415,Z3316⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z5956 u6 6) u70 70),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u85 Z1482 85),Z2678,Z3661⟩,⟨⟨Z816,(R (R Z6897 u6 6) u70 70),Z816,Z816⟩,Z1614,Z2894,Z4175⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5091,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,Z7140,Z1110,Z1110⟩,Z2207,Z3236⟩,⟨⟨Z499,Z5628,Z499,Z499⟩,Z1351,Z2444,Z3390⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z6068 u6 6) u70 70),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,Z1511,Z2764,Z3746⟩,⟨⟨Z892,(R (R Z6923 u6 6) u70 70),Z892,Z892⟩,Z1646,(R u121 Z2941 121),(R Z4747 u8 8)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5174,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1183,Z7459,Z1183,Z1183⟩,(R u44 Z2233 44),Z3266⟩,⟨⟨(R u91 Z555 91),Z5748,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1385 91),(R u121 Z2516 121),Z3475⟩,⟨⟨Z754,Z6314,Z754,Z754⟩,Z1539,Z2830,Z3823⟩,⟨⟨(R u27 Z941 27),(R (R Z6945 u6 6) u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u102 (R u98 Z1755 98) 102),(R u121 Z2979 121),(R Z4792 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4899 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R Z6988 u6 6) u70 70),Z1025,Z1025⟩,(R u37 Z1880 37),Z3105⟩,⟨⟨Z396,Z5390,Z396,Z396⟩,⟨(R Z1227 u8 8),(R Z7707 u104 104),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u46 (R Z2350 u38 38) 46),Z3291⟩,⟨⟨(R Z617 u108 108),Z5849,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u91 Z1427 91),Z2630,Z3603⟩,⟨⟨Z783,(R Z6798 u104 104),Z783,Z783⟩,(R u91 Z1580 91),Z2869,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5033,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1069 85),(R (R (R Z7028 u6 6) u70 70) u118 118),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z2035 u8 8) u38 38),(R u46 Z3178 46)⟩,⟨⟨Z471,Z5504,Z471,Z471⟩,(R u121 (R u91 Z1284 91) 121),(R (R Z2432 u103 103) u109 109),Z3333⟩,⟨⟨(R u46 Z675 46),(R (R Z6030 u6 6) u70 70),(R u46 Z675 46),(R u46 Z675 46)⟩,(R u85 Z1493 85),Z2688,Z3670⟩,⟨⟨Z820,(R (R Z6901 u6 6) u70 70),Z820,Z820⟩,Z1622,(R (R Z2909 u104 104) u118 118),Z4359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5115,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1126 85),Z7165,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2220 u108 108),Z3246⟩,⟨⟨Z506,Z5683,Z506,Z506⟩,Z1356,(R u46 Z2449 46),Z3418⟩,⟨⟨Z726,(R (R (R Z6072 u6 6) u70 70) u104 104),Z726,Z726⟩,Z1515,(R Z2778 u38 38),Z3752⟩,⟨⟨Z906,(R (R (R Z6929 u6 6) u70 70) u118 118),Z906,Z906⟩,Z1650,(R u121 Z2945 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5179,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1188 85),(R Z7483 u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u44 (R u36 Z2237 36) 44),Z3270⟩,⟨⟨Z565,Z5752,Z565,Z565⟩,(R u91 Z1390 91),Z2548,Z3545⟩,⟨⟨Z759,(R (R Z6714 u6 6) u70 70),Z759,Z759⟩,Z1544,Z2841,Z3837⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1811,(R u57 (R u27 Z3003 27) 57),(R Z4806 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4914,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,(R (R (R Z7001 u6 6) u70 70) u104 104),Z1029,Z1029⟩,(R u37 Z1885 37),(R u57 Z3117 57)⟩,⟨⟨(R Z404 u104 104),Z5432,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1237,(R Z7794 u118 118),Z1237,Z1237⟩,(R u46 (R Z2355 u38 38) 46),Z3306⟩,⟨⟨Z642,Z5857,Z642,Z642⟩,Z1446,Z2642,Z3615⟩,⟨⟨(R Z801 u8 8),(R (R Z6860 u104 104) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u91 Z1590 91),Z2873,(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5052,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7032 u6 6) u70 70),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R (R Z2112 u97 97) u109 109),(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z485,Z5559,Z485,Z485⟩,Z1307,(R u46 (R u44 Z2436 44) 46),Z3353⟩,⟨⟨(R u46 Z684 46),(R (R Z6054 u6 6) u70 70),(R u46 Z684 46),(R u46 Z684 46)⟩,Z1502,(R Z2696 u100 100),Z3692⟩,⟨⟨Z828,(R (R (R Z6909 u6 6) u70 70) u104 104),Z828,Z828⟩,Z1631,(R u121 Z2931 121),Z4657⟩⟩,⟨⟨⟨Z141,Z5131,Z141,Z141⟩,⟨Z1158,(R Z7362 u104 104),Z1158,Z1158⟩,(R u44 (R u36 Z2225 36) 44),Z3257⟩,⟨⟨Z510,Z5725,Z510,Z510⟩,(R u27 Z1377 27),(R u44 Z2453 44),Z3445⟩,⟨⟨Z732,(R (R Z6087 u6 6) u70 70),Z732,Z732⟩,Z1520,Z2810,Z3810⟩,⟨⟨Z920,(R (R Z6934 u6 6) u70 70),Z920,Z920⟩,Z1654,(R u57 Z2951 57),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5190,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1194,(R (R Z7543 u104 104) u118 118),Z1194,Z1194⟩,(R u44 (R u36 Z2241 36) 44),Z3274⟩,⟨⟨(R u44 Z583 44),Z5798,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1394,(R u98 Z2570 98),Z3551⟩,⟨⟨Z764,(R (R Z6719 u6 6) u70 70),Z764,Z764⟩,Z1550,(R (R Z2856 u103 103) u117 117),Z3859⟩,⟨⟨(R u91 Z982 91),(R (R Z6957 u6 6) u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z1815 u97 97) u100 100),(R u121 (R u91 Z3038 91) 121),(R Z4822 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4933,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,(R (R Z7007 u6 6) u70 70),Z1033,Z1033⟩,(R u37 Z1961 37),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z411 1),Z5460,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1248,(R Z7813 u104 104),Z1248,Z1248⟩,Z2404,Z3312⟩,⟨⟨(R Z665 u69 69),Z5871,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1470,Z2662,Z3642⟩,⟨⟨Z810,(R (R Z6890 u6 6) u70 70),Z810,Z810⟩,(R u91 Z1597 91),Z2878,Z4093⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5086,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z7036 u6 6) u70 70),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u98 Z2163 98),Z3211⟩,⟨⟨Z492,Z5587,Z492,Z492⟩,Z1344,(R u44 Z2440 44),Z3384⟩,⟨⟨Z700,(R (R Z6060 u6 6) u70 70),Z700,Z700⟩,Z1506,(R u37 Z2703 37),Z3727⟩,⟨⟨(R u65 Z866 65),(R (R Z6917 u6 6) u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1640,(R u121 Z2937 121),Z4711⟩⟩,⟨⟨⟨Z175,Z5146,Z175,Z175⟩,⟨(R u85 Z1177 85),Z7429,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u44 Z2229 44),Z3262⟩,⟨⟨(R u91 Z546 91),Z5735,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1381 91),(R (R (R Z2482 u104 104) u108 108) u110 110),Z3465⟩,⟨⟨Z750,(R (R Z6094 u6 6) u70 70),Z750,Z750⟩,Z1528,Z2826,Z3816⟩,⟨⟨Z932,(R (R Z6941 u6 6) u70 70),Z932,Z932⟩,Z1658,(R u121 Z2975 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R Z347 u69 69),Z5197,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1206,Z7680,Z1206,Z1206⟩,(R u46 (R u37 Z2278 37) 46),Z3278⟩,⟨⟨Z602,Z5819,Z602,Z602⟩,(R u27 Z1400 27),(R u98 Z2587 98),Z3572⟩,⟨⟨Z770,(R (R Z6726 u6 6) u70 70),Z770,Z770⟩,(R u27 Z1558 27),Z2860,Z3868⟩,⟨⟨Z1002,(R (R Z6977 u6 6) u70 70),Z1002,Z1002⟩,(R u44 (R u36 Z1826 36) 44),(R u44 Z3069 44),(R Z4857 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4887 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,(R (R Z6983 u6 6) u70 70),Z1019,Z1019⟩,(R u44 (R u36 Z1838 36) 44),(R Z3101 u108 108)⟩,⟨⟨Z384,Z5288,Z384,Z384⟩,⟨(R Z1224 u8 8),(R Z7702 u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u46 Z2332 46),Z3283⟩,⟨⟨(R Z614 u108 108),Z5834,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u91 Z1424 91),Z2623,Z3595⟩,⟨⟨Z775,Z6743,Z775,Z775⟩,(R u27 Z1566 27),Z2866,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R (R Z7014 u6 6) u70 70) u104 104),Z1038,Z1038⟩,(R u37 Z1972 37),Z3173⟩,⟨⟨(R u65 Z443 65),Z5492,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2427,Z3317⟩,⟨⟨Z671,Z5958,Z671,Z671⟩,Z1483,Z2680,Z3663⟩,⟨⟨Z817,(R (R (R Z6898 u6 6) u70 70) u118 118),Z817,Z817⟩,Z1618,Z2903,Z4327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5095,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R Z7142 u118 118),Z1113,Z1113⟩,Z2214,Z3239⟩,⟨⟨Z500,Z5636,Z500,Z500⟩,Z1352,(R u46 (R u44 Z2446 44) 46),Z3412⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R (R Z6069 u6 6) u70 70) u104 104),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,Z1512,(R Z2774 u38 38),Z3747⟩,⟨⟨Z898,(R (R (R Z6924 u6 6) u70 70) u104 104),Z898,Z898⟩,Z1647,(R u121 Z2942 121),(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5175,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1184,(R Z7463 u104 104),Z1184,Z1184⟩,(R u44 (R u36 Z2234 36) 44),Z3267⟩,⟨⟨(R u91 Z557 91),Z5749,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1387 91),(R u121 Z2529 121),Z3489⟩,⟨⟨Z755,Z6458,Z755,Z755⟩,Z1540,Z2831,Z3824⟩,⟨⟨(R u91 Z964 91),(R (R Z6947 u6 6) u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R u121 Z2980 121),(R Z4795 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4900 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1026,(R (R (R Z6989 u6 6) u70 70) u118 118),Z1026,Z1026⟩,(R u37 Z1881 37),(R u57 Z3106 57)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5399,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1232,(R (R Z7773 u104 104) u118 118),Z1232,Z1232⟩,(R u46 (R Z2351 u38 38) 46),Z3296⟩,⟨⟨Z618,Z5850,Z618,Z618⟩,(R u91 Z1428 91),Z2632,Z3604⟩,⟨⟨Z796,(R Z6821 u104 104),Z796,Z796⟩,(R u91 Z1584 91),Z2870,Z3888⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5038,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1070 85),(R (R Z7029 u6 6) u70 70),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u121 Z2093 121),Z3180⟩,⟨⟨Z481,Z5505,Z481,Z481⟩,(R u121 (R u91 Z1293 91) 121),(R Z2433 u103 103),Z3339⟩,⟨⟨(R u46 Z678 46),(R (R Z6037 u6 6) u70 70),(R u46 Z678 46),(R u46 Z678 46)⟩,Z1496,Z2691,Z3689⟩,⟨⟨Z821,(R (R Z6902 u6 6) u70 70),Z821,Z821⟩,Z1626,(R (R Z2911 u104 104) u118 118),Z4407⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,Z7239,Z1132,Z1132⟩,(R Z2221 u108 108),Z3247⟩,⟨⟨Z507,Z5689,Z507,Z507⟩,Z1357,(R u46 Z2450 46),Z3420⟩,⟨⟨Z727,(R (R Z6081 u6 6) u70 70),Z727,Z727⟩,Z1516,(R Z2779 u38 38),Z3756⟩,⟨⟨Z909,(R (R Z6930 u6 6) u70 70),Z909,Z909⟩,Z1651,(R u57 Z2947 57),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5187,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1189 85),(R Z7504 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u44 (R u36 Z2238 36) 44),Z3271⟩,⟨⟨Z576,Z5789,Z576,Z576⟩,(R u91 Z1391 91),Z2552,Z3546⟩,⟨⟨Z760,(R (R Z6715 u6 6) u70 70),Z760,Z760⟩,Z1546,Z2850,Z3841⟩,⟨⟨(R u91 Z973 91),(R (R Z6954 u6 6) u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),(R u57 (R u27 Z3012 27) 57),(R Z4809 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4917,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R (R Z7004 u6 6) u70 70),Z1030,Z1030⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z3118 57)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z5441,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1241,(R (R Z7809 u104 104) u118 118),Z1241,Z1241⟩,Z2382,Z3307⟩,⟨⟨Z643,Z5858,Z643,Z643⟩,Z1447,Z2644,Z3616⟩,⟨⟨(R Z803 u8 8),(R (R Z6886 u6 6) u70 70),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u91 Z1591 91),Z2874,(R Z4033 u8 8)⟩⟩,⟨⟨⟨Z88,Z5077,Z88,Z88⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z7033 u6 6) u70 70),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,Z2117,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨Z486,Z5562,Z486,Z486⟩,Z1324,(R u46 Z2437 46),Z3355⟩,⟨⟨(R u46 Z687 46),(R (R Z6056 u6 6) u70 70),(R u46 Z687 46),(R u46 Z687 46)⟩,Z1503,(R Z2697 u100 100),Z3694⟩,⟨⟨Z830,(R (R Z6913 u6 6) u70 70),Z830,Z830⟩,Z1632,(R u121 Z2932 121),Z4659⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5136,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1167,Z7368,Z1167,Z1167⟩,(R u44 Z2226 44),Z3258⟩,⟨⟨Z511,Z5728,Z511,Z511⟩,(R u91 Z1378 91),(R u44 Z2454 44),Z3447⟩,⟨⟨Z733,(R (R (R Z6090 u6 6) u70 70) u118 118),Z733,Z733⟩,Z1524,Z2813,Z3811⟩,⟨⟨Z925,(R (R Z6935 u6 6) u70 70),Z925,Z925⟩,Z1655,(R u57 Z2953 57),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5191,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1199,Z7656,Z1199,Z1199⟩,(R u44 Z2242 44),Z3275⟩,⟨⟨Z592,Z5799,Z592,Z592⟩,(R u27 Z1397 27),(R u98 Z2577 98),Z3563⟩,⟨⟨Z765,(R (R Z6720 u6 6) u70 70),Z765,Z765⟩,Z1552,(R Z2857 u103 103),Z3860⟩,⟨⟨Z985,(R (R Z6971 u6 6) u70 70),Z985,Z985⟩,(R (R Z1817 u97 97) u103 103),(R u121 (R u91 Z3040 91) 121),(R Z4834 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5008,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,(R (R Z7008 u6 6) u70 70),Z1034,Z1034⟩,(R u37 Z1962 37),(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R u1 Z415 1),Z5462,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1249,(R (R Z7815 u104 104) u118 118),Z1249,Z1249⟩,Z2406,Z3313⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5872,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R Z1473 u21 21),Z2674,Z3644⟩,⟨⟨Z811,(R (R Z6892 u6 6) u70 70),Z811,Z811⟩,(R u91 Z1598 91),Z2879,Z4095⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z7073,Z1095,Z1095⟩,(R (R Z2166 u108 108) u110 110),Z3219⟩,⟨⟨Z495,Z5591,Z495,Z495⟩,Z1345,(R u44 Z2441 44),Z3385⟩,⟨⟨Z703,(R (R Z6065 u6 6) u70 70),Z703,Z703⟩,Z1507,(R u37 Z2708 37),Z3742⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6918 u6 6) u70 70),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1641,(R u121 Z2938 121),(R Z4733 u8 8)⟩⟩,⟨⟨⟨Z181,Z5147,Z181,Z181⟩,⟨(R u85 Z1178 85),Z7435,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u44 Z2230 44),Z3263⟩,⟨⟨(R u91 Z548 91),Z5736,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1382 91),(R (R (R Z2483 u104 104) u108 108) u110 110),Z3469⟩,⟨⟨Z751,(R (R Z6095 u6 6) u70 70),Z751,Z751⟩,Z1531,Z2827,Z3817⟩,⟨⟨Z933,(R (R Z6942 u6 6) u70 70),Z933,Z933⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2976 121),(R Z4767 u8 8)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u103 103),Z5204,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1208,(R Z7682 u118 118),Z1208,Z1208⟩,(R u46 (R u37 Z2281 37) 46),Z3279⟩,⟨⟨Z603,Z5820,Z603,Z603⟩,(R u27 Z1401 27),(R Z2589 u118 118),Z3575⟩,⟨⟨Z771,(R (R Z6727 u6 6) u70 70),Z771,Z771⟩,(R u27 Z1559 27),Z2861,Z3874⟩,⟨⟨Z1005,(R (R Z6978 u6 6) u70 70),Z1005,Z1005⟩,(R u44 (R u36 Z1827 36) 44),Z3074,(R Z4876 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20236 ok20236)
