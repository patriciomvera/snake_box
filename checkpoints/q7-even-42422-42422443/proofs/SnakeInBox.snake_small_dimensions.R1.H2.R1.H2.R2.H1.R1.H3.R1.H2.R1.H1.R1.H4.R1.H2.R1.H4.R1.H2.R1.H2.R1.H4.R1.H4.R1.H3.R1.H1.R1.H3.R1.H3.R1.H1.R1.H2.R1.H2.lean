import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s24799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 16577036300) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9445804900524521013262) (lf 7449731143) (lf 7449731143)) (lf 138554371768524)) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 9395961868) (lf 1515671) (lf 1515671)) (node (lf 53332287332425) (lf 891809489148756016) (lf 53332287332425) (lf 53332287332425)) (lf 16712114405)) (node (node (lf 12684845197) (lf 1008922871206674443) (lf 12684845197) (lf 12684845197)) (node (lf 4362592287) (lf 96768029491236) (lf 4362592287) (lf 4362592287)) (lf 70925010329693) (lf 9445872513899808129212)) (node (node (lf 1351717) (lf 8265042157312772997160) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 130856782774366) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 131407277777123) (lf 3277077))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 1112477078286237708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 792718202181648410) (lf 5839167571) (lf 5839167571)) (lf 1144045712428351662)) (node (node (lf 14295408787) (lf 125357412614188) (lf 14295408787) (lf 14295408787)) (node (lf 8120705081) (lf 9530179598) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 999906875724660804) (lf 14967087323) (lf 14967087323)) (lf 2023639)) (node (node (lf 990895282450497676) (lf 1144037459110920203) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325151) (lf 122057602613296) (lf 17114325151) (lf 17114325151)) (lf 70925010214945) (lf 9445881518900173848766)) (node (node (lf 125906229436549) (lf 1008916274136809516) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 720652911562194956) (lf 48933703852101) (lf 48933703852101)) (lf 8121032805) (lf 3408169))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 11879694504) (lf 1071955128611618852) (lf 11879694504) (lf 11879694504)) (node (lf 117112149942421) (lf 990879885126402080) (lf 117112149942421) (lf 117112149942421)) (lf 8657936433)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 12819341499) (lf 120956211920916) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441812044) (lf 129749620555856) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 8523833451)) (node (node (lf 122606218076311) (lf 1008889885857513496) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115288670369) (lf 122058944790596) (lf 106115288670369) (lf 106115288670369)) (lf 8634112179769926238370) (lf 70926620958785)) (node (node (lf 1384489) (lf 9371954894725486215220) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 76971720179724) (lf 1695949) (lf 1695949)) (lf 1117020816129425608) (lf 3309885))) (node (node (node (lf 81605370723245044522893318) (lf 1144021517937393688) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447573) (lf 135805256138832) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 7231970443788607258660) (lf 122609976533143) (lf 122609976533143)) (lf 2056403)) (node (node (lf 10404368998033136959498) (lf 963877535526600768) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11658900736126696767540) (lf 129752707727386) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 140202833862875) (lf 9445732885811436437596) (lf 140202833862875) (lf 140202833862875)) (lf 141304224768237)) (node (node (lf 10805829785) (lf 9150548914451132366872) (lf 10805829785) (lf 10805829785)) (node (lf 1859779) (lf 15570108496) (lf 1859779) (lf 1859779)) (lf 130307766132901) (lf 1157563659344150720)) (node (node (lf 1044936280432255140) (lf 9298122893429356281928) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7315497029) (lf 8560027918612425900046) (lf 7315497029) (lf 7315497029)) (lf 1925347) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 11879702671) (lf 16577200160) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 8707601874500905631764) (lf 7449731087) (lf 7449731087)) (lf 7449960495)) (node (node (lf 10403094675) (lf 1026927928699289640) (lf 10403094675) (lf 10403094675)) (node (lf 1564839) (lf 129751768203276) (lf 1564839) (lf 1564839)) (node (lf 66526426865689) (lf 1044931877553176624) (lf 66526426865689) (lf 66526426865689)) (lf 16980549845)) (node (node (lf 12684894357) (lf 1117009268907638868) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 11006509092) (lf 8523341883) (lf 8523341883)) (lf 53332690018337) (lf 70927023726687)) (node (node (lf 55528894308389) (lf 963869282075574316) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 130857722298476) (lf 127008023060679) (lf 127008023060679)) (lf 131407143526599) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 135799081926668) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 999883785980477466) (lf 14430134419) (lf 14430134419)) (lf 7449976913)) (node (node (lf 14295670933) (lf 878300895061114926) (lf 14295670933) (lf 14295670933)) (node (lf 12416622761) (lf 129751902421006) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 1153029265336959044) (lf 14967070931) (lf 14967070931)) (lf 113643749955258445950943288)) (node (node (lf 52229017165851) (lf 1135032463510175844) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567457) (lf 140749300564016) (lf 70922862567457) (lf 70922862567457)) (lf 123710025212065) (lf 8658083965)) (node (node (lf 8412526037914533249156) (lf 1117009263874179116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 6936714439023520940044) (lf 128106595147973) (lf 128106595147973)) (lf 8121032745) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 434227) (lf 1112519961656279088) (lf 434227) (lf 434227)) (node (lf 134704470204565) (lf 1153009474127659040) (lf 134704470204565) (lf 134704470204565)) (lf 7047094321)) (node (node (lf 84628054252200188107210772) (lf 1135014320561684532) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 140747421515796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 1071977664975962192) (lf 15101305045) (lf 15101305045)) (lf 16980599003)) (node (node (lf 8191075032088930599054) (lf 7822284261949826400280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7121298999747529801888) (lf 140750642741316) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 59930430971941) (lf 141304359002305)) (node (node (lf 10920940896786848227366) (lf 9371954898024021098554) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695939) (lf 1062926485121794060) (lf 1695939) (lf 1695939)) (lf 1117020815994978472) (lf 3522881))) (node (node (node (lf 113261375897743) (lf 954870333990141982) (lf 113261375897743) (lf 113261375897743)) (node (lf 6936804533563976614036) (lf 1112519964609069148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 891802891542118436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9224480056518695862450)) (node (node (lf 12550660251) (lf 1116999922857476160) (lf 12550660251) (lf 12550660251)) (node (lf 139101174472891) (lf 96767761055776) (lf 139101174472891) (lf 139101174472891)) (lf 140202833862815) (lf 139105067180221)) (node (node (lf 123708011454623) (lf 756691601769955358) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 14764703832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 134706081079493) (lf 3547567)) (node (node (lf 15704998050) (lf 8265105231896812109908) (lf 15704998050) (lf 15704998050)) (node (lf 7315496973) (lf 8781442890692871716878) (lf 7315496973) (lf 7315496973)) (lf 8389501035) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 16577495108) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 891794095449096212) (lf 16040845519) (lf 16040845519)) (lf 131407411994799)) (node (node (lf 1220629) (lf 1144021519011135528) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 84671925010446) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426767385) (lf 1062946276331159600) (lf 66526426767385) (lf 66526426767385)) (lf 16443416757)) (node (node (lf 14832607393) (lf 1026938375871692886) (lf 14832607393) (lf 14832607393)) (node (lf 12953575599) (lf 129753378816036) (lf 12953575599) (lf 12953575599)) (lf 53332555800657) (lf 141304358985951)) (node (node (lf 88255274378863047984037892) (lf 864793387331960876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 639588118269378572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076843046387410583718) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 401453) (lf 1153057303689166860) (lf 401453) (lf 401453)) (node (lf 51133264076869) (lf 792721500716531744) (lf 51133264076869) (lf 51133264076869)) (lf 7449944113)) (node (node (lf 5838659603) (lf 1116999921649516590) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 87970862596116) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 990900775847329862) (lf 16846119067) (lf 16846119067)) (lf 1153058410315284712)) (node (node (lf 86441664369572614550765582) (lf 1144040762276560998) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115691421857) (lf 122058407919676) (lf 106115691421857) (lf 106115691421857)) (lf 123709958095008) (lf 8658083937)) (node (node (lf 3154452519) (lf 9371954891426951331886) (lf 3154452519) (lf 3154452519)) (node (lf 127556839325892) (lf 6936768482219049484300) (lf 127556839325892) (lf 127556839325892)) (lf 128108608659625) (lf 3473717))) (node (node (node (lf 122891) (lf 878307490654584856) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 107764152664132) (lf 1532083) (lf 1532083)) (node (lf 1098995421161226388) (lf 9445723845626832846880) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13577380158383141290032)) (node (node (lf 101715631349909) (lf 963877535123947578) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 103364428267546) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1062977062656868432) (lf 1826911) (lf 1826911)) (lf 17114816699)) (node (node (lf 1318945) (lf 8265042148516679974936) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 122059079008326) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 107598678076773038304280612) (lf 141304224751809)) (node (node (lf 101716705222821) (lf 9298276011418640646208) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925315) (lf 8781695091172493295628) (lf 1925315) (lf 1925315)) (lf 8255283307) (lf 3227973))) (node (node (node (lf 5435940877) (lf 1035935127282958366) (lf 5435940877) (lf 5435940877)) (node (lf 9002857884217955877012) (lf 84671790792716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 1071946878650286116) (lf 66526426882133) (lf 66526426882133)) (lf 8121131093)) (node (node (lf 981886983952621714) (lf 963880284506996808) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953559221) (lf 10738073632) (lf 12953559221) (lf 12953559221)) (lf 8265145767599913156766) (lf 141304224653533)) (node (node (lf 123708011454617) (lf 1116979577059901470) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 15972810840) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041039229124) (lf 3244301)) (node (node (lf 59926672416805) (lf 9371981940512506298464) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 990869989521752078) (lf 15906611405) (lf 15906611405)) (lf 8389500973) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 12819226767) (lf 2023504) (lf 12819226767) (lf 12819226767)) (node (lf 663629) (lf 1153002877057892372) (lf 663629) (lf 663629)) (lf 1144045712696983758)) (node (node (lf 10182981059645284720658) (lf 109955995164716) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3825639449) (lf 103363622961166) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 891820484265033796) (lf 6241869907) (lf 6241869907)) (lf 974935)) (node (node (lf 14832607373) (lf 1026943873429831776) (lf 14832607373) (lf 14832607373)) (node (lf 12819325087) (lf 108863462883376) (lf 12819325087) (lf 12819325087)) (lf 53332555735073) (lf 140204578824415)) (node (node (lf 125905424130211) (lf 1008911876090232876) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729259987013) (lf 666609716033650700) (lf 57729259987013) (lf 57729259987013)) (lf 57731273498665) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 532529) (lf 1112519960179884058) (lf 532529) (lf 532529)) (node (lf 51132995510293) (lf 8560172043696106668064) (lf 51132995510293) (lf 51132995510293)) (lf 8657936489)) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 107762072190996) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669900) (lf 1153030364848652358) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 1153058410315186360)) (node (node (lf 105014166282383) (lf 711652306961285144) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557171377) (lf 108864805060676) (lf 106115557171377) (lf 106115557171377)) (lf 6913040483) (lf 8658067553)) (node (node (lf 15503532199) (lf 8265006135112823734324) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 882782498147827724) (lf 876623) (lf 876623)) (lf 136904835899593) (lf 3391803))) (node (node (node (lf 13691363460) (lf 1008913529116033048) (lf 13691363460) (lf 13691363460)) (node (lf 33538661720085) (lf 1112519962998456388) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 792723699739787300) (lf 52232775721031) (lf 52232775721031)) (lf 2007267)) (node (node (lf 101165808427158) (lf 1135014320964337722) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738221977645) (lf 10335485978) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 1153052355081388112) (lf 69825364418591) (lf 69825364418591)) (lf 70926889492573)) (node (node (lf 53330676293663) (lf 8265096191712208519192) (lf 53330676293663) (lf 53330676293663)) (node (lf 581699) (lf 140750776959046) (lf 581699) (lf 581699)) (lf 130307497681093) (lf 1157564759124410560)) (node (node (lf 8560118009301034123428) (lf 8412670170690432434248) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241787981) (lf 8560009904213916385294) (lf 6241787981) (lf 6241787981)) (lf 1941739) (lf 3162439))) (node (node (node (lf 3288604685) (lf 107213658357800) (lf 3288604685) (lf 3288604685)) (node (lf 93696104730989123072213014) (lf 103363488743436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287348761) (lf 882802289357127728) (lf 53332287348761) (lf 53332287348761)) (lf 7852564565)) (node (node (lf 14832378011) (lf 1117002671837872200) (lf 14832378011) (lf 14832378011)) (node (lf 1135012671898730676) (lf 127554087092256) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 9371950412022486253726) (lf 139104664527037)) (node (node (lf 1351843) (lf 7822284270745919422504) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 129757136912476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003074085041038983332) (lf 3162383)) (node (node (lf 33538124849165) (lf 9372081032898448162936) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 1071934784022380558) (lf 6376005711) (lf 6376005711)) (lf 138554371817700) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 91277957943850287122137102) (lf 12013649934) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 693635711844433940) (lf 5302181903) (lf 5302181903)) (lf 1957999)) (node (node (lf 1812111379) (lf 900827139132686376) (lf 1812111379) (lf 1812111379)) (node (lf 2023609) (lf 120955675049996) (lf 2023609) (lf 2023609)) (node (lf 66526963769429) (lf 96762929479728) (lf 66526963769429) (lf 66526963769429)) (lf 16712114389)) (node (node (lf 14832328845) (lf 1008922877850550356) (lf 14832328845) (lf 14832328845)) (node (lf 8523358271) (lf 103365099356196) (lf 8523358271) (lf 8523358271)) (lf 53332690051105) (lf 9335178535360133824700)) (node (node (lf 55528894275619) (lf 837768490630152236) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 129757942218856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108608643271) (lf 3326229))) (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450033) (lf 1112485874379390988) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 882790194729222170) (lf 14430150867) (lf 14430150867)) (lf 9372022478413690945710)) (node (node (lf 10268876933) (lf 136352529055788) (lf 10268876933) (lf 10268876933)) (node (lf 8120639529) (lf 120955809267726) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 1044942872669454404) (lf 14832853203) (lf 14832853203)) (lf 2039929)) (node (node (lf 990895282853150860) (lf 1144037463741677664) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1581121) (lf 127555160834096) (lf 1581121) (lf 1581121)) (lf 106390194929471084095471648) (lf 9408965512754617893054)) (node (node (lf 810740302977712260) (lf 1026930672914726956) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729796874309) (lf 8560009903114404757516) (lf 57729796874309) (lf 57729796874309)) (lf 7047258153) (lf 3424553))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 12886352046) (lf 882803945067020336) (lf 12886352046) (lf 12886352046)) (node (lf 134705007206597) (lf 999887084515360800) (lf 134705007206597) (lf 134705007206597)) (lf 7315529777)) (node (node (lf 48929945346069) (lf 1026927929504596020) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107355) (lf 127553281785876) (lf 12685107355) (lf 12685107355)) (node (lf 15101305051) (lf 130849266401360) (lf 15101305051) (lf 15101305051)) (lf 8523833403)) (node (node (lf 122606218076303) (lf 1116976278525018136) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197695665) (lf 127556503011396) (lf 141300197695665) (lf 141300197695665)) (lf 1876069) (lf 8657838145)) (node (node (lf 57727649128485) (lf 8265006138411358617658) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679555) (lf 990868890010124300) (lf 1679555) (lf 1679555)) (lf 1117020816129425576) (lf 3350935))) (node (node (node (lf 95668115988614) (lf 107212987269150) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973625493) (lf 135805658841168) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 8707709969688055742500) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056371)) (node (node (lf 10404369013426501148682) (lf 1008913531800387648) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11658900736126696767532) (lf 130852219371546) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 140202833862871) (lf 8781713156148537688168) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768221)) (node (node (lf 12953329823) (lf 9150593950447406153752) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 15838576720) (lf 1613893) (lf 1613893)) (lf 134705812644037) (lf 3162371)) (node (node (lf 12483674274) (lf 8412724213885960978504) (lf 12483674274) (lf 12483674274)) (node (lf 5167947789) (lf 8707601871202370748430) (lf 5167947789) (lf 5167947789)) (lf 2056427) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 12013928496) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 792714903646765076) (lf 14966972615) (lf 14966972615)) (lf 8523735143)) (node (node (lf 14161191059) (lf 1035935127954047016) (lf 14161191059) (lf 14161191059)) (node (lf 1564823) (lf 130851279847436) (lf 1564823) (lf 1564823)) (node (lf 66526963769417) (lf 1062946276331094064) (lf 66526963769417) (lf 66526963769417)) (lf 16980549813)) (node (node (lf 14832378005) (lf 1135023667417153620) (lf 14832378005) (lf 14832378005)) (node (lf 8523341871) (lf 11006574628) (lf 8523341871) (lf 8523341871)) (lf 70925010329681) (lf 115457138711704186634747966)) (node (node (lf 55528894341157) (lf 1008905279020367916) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093634) (lf 140753327095916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 131407143297191) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 401455) (lf 1112516660705427468) (lf 401455) (lf 401455)) (node (lf 8043744303020015894674) (lf 1153006175592775706) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7449976881)) (node (node (lf 7822230218758660702340) (lf 878307492130979886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 130851414065166) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 1062957271447437380) (lf 16846151899) (lf 16846151899)) (lf 113643749955258445950812216)) (node (node (lf 52229017165839) (lf 1144039662764933220) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862469153) (lf 107764756545596) (lf 70922862469153) (lf 70922862469153)) (lf 141302345490593) (lf 8658083961)) (node (node (lf 1026919682161262724) (lf 1117015860944044076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127556839325892) (lf 7231862344203410636812) (lf 127556839325892) (lf 127556839325892)) (lf 7047028777) (lf 3440943))) (node (node (node (lf 13355901063) (lf 878294296514854936) (lf 13355901063) (lf 13355901063)) (node (lf 483379) (lf 1071960077420576828) (lf 483379) (lf 483379)) (node (lf 1098999269653364932) (lf 999887084515426336) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8657707057)) (node (node (lf 10330573028832560988180) (lf 1144021519816441908) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 87971265249306) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1153042459476590672) (lf 16980386013) (lf 16980386013)) (lf 16980598971)) (node (node (lf 8191210140627843104918) (lf 8265006119719660945432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545776) (lf 13288210502) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 57731139018789) (lf 141304358969537)) (node (node (lf 10920940896786848227364) (lf 9150593972437638709312) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794255) (lf 1071933684510752780) (lf 1794255) (lf 1794255)) (lf 1925227) (lf 3547567))) (node (node (node (lf 927837191354310790) (lf 963877533244899358) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002857885867424759972) (lf 1112519965414375528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 90165859713060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007157)) (node (node (lf 14698373275) (lf 1135014321366990912) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 103364830920736) (lf 12685107381) (lf 12685107381)) (lf 140202699612375) (lf 141304224719085)) (node (node (lf 12953329817) (lf 8264898036627138740254) (lf 12953329817) (lf 12953329817)) (node (lf 97926681079912863791333380) (lf 14898937944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 134706081079461) (lf 3383707)) (node (node (lf 128655344124066) (lf 9150548947436481200212) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738501) (lf 8560172033800502018062) (lf 14832738501) (lf 14832738501)) (lf 7315742765) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 131404458762415) (lf 655411) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 81369766690836) (lf 14966972559) (lf 14966972559)) (lf 140203773485231)) (node (node (lf 46732801155093) (lf 107214463729708) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 87970459942926) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 8707908134668730171440) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 991351)) (node (node (lf 12684796045) (lf 1117010368419266646) (lf 12684796045) (lf 12684796045)) (node (lf 12953575583) (lf 130852890460196) (lf 12953575583) (lf 12953575583)) (lf 70925010313305) (lf 141304358887647)) (node (node (lf 88255274414891845003001860) (lf 1008908577555300396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 8190993956846249820172) (lf 1646665) (lf 1646665)) (lf 9076870067985174806694) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 98415820800014) (lf 4362477609) (lf 4362477609)) (node (lf 64327672078421) (lf 8560081971703559094304) (lf 64327672078421) (lf 64327672078421)) (lf 8657952849)) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 90169885884436) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 999907975236288582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445854497302812360888)) (node (node (lf 88521357615247) (lf 1135043458626453624) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691323553) (lf 129754989428796) (lf 106115691323553) (lf 106115691323553)) (lf 1153045214564941984) (lf 8658083905)) (node (node (lf 6912548903) (lf 7084387492795500675124) (lf 6912548903) (lf 6912548903)) (node (lf 15570903238) (lf 7231916387398939181068) (lf 15570903238) (lf 15570903238)) (lf 136904835915977) (lf 3359031))) (node (node (node (lf 221195) (lf 900827138058944536) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 135802840023108) (lf 1466531) (lf 1466531)) (node (lf 9003002017000365523092) (lf 9445732852826087604256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1007733)) (node (node (lf 828750302635278484) (lf 1008913531397734458) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 107762474844186) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 1071984262045827152) (lf 69825498701911) (lf 69825498701911)) (lf 16846119099)) (node (node (lf 2214846489) (lf 8486403077401597247512) (lf 2214846489) (lf 2214846489)) (node (lf 9445602263833815416992) (lf 127556637229126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 130307766132963) (lf 141304224555201)) (node (node (lf 128104984289445) (lf 9372062987713613070400) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925339) (lf 693632413309550606) (lf 1925339) (lf 1925339)) (lf 16040960235) (lf 3260741))) (node (node (node (lf 3288604687) (lf 1116999920575774750) (lf 3288604687) (lf 3288604687)) (node (lf 466983) (lf 87970325725196) (lf 466983) (lf 466983)) (node (lf 48934106603545) (lf 1071946878650351652) (lf 48934106603545) (lf 48934106603545)) (lf 8121131061)) (node (node (lf 10805797013) (lf 1008916280780783688) (lf 10805797013) (lf 10805797013)) (node (lf 139101174472885) (lf 10738139168) (lf 139101174472885) (lf 139101174472885)) (lf 9371954918371161194654) (lf 141304224653501)) (node (node (lf 1008911880453079192) (lf 8265006123018195828766) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172896167502018) (lf 17180917848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8707908163813707907236) (lf 3260685)) (node (node (lf 33538393350157) (lf 9298276029010826690656) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 999877188910710798) (lf 14832738445) (lf 14832738445)) (lf 110016824868412175078228012) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 16577708126) (lf 16040452239) (lf 16040452239)) (node (lf 6510223433) (lf 990873288056700948) (lf 6510223433) (lf 6510223433)) (lf 1144045712696983726)) (node (node (lf 10182981059645083369476) (lf 109964249595948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120639541) (lf 107761669537806) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 9445624786226239815748) (lf 8255152219) (lf 8255152219)) (lf 2040055)) (node (node (lf 990879889287708812) (lf 1035951072684589152) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325179) (lf 11811815472) (lf 17114325179) (lf 17114325179)) (lf 70925010313249) (lf 9445881521099734106334)) (node (node (lf 125906229436579) (lf 1135012667535654956) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 6493974566855176880140) (lf 48933703852103) (lf 48933703852103)) (lf 8121032807) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783081) (lf 1112485875721568288) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726248130400632852) (lf 891800692518862880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7315726417)) (node (node (lf 14429642899) (lf 900827139937992756) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 108861583835156) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 8781650087062056714310) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056315)) (node (node (lf 122606352326799) (lf 8264852997332330070040) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557105825) (lf 13153992772) (lf 106115557105825) (lf 106115557105825)) (lf 15504023779) (lf 8658067521)) (node (node (lf 15503515811) (lf 9298023803242437673012) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 8117450174931155845132) (lf 745539) (lf 745539)) (lf 136904835899561) (lf 3506491))) (node (node (node (lf 1171471) (lf 1035935126880305176) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1112519963132674118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 792723700276658212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007251)) (node (node (lf 101165808427156) (lf 1144021520219095098) (lf 101165808427156) (lf 101165808427156)) (node (lf 68723839311925) (lf 120956614574106) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 999920069864292440) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889492541)) (node (node (lf 4362346521) (lf 9150539907251877609496) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 720976) (lf 1614019) (lf 1614019)) (lf 130307497681061) (lf 9482770506747171569856)) (node (node (lf 1044931881915957412) (lf 9150539933640156676168) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7315529805) (lf 6493992582353198022670) (lf 7315529805) (lf 7315529805)) (lf 16040943843) (lf 3211591))) (node (node (node (lf 5436088333) (lf 878297596123529256) (lf 5436088333) (lf 5436088333)) (node (lf 1515699) (lf 107761535320076) (lf 1515699) (lf 1515699)) (node (lf 66526426882121) (lf 882802289893998640) (lf 66526426882121) (lf 66526426882121)) (lf 7852564533)) (node (node (lf 10403094669) (lf 1135017070347386952) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 129753110380576) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 139104127525053)) (node (node (lf 15235063971) (lf 8265006128515753967656) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 130856648556636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 3522835)) (node (node (lf 59927477723173) (lf 9395658764) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449747535) (lf 1152999578523009038) (lf 7449747535) (lf 7449747535)) (lf 130307833233612) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 11879702695) (lf 10737836064) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 720657309608706068) (lf 7449862223) (lf 7449862223)) (lf 7449960551)) (node (node (lf 82814444134824463330082835) (lf 954870334661230632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564851) (lf 122055186694156) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 990888681219424304) (lf 53332287332377) (lf 53332287332377)) (lf 16712114357)) (node (node (lf 14832607387) (lf 1026937276360065108) (lf 14832607387) (lf 14832607387)) (node (lf 4228341807) (lf 107763145932836) (lf 4228341807) (lf 4228341807)) (lf 53332690018385) (lf 9445872510601273245884)) (node (node (lf 29140078370853) (lf 864790088797028396) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 130857453863016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407277777095) (lf 3375385))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 26941189365801) (lf 846775145632071692) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 891797393983979546) (lf 14295916691) (lf 14295916691)) (lf 7449976937)) (node (node (lf 12147957909) (lf 138551552344108) (lf 12147957909) (lf 12147957909)) (node (lf 8120639513) (lf 122055320911886) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1062957271447371844) (lf 16846135515) (lf 16846135515)) (lf 70926621024345)) (node (node (lf 1302559) (lf 1035953271707844708) (lf 1302559) (lf 1302559)) (node (lf 35738221944865) (lf 129754184122416) (lf 35738221944865) (lf 35738221944865)) (lf 106390194929471083827036192) (lf 2105473)) (node (node (lf 1026919682362613922) (lf 1035937872303685676) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57730333745221) (lf 8781370831999322030092) (lf 57730333745221) (lf 57730333745221)) (lf 66527500738601) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 105564995961000) (lf 135801497845808) (lf 105564995961000) (lf 105564995961000)) (node (lf 121510330671253) (lf 1044923081460154400) (lf 121510330671253) (lf 121510330671253)) (lf 8657903697)) (node (node (lf 48930482233365) (lf 1035935128759353396) (lf 48930482233365) (lf 48930482233365)) (node (lf 16845873339) (lf 129752305074196) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 140746079010896) (lf 14832853205) (lf 14832853205)) (lf 17114833147)) (node (node (lf 122606218043535) (lf 7379508360984463310872) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695649) (lf 129755526299716) (lf 141300197695649) (lf 141300197695649)) (lf 59930162520101) (lf 141304359002361)) (node (node (lf 89464347826477860678582308) (lf 9298023806540972556346) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 999876089399083020) (lf 1794253) (lf 1794253)) (lf 1049465172316979368) (lf 3375425))) (node (node (node (lf 113260302033030) (lf 878300893987373086) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702591025317) (lf 140754065293392) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951382) (lf 882795692287361060) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1859795)) (node (node (lf 10404369013426299748362) (lf 1026927930309902400) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11658900734477227950124) (lf 140747824168986) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 123710025162911) (lf 141304224768189)) (node (node (lf 15100813471) (lf 9298167903037351002136) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 15972810832) (lf 55531042054213) (lf 55531042054213)) (lf 134705812644005) (lf 3227907)) (node (node (lf 15704899746) (lf 9150593976835685220424) (lf 15704899746) (lf 15704899746)) (node (lf 7315628109) (lf 8560081961807954444302) (lf 7315628109) (lf 7315628109)) (lf 1941613) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (node (lf 97318524477583) (lf 16577331248) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 7231970434992514236436) (lf 16040714439) (lf 16040714439)) (lf 7449927727)) (node (node (lf 14161240211) (lf 1116999921246863400) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 140746884644876) (lf 2023615) (lf 2023615)) (node (lf 53332287234073) (lf 1071953475720052784) (lf 53332287234073) (lf 53332287234073)) (lf 16443547861)) (node (node (lf 12684894349) (lf 1144030866671910996) (lf 12684894349) (lf 12684894349)) (node (lf 8523341855) (lf 122056797306916) (lf 8523341855) (lf 8523341855)) (lf 53332689952801) (lf 115457138711704186634616894)) (node (node (lf 88253503491431971867082756) (lf 1026919677798285356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 140753461313646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076870068535266394310) (lf 3162395))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 3288703017) (lf 1071955127001006092) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 6493992592248802672672) (lf 1744981) (lf 1744981)) (lf 8657952873)) (node (node (lf 2080579607) (lf 900827139535339566) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 140747018862606) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 1153029265337024580) (lf 14967070875) (lf 14967070875)) (lf 113643491687329514818043960)) (node (node (lf 52228882915343) (lf 1117019164512288870) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268288241712) (lf 12617121852) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 141302345474209) (lf 70927023808609)) (node (node (lf 1026919682362613892) (lf 1144037459110920236) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490503876) (lf 738667310071709708) (lf 13490503876) (lf 13490503876)) (lf 136904835916005) (lf 3391797))) (node (node (node (lf 13356032135) (lf 878297595049787416) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 1112519962461585468) (lf 417811) (lf 417811)) (node (lf 990909030104334484) (lf 1062937480238137376) (lf 990909030104334484) (lf 990909030104334484)) (lf 13577380159482921549872)) (node (node (lf 10330573028833030774804) (lf 878307492936286266) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 35738222026805) (lf 90170288537626) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353237) (lf 1071978764487606352) (lf 16980353237) (lf 16980353237)) (lf 17114816747)) (node (node (lf 8191210140627843104910) (lf 7822320290746845429784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602264933595545760) (lf 13288276038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 64328745918501) (lf 141304358772929)) (node (node (lf 97318121824421) (lf 9298167925027583557696) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925327) (lf 1152998479011381260) (lf 1925327) (lf 1925327)) (lf 7449976939) (lf 3178821))) (node (node (node (lf 2214715405) (lf 1008913529518686238) (lf 2214715405) (lf 2214715405)) (node (lf 9002857885867424759956) (lf 78074720927756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 990882084149657636) (lf 53332287348821) (lf 53332287348821)) (lf 8389599349)) (node (node (lf 102815008776339) (lf 1144021520621748288) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 107762877497376) (lf 139100906021045) (lf 139100906021045)) (lf 122610245099679) (lf 141304224719069)) (node (node (lf 15100813465) (lf 954849988058644510) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115943859833552900) (lf 15570108504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 130307497435301) (lf 3178765)) (node (node (lf 33538393350181) (lf 9150593983432754987092) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 8707745986390446866446) (lf 15906480325) (lf 15906480325)) (lf 8389501029) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 1466448) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 990873288056635412) (lf 16040714383) (lf 16040714383)) (lf 140203773452463)) (node (node (lf 10182836929063844724740) (lf 107214866432044) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543157) (lf 90169483231246) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 8781695110963702595632) (lf 1794139) (lf 1794139)) (lf 1040503)) (node (node (lf 14832279693) (lf 1135024766928781398) (lf 14832279693) (lf 14832279693)) (node (lf 17114341567) (lf 103365904662576) (lf 17114341567) (lf 17114341567)) (lf 53332555800609) (lf 141304358887615)) (node (node (lf 88255274414894044026257412) (lf 1135009369000722476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 8559928838321111941132) (lf 44535120453701) (lf 44535120453701)) (lf 1908841) (lf 3293467))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 4362477609) (lf 1153057303823384590) (lf 4362477609) (lf 4362477609)) (node (lf 51133264076821) (lf 882793493264105504) (lf 51133264076821) (lf 51133264076821)) (lf 8657952817)) (node (node (lf 10671562903) (lf 1144021519413788718) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 96766955749396) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 1071965570347958342) (lf 1810525) (lf 1810525)) (lf 1153058410315284664)) (node (node (lf 122606352326811) (lf 1144050657881211000) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197744817) (lf 130854501072956) (lf 141300197744817) (lf 141300197744817)) (lf 140752589668512) (lf 70927023611969)) (node (node (lf 6912598055) (lf 8264979113515059462196) (lf 6912598055) (lf 6912598055)) (node (lf 15570903236) (lf 8707655913298387664908) (lf 15570903236) (lf 15570903236)) (lf 136904835915945) (lf 3424567))) (node (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 1044942877702815812) (lf 1466515) (lf 1466515)) (node (lf 1098999269653250196) (lf 6936768495413189017636) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 111830139851395718072385586)) (node (node (lf 87971199107220) (lf 1035935129162006586) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570860085) (lf 108861986488346) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 1153049056546455632) (lf 53332690001951) (lf 53332690001951)) (lf 9372081034554964132026)) (node (node (lf 4362346527) (lf 9150485864056349065240) (lf 4362346527) (lf 4362346527)) (node (lf 1597507) (lf 129755660517446) (lf 1597507) (lf 1597507)) (lf 128108474425541) (lf 141303956119745)) (node (node (lf 128105521160357) (lf 9372081002112122585152) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053962173398220994) (lf 6936696425724523053070) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 15906726115) (lf 3293509))) (node (node (node (lf 5436088335) (lf 1135014319085289502) (lf 5436088335) (lf 5436088335)) (node (lf 466967) (lf 90169349013516) (lf 466967) (lf 466967)) (node (lf 53332287348809) (lf 7231970450385677025328) (lf 53332287348809) (lf 53332287348809)) (lf 8389566549)) (node (node (lf 10805797005) (lf 1026930679290298440) (lf 10805797005) (lf 10805797005)) (node (lf 16980123837) (lf 120957017227296) (lf 16980123837) (lf 16980123837)) (lf 9371954918371161129118) (lf 141304224522429)) (node (node (lf 1335331) (lf 9371954882630858309662) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 122060555403356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003056068993060733092) (lf 3293453)) (node (node (lf 59927477755949) (lf 9372063005305799114848) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480269) (lf 1044913185855504398) (lf 15906480269) (lf 15906480269)) (lf 139104127590605) (lf 3244381)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 15839158380) (lf 131403384938639) (lf 131403384938639)) (node (lf 663625) (lf 8560280123490093989908) (lf 663625) (lf 663625)) (lf 1076488969238724782)) (node (node (lf 10182981059645284720644) (lf 116561319460908) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543145) (lf 108861181181966) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 107758045757508) (lf 6241869851) (lf 6241869851)) (lf 2089207)) (node (node (lf 990895282853200020) (lf 1117015865977405536) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819226783) (lf 11811881008) (lf 12819226783) (lf 12819226783)) (lf 70925010280529) (lf 9445881521099734106302)) (node (node (lf 125906229469349) (lf 954873077803057196) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 6936696424625011425292) (lf 57729796874311) (lf 57729796874311)) (lf 7047274537) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 105564995961000) (lf 98417028759584) (lf 105564995961000) (lf 105564995961000)) (node (lf 121510330785989) (lf 891800693055733792) (lf 121510330785989) (lf 121510330785989)) (lf 7315726385)) (node (node (lf 14429708439) (lf 954870335466537012) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 9932767252) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861196) (lf 120952453791824) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 8523849851)) (node (node (lf 122608365609119) (lf 7379454317788934766616) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728433) (lf 13154058308) (lf 141300197728433) (lf 141300197728433)) (lf 15772475619) (lf 8658034785)) (node (node (lf 15503581351) (lf 8265042163909842763828) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 8707745985290935238668) (lf 876635) (lf 876635)) (lf 128108474212521) (lf 3522875))) (node (node (node (lf 2080497671) (lf 1116999920173121560) (lf 2080497671) (lf 2080497671)) (node (lf 93091568025198314593337364) (lf 12013207632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 8117360116132747804708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007219)) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 122056126218266) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 1153042459476590680) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889361469)) (node (node (lf 6509830169) (lf 9298113859841822457880) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 14764703824) (lf 1630403) (lf 1630403)) (lf 134706081112293) (lf 1157564759124213952)) (node (node (lf 1044936279962468516) (lf 8265105225299742343240) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436448781) (lf 7231862345302922264590) (lf 5436448781) (lf 5436448781)) (lf 16846282987) (lf 3227975))) (node (node (node (lf 5436219405) (lf 878300894658461736) (lf 5436219405) (lf 5436219405)) (node (lf 1564857) (lf 108861046964236) (lf 1564857) (lf 1564857)) (node (lf 48934106505241) (lf 8560172052492199690288) (lf 48934106505241) (lf 48934106505241)) (lf 7852433461)) (node (node (lf 12684845205) (lf 1144024269602144328) (lf 12684845205) (lf 12684845205)) (node (lf 4362592315) (lf 130852622024736) (lf 4362592315) (lf 4362592315)) (lf 53332690051161) (lf 9445872513900345131228)) (node (node (lf 1368227) (lf 9150449844055423057960) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 140752253354076) (lf 1630279) (lf 1630279)) (lf 61029942616135) (lf 3178773)) (node (node (lf 59926403915789) (lf 12013633548) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465167) (lf 8781650056275731136526) (lf 5436465167) (lf 5436465167)) (lf 138554371817676) (lf 3211615))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 12819243183) (lf 12013797408) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 738671708118220820) (lf 6375989263) (lf 6375989263)) (lf 8523735147)) (node (node (lf 10134659219) (lf 1008913530189774888) (lf 10134659219) (lf 10134659219)) (node (lf 1466519) (lf 127552744914956) (lf 1466519) (lf 1466519)) (node (lf 48933972287513) (lf 999895880608383024) (lf 48933972287513) (lf 48933972287513)) (lf 16980549861)) (node (node (lf 10805747853) (lf 1035944475614822484) (lf 10805747853) (lf 10805747853)) (node (lf 4228341791) (lf 108862657576996) (lf 4228341791) (lf 4228341791)) (lf 70925010329689) (lf 2089087)) (node (node (lf 55528357437477) (lf 954862082686615596) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 140753058660456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 128108608413863) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 3288719401) (lf 98415686582284) (lf 3288719401) (lf 3288719401)) (node (lf 14698602707) (lf 990876586591518746) (lf 14698602707) (lf 14698602707)) (lf 8657952877)) (node (node (lf 14295441557) (lf 139651063988268) (lf 14295441557) (lf 14295441557)) (node (lf 12953526453) (lf 127552879132686) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 1071964470836330564) (lf 14832853147) (lf 14832853147)) (lf 113643749955258445950943320)) (node (node (lf 18144022454287) (lf 1117018065000661092) (lf 18144022454287) (lf 18144022454287)) (node (lf 70922862567473) (lf 130853695766576) (lf 70922862567473) (lf 70922862567473)) (lf 141302345490653) (lf 70927023841401)) (node (node (lf 1026913085091496068) (lf 1008922871206674476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57730333810761) (lf 6493992581253686394892) (lf 57730333810761) (lf 57730333810761)) (lf 8121032777) (lf 3522857))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 12886352040) (lf 1112516663121346608) (lf 12886352040) (lf 12886352040)) (node (lf 134705007206549) (lf 1071944679627030560) (lf 134705007206549) (lf 134705007206549)) (lf 8657903665)) (node (node (lf 10330573015638421454868) (lf 1116999922052169780) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16845856923) (lf 130851816718356) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 999920069864292432) (lf 139103322218709) (lf 139103322218709)) (lf 16980599019)) (node (node (lf 122608365592719) (lf 8264979098121896673304) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197630113) (lf 130855037943876) (lf 141300197630113) (lf 141300197630113)) (lf 59930430971973) (lf 141304359002337)) (node (node (lf 10920940892388331929636) (lf 9298167921729048674362) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925325) (lf 1044912086343876620) (lf 1925325) (lf 1925325)) (lf 1117020816129196200) (lf 3440961))) (node (node (node (lf 113261375774854) (lf 878307491057238046) (lf 113261375774854) (lf 113261375774854)) (node (lf 103915996881045) (lf 135805658841176) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 8707745998485074772004) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1859763)) (node (node (lf 10671579283) (lf 1035935129564659776) (lf 10671579283) (lf 10671579283)) (node (lf 12953559227) (lf 90170691190816) (lf 12953559227) (lf 12953559227)) (lf 140202833862863) (lf 139105067180253)) (node (node (lf 106113677910169) (lf 9371954879332323426328) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943860034904130) (lf 17180917840) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 128108474179749) (lf 3260675)) (node (node (lf 15704998062) (lf 9371954905720602493000) (lf 15704998062) (lf 15704998062)) (node (lf 6241755149) (lf 8707655914397899292686) (lf 6241755149) (lf 6241755149)) (lf 7315742821) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 13154803780) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 882786896194338836) (lf 13893165199) (lf 13893165199)) (lf 8523735087)) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023591) (lf 81373390077966) (lf 2023591) (lf 2023591)) (node (lf 66526963769369) (lf 990888681219489840) (lf 66526963769369) (lf 66526963769369)) (lf 16443547829)) (node (node (lf 14832377997) (lf 1008923977362178134) (lf 14832377997) (lf 14832377997)) (node (lf 12953575611) (lf 127554355527716) (lf 12953575611) (lf 12953575611)) (lf 70925010329633) (lf 115457138711701987074490430)) (node (node (lf 88255274414894044227608610) (lf 1135006070465789996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486430125394151096454) (lf 6936615359831718608908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9076870068535266394278) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 4362477613) (lf 1112519959240359948) (lf 4362477613) (lf 4362477613)) (node (lf 51133264076883) (lf 738678305187987488) (lf 51133264076883) (lf 51133264076883)) (lf 7449944145)) (node (node (lf 5838675991) (lf 1008913530592428078) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 84672327663636) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 8707908145663846449220) (lf 14698569883) (lf 14698569883)) (lf 141303956185273)) (node (node (lf 52231030431759) (lf 1135033563021803622) (lf 52231030431759) (lf 52231030431759)) (node (lf 96718788228421268019740704) (lf 120958896275516) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 140752589668572) (lf 70927023808577)) (node (node (lf 1368103) (lf 1144050653250650156) (lf 1368103) (lf 1368103)) (node (lf 127556839325892) (lf 8707601870102859120652) (lf 127556839325892) (lf 127556839325892)) (lf 128108608659657) (lf 3424565))) (node (node (node (lf 106507) (lf 878300893584719896) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 1112497972765573188) (lf 1482931) (lf 1482931)) (node (lf 1098999269653364884) (lf 8191345248612301635616) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13577380159482652917808)) (node (node (lf 88520954929301) (lf 954870335869190202) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738222026797) (lf 96767358402586) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 1153043558988234832) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816731)) (node (node (lf 8191210140627843072142) (lf 7896107267041817853976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933595480224) (lf 120959567364166) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 59930162274341) (lf 141304224751841)) (node (node (lf 128104984289447) (lf 9371954901322555981888) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794243) (lf 990868890010189836) (lf 1794243) (lf 1794243)) (lf 7315742819) (lf 3195205))) (node (node (node (lf 3288457229) (lf 1026927928028200990) (lf 3288457229) (lf 3288457229)) (node (lf 9002839869819446395028) (lf 81373255860236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 1044925280483409956) (lf 48934106603593) (lf 48934106603593)) (lf 8121131109)) (node (node (lf 120409073901723) (lf 954873085252239432) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 108862389141536) (lf 16980091067) (lf 16980091067)) (lf 9371954918371161194702) (lf 141304224719037)) (node (node (lf 15101075617) (lf 1008893184392396830) (lf 15101075617) (lf 15101075617)) (node (lf 112713432342661) (lf 15838576728) (lf 112713432342661) (lf 112713432342661)) (lf 134705543946405) (lf 3195149)) (node (node (lf 26941055082509) (lf 9150593984532266614870) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 8191246159524894654478) (lf 13758931085) (lf 13758931085)) (lf 7315693613) (lf 3211609)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 974928) (lf 11745419407) (lf 11745419407)) (node (lf 663631) (lf 1071938082557263892) (lf 663631) (lf 663631)) (lf 140203773255855)) (node (node (lf 10182981044251920580612) (lf 107215269134380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825639465) (lf 96766553096206) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 8707746011679214305340) (lf 6376104027) (lf 6376104027)) (lf 974951)) (node (node (lf 14832607381) (lf 1144031966183538774) (lf 14832607381) (lf 14832607381)) (node (lf 12819325103) (lf 107763951239216) (lf 12819325103) (lf 12819325103)) (lf 70925010313297) (lf 141304358756543)) (node (node (lf 88255274414894044227608580) (lf 900825483422728236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 48933166964805) (lf 8707502790911056789516) (lf 48933166964805) (lf 48933166964805)) (lf 7047274597) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 401449) (lf 1071955127537877012) (lf 401449) (lf 401449)) (node (lf 48933972254741) (lf 882793493800976416) (lf 48933972254741) (lf 48933972254741)) (lf 7449747505)) (node (node (lf 14429659287) (lf 878304193998700596) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 103364025614356) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726983244) (lf 1153030364848586822) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1121531563521933496)) (node (node (lf 88521357582479) (lf 1144052856904466556) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 140750105870396) (lf 141300197744801) (lf 141300197744801)) (lf 140752589652128) (lf 8658067577)) (node (node (lf 11745435815) (lf 9297996781644673400884) (lf 11745435815) (lf 11745435815)) (node (lf 745549) (lf 7231970430594467725324) (lf 745549) (lf 745549)) (lf 128108608430249) (lf 3473719))) (node (node (node (lf 9887797121270128132100) (lf 963877532842246168) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1112516664463523908) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7231916400593078714404) (lf 1761367) (lf 1761367)) (lf 2056437)) (node (node (lf 101165338640532) (lf 1116999922454822970) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570860077) (lf 10335420442) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 1071986461069115472) (lf 69825498701855) (lf 69825498701855)) (lf 2072701)) (node (node (lf 6509830175) (lf 7896161310237346398232) (lf 6509830175) (lf 6509830175)) (node (lf 565315) (lf 130855172161606) (lf 565315) (lf 565315)) (lf 128108474425509) (lf 1157564759124410592)) (node (node (lf 128105521225897) (lf 8265096218100487585864) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436448837) (lf 720654011073822734) (lf 5436448837) (lf 5436448837)) (lf 16846266603) (lf 3342661))) (node (node (node (lf 5436219407) (lf 1144021518340046878) (lf 5436219407) (lf 5436219407)) (node (lf 516135) (lf 96766418878476) (lf 516135) (lf 516135)) (node (lf 66526963769431) (lf 8707709976285125509168) (lf 66526963769431) (lf 66526963769431)) (lf 8389566517)) (node (node (lf 12684894363) (lf 1035937878545055816) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 122056528871456) (lf 16980091061) (lf 16980091061)) (lf 9371954918370892693662) (lf 139104664527069)) (node (node (lf 11208532131) (lf 810740295393443880) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 127558113624156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074083391570215076) (lf 3326221)) (node (node (lf 59926672416781) (lf 9372081019704308629600) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 1062927584633421838) (lf 5436465223) (lf 5436465223)) (lf 1135037413930598604) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 16577839214) (lf 131404458745999) (lf 131404458745999)) (node (lf 794705) (lf 8707854076080038838292) (lf 794705) (lf 794705)) (lf 1144045712696787118)) (node (node (lf 10268876947) (lf 123158389325868) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 9530114062) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 990899676335702084) (lf 6376087579) (lf 6376087579)) (lf 2023655)) (node (node (lf 990895282853200012) (lf 1135030264486920288) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325167) (lf 120958090969136) (lf 17114325167) (lf 17114325167)) (lf 53332287299617) (lf 9445881521099733975230)) (node (node (lf 125905424130181) (lf 963880277192015916) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745223) (lf 7305631306099873546252) (lf 57730333745223) (lf 57730333745223)) (lf 66527500754985) (lf 3375401))) (node (node (node (lf 882795696851353733) (lf 3359103) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 105564995961000) (lf 135800424103968) (lf 105564995961000) (lf 105564995961000)) (node (lf 121510330785941) (lf 87966836457504) (lf 121510330785941) (lf 121510330785941)) (lf 8657936465)) (node (node (lf 14429642887) (lf 963877534721294388) (lf 14429642887) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 9932832788) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492372788973043788) (lf 122052099637328) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 8389615675)) (node (node (lf 87421577519247) (lf 954846689523761176) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197728417) (lf 120959433146436) (lf 141300197728417) (lf 141300197728417)) (lf 15504007331) (lf 8658034753)) (node (node (lf 8486285992611741450374) (lf 9298167918430513791028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385855844362) (lf 891789697402585100) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 136904835670185) (lf 3178813))) (node (node (node (lf 3154370575) (lf 1135014318682636312) (lf 3154370575) (lf 3154370575)) (node (lf 93091568007182266614972436) (lf 120958292295760) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631495) (lf 8707655926492527198244) (lf 122609976631495) (lf 122609976631495)) (lf 2056419)) (node (node (lf 10404224882845061103626) (lf 954870336271843392) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 68723570810925) (lf 127553684439066) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 1153043558988234840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 68726792364093)) (node (node (lf 6510092321) (lf 8265105198911463276568) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 14898937936) (lf 1728707) (lf 1728707)) (lf 130307766132933) (lf 1157564758855778496)) (node (node (lf 1044936280432255142) (lf 9150548940839411433544) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241755205) (lf 738668409583337486) (lf 6241755205) (lf 6241755205)) (lf 1958123) (lf 3260743))) (node (node (node (lf 5436219425) (lf 878304193193394216) (lf 5436219425) (lf 5436219425)) (node (lf 1515687) (lf 9395896332) (lf 1515687) (lf 1515687)) (node (lf 66526426882073) (lf 891809488611885104) (lf 66526426882073) (lf 66526426882073)) (lf 16980582645)) (node (node (lf 14832328853) (lf 963886881576763476) (lf 14832328853) (lf 14832328853)) (node (lf 4362592303) (lf 140748226822176) (lf 4362592303) (lf 4362592303)) (lf 53332690051153) (lf 9445872513900345000124)) (node (node (lf 1859747) (lf 7822320299542938452008) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 129757271130206) (lf 56630687899719) (lf 56630687899719)) (lf 108203214782563847118798886) (lf 3227925)) (node (node (lf 59927477723149) (lf 9396215820) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 8707908115977032499214) (lf 6375989319) (lf 6375989319)) (lf 1135037413930598604) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p24799 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c678458f8d3e163a1c6c35d071915061b0854086e70d6c1b9437b86b60dea1bcc35b06f10dde1ad83769a07103468144638d42118a235c6a108d51196350846488d31a84234456f86b615ba10ec4150439361e1ad8d8692f316ec4bc4df5841204cc03483cd12f5206e024840f1a0d200640d88009afb013c0418d7d00ad37ce0e981a68adf00f41f584430ade0dea6f8c40d07a933362528ccc9bdf11641df83830fc620ec3ed4ded841a0a426f5c5550ac619a26f4c3eb1bcf0d6c1d983769bcb08240bc81e312f60f342f182c900d1362620984a10a5236226cac4151b29378e19982130489378600c81e29bbf01c45964ddd8bbe36be10581e4835b1b7c25e41a5835a00540d2421d808e08740334ccd894619a265accb507fe1004666475d8eba36bc3af478f90761e3a6edc21b1b8137662e485c70a76164a6ebc3ad0b891dbe41d876e9bab0d7c1ea4dd386b600f41bb4cfd84a233f2396c8e311da1cb447447f78fee206c3e94dd18d9e1c7a6e7c2190521373605581208593094418c82c89b97146c25e4dc984a20b226e3c21b0bbe07926e2c17903d1119e35084669b87108c3344823904619526e0c5df0c3d36fe00c81a69b67086c2ef8db29017086c034479990161e623dfcd010f7d36e66dc86689b7b01e45e54dbb8a2a12e26dbc3eb06b636dc26740d9816a03626dbc443087a36da3bfc8290efd1e363c688390f9936e61b085e107a936de6da83d49af71a846bd4db58bba176c3344db383d600640354db19b1e0a4435787609a9f06a41318290996b32ec65a8405196532ee1fd83f919751fae6a787ea9b2714ac6c94daf8cfe1c0a6d6c3610cd136ae2ef83d49b530ac41a44da78a0212f23bbc7c30eed369600c80669b47086c03347f390761fca6d0cd1b0979367e25084f49b3b086c6cdc5df12f536662ef81ea9b2f1a8434e84ee9b2b0854033479390361e4a6c9c71309e91b9637286ef0cd136460bc81a69b1f0cdc1a282909897312c288851f189d312e66d8519189536362888b6a9b1716141d4838e9b1304ec278451d8a3a3624282851119c1362628e8ccb09fa333a28ec5070a3a144c6634d8780760fac22283749a2b0fc468a4ce5826e04e414848198366339227bc803103113ce27b83cb09e5361605d84648f671a7418d87b28e3f1a7438f40a5849e0294155826c8fd31fa41df46b58d361ad222ac69b08a9342634d8d089b070ae4684483f908220fa6c0c69b056e1aca6bfc49f025a03823e7c83b0f9d35f607085bf9a021db222ac5bf08a935ee21184669af31ddc3e187d68f5f20c43d74d77812609726bac071153535ce0dc859081a70a2c0694d718aa619a26b7cd4704b9352e34d82b71a9535b634d85bb0d6535ae34d8d4a9ab31a4c14d8d589acb0c7c30e47ed8d2619c422d86ad1aca1fb212ec24904b935a634e86c50e35359e12782f3054e1a2c1364d65908220aa6afc2a30d26357a3d2c8210f49358e3e3882f906220ba6b0c6870dfd1eae02f87aa84e3093c1384d5f83921ab46aec7a5104220ca6adc24f054e09b26acc6ad04b6351e3d6882c829b01ec6a3414982920a2c0a647c98d161bfa3b4c7690f91355e0388abc9aab02440644d538d361a046a6827f0d65354634d8685055a1aca6a7c83d0f0d1e1669b87849a9b14ec2c847ad907a1eb23d9c6d10e3d1dae3b587b304f11e8e41887a29027210440947898f1220c43e34d4b8cfe1aca40fc821103d352636286689a8f01c454946638d3a0c7c38f87210cc6351610782909a872c6c6a0cb19072a2c5a69fcb09072a2c1269ec2510d3a1b44334426b849e09aa137c24f04dd1afe35f82bd84960af269dc07114ed34e653f806f163534de42087ec9a6b1b1438e4d33969634c60388a9c9a0b29fc53d839514f925f62ec897b82f207924a1c943090624fa0dfc177037d1e063e9870590361e02228c42308a109a612782688e031c1432b870092f31a6c34086b68af31a24381457392fa25e4241897a86a70cbc13c8d050f890d3e34f81bb0a7e163a06dc5730cb215e206ac0db050203521a1c35304fa0d3a0b3c74d062a1c7a06cc2b102ce036219ac343066a0a42697c3f51a5b00d402c4817902e1f4641487d09a570abc0ef87ef85120d2a35cc2b30d711ed63e7883b0fdd1eae10182790f5620c43da438f86ba0e3a694c69b08a9349e01b83ef00b1115615b86b8889b113432d845483c3195c330844a83b7076c13f81e08d6f0adc35b495b9a4e256c4b0846d12c5349e4ab895f08e225624abc4770906255a692c1bd0a76163a691c6810d613486105861c9a3f0a9c1a64d1d8ee6346e40d87f69a330d5c1f0854f00620daa68bc6870cd134562ec83d49a27174c1ea4d1180620d5c1b581951a1f1f543cec8030f39343625486689a1712b41ea4d098cfe1ad2683c20900cd1f6641c87d89a0b21043d94d03804200642c2838e81470c8436280a28ef320e43bc4d0190721e323cdc77110521e6a404c80b1011116e210845a81471a7427487470e3d027e04f80a3004533fe208862099fb0c6c36882c899f719e42f78cee99f30ad467bc0b701ad05661808159065d33d634e861519e706f42c94cf18372163a677c5970a721542676c2950492062c16c825a99d7075c0e7829099d3012c1c84ce7852a0b341964ce58a7215fa353c6930d4d) (q (ReplayFast.packedGroup 6 0x322164c0e905913be62e985fc9def1b1438f4da7892e369a6fac4a108220f526f9c03d02f2159c6f94de9807a37a267fc71319fd37966fa8de49deb1b2c0f44ef382f20f4c25384a512f607a41038dc89de32bac03a8a989ddf0c843914eed8b963bae36b85fc8f431e943d84551838a1e842a84ee989423b523f2c3d30bf51e863f287a0866b011419a4dff889237fa1dfc3bf1a3612da773c69b0b8539de30085fb0d8e39da772c55f1c713b8e209813b00c93b8601e856706f53b7e2678edd8bae1754221843d0cd13b6e1a382469db310ac7554ed78de2133a6f4c56d1bd139962e98215082a087473285fa9dab104c2784ed3893a1dea719c0831c653b4609d8ce69d9f01c453c4ecd8bbe342a735c5df1cd53b2e3658dc89a1f343c0c84ec980663b1e1fa80589d8b37b40a2c14500c93b0e104805900ce0f1c760c01903c93afe29d86689d7b12ac2f183d49d7712ac2548eaa9d73104c0324eb78062153c1b64eb590861c2a759c3df087239343fb8e2e9d630a6c3544eaf8b1e0e42756c3e106d13a6e0418e9a86371b4418d871c9c9b00bc7264eab8ab215a43344481890211b41c14dbb886236ea754c5811ba91ed605e846889270da43da84929c17127474d85031a02382a753c4050ecd37b60328ded00cd3a2e21b8e8b0f020da2752ce7b00ad3a8e3c187f8887f10fc73c4dcf842e373a750c145028e0a426f6c31d1bd93a7e21484669c5f140c717408b81163a7622f842a8337066c0114e9b82523a6624f80e09d2f0d3c1c84e95808a3a4e02382909b0b10046c24e918ed61e7c0e44e8586ba3a12745c4371d153a3e02682909d1b020c04b4e8b818a025a744c5d31a153a1e0bf8540907b103441e4e858ba637c2741c77f0f21398e3428e629d0304b44124e7f8d960b2273ec4010afa0e0273dcd7906d539e62eb8e778baa19a273ac3f10bf539ce04188189ce31bc42fe4e6f88b20e0a736cccd0cd2175c1ea4e6b843607aa734c35b07da0f52733c58f0cca1192732cd250c39374e1f68dd29aff174c2068d7e9cc70ab435a4dd38ada374a730c4570705397e2ec81e49cbb12bc3344e5b99ce085410e8139026e339467583410489396610d897c9caf20543f285509bab0fc42fb86e78dee1b9c6668dd50cd138262ec8e089c9b0f7c7264e55881e019a729c43706d1393e1cc8e4e9b4710546d14e5187e21bc42fb4e4f8a960daa726c43906d1392e154869104d9392601e856d06f5391e18d86d10e4535c62ae8d709c8b14ec2c74e4387820f342fd4e4180ca01141484e3f8dae12fa71ecdc90d9617f23c9c793077d38ee2a185fa9c73174c2fd4e378102039271ac20912f938ce24f87e90f2e0382718c49d01c938be24b84b89c1b125c7064e2b9c560daa716c7d90f9938ae3e68e298fb20e12713c5610bf5389633482c70241388e18b8dc89c43137440087de9c3f03ac25784b103d205fc3344e1d87da15a42ff868906f5386e34486fe9c3312842058d149c130fb42af85fa884b1094047482190421c4c7044e178da60b2270ac08301c1384e2c2838a9c231f3424e87669c1f10544054e0d89fa12e2685c4111a151d960f281e702ea0aec3b2879101c9382e3f884b89c130f4c30c4e07841609122abc17b0aad381633084669c0710c41b44e01893a038a6ffc4410cd11ef63de88489bfb009c02b4dfb80760dea6fcc01503c937de25688209bb710e41b64db38af60e1a006cd01093a038400687669b2712746c5c08301c936162be83849b070fac01d844506f535fe2c2861c9afb127c4124d59819e034414845578aae16042a04ce7842a10540344cbb879a079265ac40f009201aa4abc01903d521062ef81e6907b16141c7483b80921f2a41cc40f00920192418c1d3048d20a615d8827882a36ca412c0271af9208e3398d588fdb11c43f648218822364a40cc0531afd204634b88188e1b123c4ab457f8d2e15fa1b4c35706d10db61ab836c86cf0d5c1b3436b86ae0daa15fc24b057d116e34c845a8d571a4c35546a98d261aa2356c6930d59117634c845c8d2b1a54386470f8d2a1c3a385c6950e150e1e1ac838681bf014c06f40e580a60392071c05301c50e061ac8380870b0d641c240e180a6038212dc24904b5097e124825e80c30144030438386b20e0a407c2fd19cd015e02780568fc31f8465a4803882a376a3f0c3f719751f2e2068d8a810b1f2c04247bd8f961ef23d3c7cb0f4d1e2e3e5878a8f8720c43f047978f861e5a3c1c7c30f051dee41d877a8ff7208440847e7907a208a3f2c83d101d1ee641e87b88f5321043d447c190061f023b2c8290ec91f7641487dc8ecf20e43b3476390721d8a3f1c8390ff5195641386548fc3209432a43bf8fce0efa3dbc7e5077d1dee3f183be8ecf1f841df42798f6e09e2042c77b0109003e3b3800e8ecb1d9400747638ec6003a6b9c69b1b0535b634f8d729aa710a46c24d358d3a34d26a6c2b71ad916b62d68d529a4b1a7c6a641678d3a059a691c69b1a451ae634d86b88d6f1a6c35b4cf38d3e34921c8c35d07210e2e1ae838a99d30d74674471b8d3a1c6a391c69d0e451c7634e871c88570d7c21546b38d361aca358c69b0d610dd61ad83748e431a74390408f84aa023a136c24f04d9164634f859099db1a7c67945938d3e164a2c6c69f0b1919ee33d8cec99e3) (ReplayFast.packedGroup 6 0x351e14d8d46827b14ac09e466d8e6e19b2201c4031e5527a61ce89e89e030e5c789494f83ee253a77ec2a71e01393e3388efc849b00c47274085849a02126edc02f1bb5208e1248822819b11b40664fab85363eaa79bc4031e6d3e6e1848f9a9ec719cc7b1495f881a257a75bc3e11d6d0bde17682f69e0b0a6c7824139882a04e27eec3e71bf937de09a8df6902316644084f8d85e23e327d4c2f31f513f6e2ec8dc49e531d3c6b94e8787de3ca22f0c5e11d0d029634580a49fb302dc6bd45578bb6155a6a9c6a11aa535363408d4c9faf0f342fe4f8987e23e2264cc4a7193138661ae8e189fab0c441104fd38bb217f27e8c49709b93f3e21883971eb53f3634785709f97082c1214f69841637e26b2cd650c31299629d85b119e128d601c8f6894632994518807114690b06160820703c53f262ec82c103cd3f1e0148fc583fa015a7e1ce15086e1e443e88f5a9f8310dc75b4fbf85721ad27dec49d1b770f7c6dd4fbb886a12e27dcc40b07a93ede2188e0c9f6b010430b4f5f99d6091a73ac5d91ce936b61af8dac8d631a0c3584d218bbe3482753c359092e0ffc3b34de78076379a724c55f06ed385e1f68e4881df03bc70b4d0f9a1e0daa3dec42308c5188624b8ea6857b0c2436182bd0f7a1c2a30dc621079a186a6a3cfab1a8e3ac2737c4ff1e7e1fc47af461787fe39ba309c6130c2e0f526cdc20b1b35033626a80cc9f6719bc2d28fb185461aa27d7c6030e1519b633685a90d513eb60d881c49f5719cc12d4fa9854e3e9e345826a9f4b1d441598d089f47123c355c6730d553e8630787330d863c2a7cfc31f0e411a5635e86949f3b1f143c4c83f0e15039600580e4818f1e24063479b8f3606527cdc6c30d293e6634884509f2f0aa4347819d04dd3e56189834c9f27020c04d4f91855a09b27c7c2ad0d0a09aa7c6c6910152356a7c5c6f30bf93e2637d85fc9f0f0fa402b4f858fa21eda7c1c07115413e061ae835f17c104f638b813d09e9325e64b81f317793dfe02480229c6f0aec71b4f7d824a01a27bdc42301553ce61ec8f389ef3010c6c24f7787a2008a7bac2151ca93dce0fc80569b7f00446df4f7180320d3c1c74f6f8a7616327b6c0c109f605ca7b5c49d024e038a7b4c26703453d9e024883c9ecb15ac2ad866882cb059441c47e5878a1f927b1c29b04bd3b0e03a8aa89bf30b0c0f34cbb841237e402c8011002a32ec0334df984120f041e38df91d8538f60f281e9040e38f27b0c5031ebf125c7aec3e503593d6e1f1802b06d13d660bc82c303d13d5e2ac8569199a133a7aac7f10fea34043e880e100060da27a9c3690fee12da7a8c06502e601140238d8e9e9f02f42324f4d8ac217e27a5c13310710236256845f011a10aa7a4c689089d3d1e09d88389e8b1fd41b3c7d106cd3d0e37985f89df70ce40e882469daf12842938ed688b7128468a427585323bea066c0b308b5031e0668275018d1aae14d86aa9d1f012c7474f29806e0dea784c1c51c2735743564df182f206aa21dc421087534e618a8be299570c4c0a5828106992fae5f58b6307422d125f5ccc117d632aa64cc35d1be1322e024840f07192ffe2068e1297d70e845b74be385620d325f0c0b708cd034e15880d306992f766a3825e976b0fac1bd499b807202ac00e81a8932b100c794499187d60dca274c4e906421c822a4c54917ba2f842a38be28a9315242a5854f17fd15265f6854917d516fe041802701ca16fc02b498f89222ed24c1c9831336263c16689949307260c4c882d51309260e16882db130531de05987ec904b2af45b1882515ad318e64c8b3a98bf33f40f44bf797ee088c53f80771e1131561f0854707460daa5fbc22300de3c225f3cd7900ad2e5e2a98ccc93df02ec01149e59e12277e69d8d3892c7094c0bf8ccc92c33b04033495f8b120e424aac955176a2e5c03b8bc892ab2554645807117cd255603e806f17ed253e0ff81fd18a912462488c7703f2317a248c1f303de318a23fc1ed175d11f654d8077162d11ee23d847d08fe254423b895488ff11fc23c89e488fb11ec4ee894f091e277a23dc47b08fa257c245896088fb124424689ee88f711d423d847d12c520961f4882480c3010c20180609a7701dc69d4c99874e326278ac02f1e292ea60fb81f103ea2ea2758c6731d612076417881c9e830f4c1e589ed8d3e1a7430c49eb80960e3a4f4c39b16d9256e4ad89e9073e2d6a4f4cb4b12b70e741d38b4c8e1b256c38689e908f211cc4f649e993d612144f7470d89121c3423f89e899330e8c1ce8c989e7f17341fd87669e7b1c4c30f4f3b893a038279cc49707f21dea79bc04307090b2636582c89e6b346c2604f338e12137a798c7e30f990ad615a81dc9e5f0824796c33b04853cae22c8f2980860e0a793cd9301360b5425f4f258dbe12fa791c49d1c293c862ec81e89e3f10d47064f1d8fee12fa78dc7970ff13c663b680569e2f0da43fb84b89e2b0f5c1b446018cae1ad22fcc5f9078e1802789c39516b53c460de858e9e1f1b14786c4e302cd1b2636386c907a93c2e185870a9e1329b454b807d153d087e0088019035504e610f813900d13c1e1ad83eb07a93c1633986ac9e070c3c6e44f0182de0bc41a64e558092395277fc6bd0e150bde34586cb1b9209f418b897d04d5029617b80a49dfb120c3554efb8126))) (q (ReplayFast.packedGroup 6 0x2c6a641c50d07261f3c63fd03f009220f47fb450d98fe1f3c286908301ea2b5a63fc50d2106014c3e7810f210e0f84658883918fe383c83f849d2102043459686df0c56330c63884311e3a346263fc50d210632c441c908707c2043c02987cf06ae04345968d9d1eaa320c6428c8d18fe10c424e86df20d21fc425f4f559b3a1f3c2869083021a2cb46588839210e043c1b181f51eaa18ac6618107075a10c4226899c9eab07d441c8363197a041c1d6844d182a10dc4ce4cb1a10e0f842869083021e1f3c092813b20f632c47c2907f093a043459686df20fa10c47aa84bea0fb18ac6614cb1a0f6143409d8125210e0f84841810f0f9e41f4658849d0862043459686df1e3a34645844cb1998e31b468c87cd0fb2086c6d18e550082185c658507d821e32f480a8107182541ee6ce87cf0a1a420c09d8125210e043c83d9015020e41f2843c7cf16c542162028ff89ca700bc72950838f9e29fa840c3e106ae31646468c7f1a3241a43e6507f999218ac6424f8587c20d5c6438c59191a10147c2507d981618ac60b507b80a60f841ab8cc71992127c2e684050fd21e5c70a8107182941e6209813b00d5185630a85c28f9f1f3c1d08b1d06c6190c5f5507797163c6c7914f8580a6127c2e68f84a0eb39343fb8b8aa097049441c4b8b893a278621c84b88f9f143482587cf13c2410432189e18f9e2e2431b8b248f9f1f3c5928139043a10545068a0b19ca0a0458e836301ea043c58f8da30032012458c83ad043604347f78d99162a2c842348dc90dbe116436589e08f9f190c3e7482184363fba3e7cb6f01ea043c5708b79093a20845bf87cf0082012483a8b550fb6185a3e7c82116fe0fe45b7810f16f2144420a836300ca04943e787fd1fa2115c836845916a920860878b7901ea2b8424e813b1e8e3b8c5aa804107ee41d43ed83850af6192c4108b8aa0eb2dbc5bc84310a220f5c3f984b889e71a8434e84f28f9f1f3c7269073820e2b12838c3a11501412e8258a769f0b3e1468c504b8c862a22821c7491a6930f6188834a8a1b30f4286904b2085205e1f0836b102e17ca837c5af072141a62e684010ecd417e21b8e8ca0972d8c58d9035082a2d6c578836320962d7c6ce8b091a321f343e98d011a36417c5ae84971b75417e2ef8b5b16be0fcc82f84a7193236ac5a583ad06be116423188f0a0bf04547fd504b96b60f846ce8b091a321f4c68d904b15ae3a2c55e81151f7a2d7281bcb5f15ae40dc7fd50438a1a29fa7b0c3150e41143661e905f20d2410c2869040900731742188c5a8a1b40cc8348ae920860f5c58c8d9d160234643e98d1b10062c842868f61163e045455a8b1d092711642494f619d663d8455a81131629200e31f880316513cd679a87d2a0db0e341c88585076941ae1da838e933710b44cd506980fe190c57d4961843610544b0505980a64162833c4ff15ed41961f98d2ca0c716141c84e578082019a2bfc5391cae15fa82fd05f14ed41861e68066a0bf01fc539505d882a1a7434f821b0bbe188a82dc1431071124e06284929d17020c7454f3b8006340479d5059893a3cfa82bc125202938ce0298e329a1f153c68750559aba1aa2829c24f04a606a2249c02f086e124a828c1791469021e01180871b9d03b605c80eca09f18ec3148c94a09b18dc3248ce298971434625501b881e406a401c7131005412e10d84152093050c0345047a06640d2822c49d0971410e57d807f164941063148b26a05701fc5034c3da05630f481fcf01169540f63838802a077002c04d503780a6127c3c9502d82f240b2640c07f163130f61ca83a12056320403f8c3ca05b0b0c0f1502ba05640b45b19037163540e627b85f2a06f0e4c7b390358c562d9226ec129093e1372717c4391c5d3fe60298ff8a05b0e8458e83a100fe2bca815d02d16c240ac31e8b1aa067086c72a502d874640b2076c31901da052a817d02f20632d841cc8b4aa05f0e8c1ca8b52a05b40b403f8b2299330fcc64c502d95e20e8c57c502b96c60e8c5c15029957a10dc5ad41a1842201a41898242833706840cd5027834a359c123502583a2098c0d24fe982463fa408f50239a3a015a0a2c0450289408624e84bca03f0f141e985fca03b012441c81371bd9406e34f86a100920e4280cc4371af3015c6bc8368a02f127424b8adca02b39343c68f22a0270fec1fb8b56a0230d040eb8246a01f0fdc1fc8b50a01b1bec2fc500b95622bd4804ce4d1af23f72803caff0a2e2bd2802cafd0c662bfa801c5d90bf540061ca8aee98a713fc28b8c529fff1a7c1c84e6d87e239b27fec3f10bee0f4c2674fd787823f5a7fdcabd15ae3a6c5af4ff9893e1d9a7fbcb5b074a2d827fac49d092e30a2071c49f0252038a7f9c5d90412079a670c5d9041237e23d4c50d0a423382101c79f0f52080a7f8c4130286019272ec4b11cb9388e0f48e2303c90bde0d582f70bfd099e01c82671be13fbe209813b00d13fb600b802103453fae209806a9fd30224078426b8d1e09aa720c6570cbe15d2672cce51c813b9e34f8ee69fcf04fc6754fe5854e3e527f1c24104860abc0ee4fe185d207a27efc6870ae93c5621b8f149f8302d46f64fb784ce0692687c0311a1d387e1e98e1e9d1700bc745400d80a60032740c49f1d013cfe1ed8f3e904310444104f2b87c23f02789c3df1f6d) (q (ReplayFast.packedGroup 6 0x2d7c01583e3009e0d5c02b876d1f0a3a9c56b80ff16b903b61c280df00560f8c7568f7b070a06fc06f8c7f1612074c1758a151432425c01c897b02f2078c6c8905103460f442f183191b9203b40cd8263027e3a4a175d09708263dec0348f7b070a425c06f8c7f1612074c01583e3028e050c02b87710fa20dac2a1897b02f2078c0d285e305d637227bdc209212d31fe01583e318fd037e1c2909703fa07fc584820902f2078c15d81d31ef60824596902d15ae020c4bd83cd1efa00ac1f180df0f221f441b5854320c1267e2938ee8870b01ec84b90a3037e2bbc85383f71b3610540df8ae71a321f346ca87d90082267c1c250a7837e42963148afca0c308244bd8dbf20c1428e40d9096a1431d3c731509b867a090a84bd09b212d427e03d8afea13b01c4556509b837e053284bc1bf1c0f2a7c637c06d15e1268e0388a94837f06fc8428c6f1346381c84b8b8ca13318943148b609c0f31bc7039097868e090a703c9a30c522d9a637c209037d268e4d1863f1c0e3fda4d1ce070c7e425c84881bf042a39546cd8363075e17941b180db18de268a84bc63f03fe2cb419d81bf212b08241214f0985463c2240bc54f102d424e5b283a116e140fe780903f07422d3282ecb5f07422daa703c1bf2122365400c821520ba381c72d50918c4e18fc5b2508d84123fba38ac7151bc942166ca89eb8032377238ac33b047b082411e46618b0a2ffc4f586191aca1194330871e837f421438a8ff7037d1c560df8715210a354c81f4715a10a2d9484287152107189c5b34f838fa61c1404e4c0180e22a9a2f0c3a11f0515262c185e0837f06fc60085491b3601c43128b64837f06fc6f18c009c2338447264205839a081411e501989121ab2600c5490e2a40643128d9b0c72300280cc1bf154d152638a854900e240645b350298d3a186a80cc639037e15246f1c07116c1351624b84b68a9306fc01583e30bca0d8c2a4836b0fae1ddc841805697cf00ac1f1901893371f6424041bf837e07f44cd8be71a6701c45844be79336420c0df499b837e07fc0e9899b00e2422c596499b953e1c545568d9b210d1b6e01c8d90837f1c540df908d00e22d9c5ad8b091a32189c3e68b650fb2354c69984031e6e2d7c2bd84111a4106fe0df908d00e240a20dfc715210a1b6c5ad8b67037e2d2c41e90808db742348428d4503a61c54015908b165a2d9c36d8be70af6422440b85430b92398c6f18d33133638b479b508da10a2a7a6a2c71506c60eb48429029211a2d9c0dfca19142a06fc6a2502980560f8c756d0291d5942361b183ad03a6422c5968b670db62f9c6f1c5851a8b189c5b24be783a600ac1f1908917cd06fe06780d103a6378c2c28d451ab23a3c0df4be7902e150c2e18e6317ce266a845c33b048d42160389084a10f18cc55550858e2a18fc5564fc58d361a743af47158e2a42148438ff700560f8c637836b0fae1ddc7e28b08a10f421438a8b61210e0e945ad50878e2a42148438b61211a422c0ff8b2d0a8e00ac1f1836b0f9a013c1ab8d9b16ca17342048767211f127407b8ad6a11b42340ff8b2d02222d72846cb612117151c752c02b07c63a92844c5cd1b362d926a2cde31a89421e54f908580e2411c83e508383fa2a5283ec629155541b621884391825343e22c8fd08e2b372c687871503fa2c2238acb0900560f8c5f38eb716121c545ae810b20511c5601583e317ce39ec75b404d881a161402689eb0e2a33aa823c3471f95381e1288d989a1f01c47e780711c0e07046e583e3152a07f4687862902ea37745554e07868e01c43148e0715553f3e1d08aa09f6b04f423082909d5b2f9c7564f7b965a414455e4e7b88622d6a41ec02b07c62f9c7e746af8aca1a2c0d2404d881a161441e85c713d6013435782910e2b084c38a861a9b970d1c4184d53881a1614690499f8af63482412c6d91b95143601584cf085a35e2234c469164a11a458e84690a1a267c41281fd160120962868469104a267c1d083e300562c0463fcbe71a31266e1f1802b06d63d6c2a1899a933f11a44128d9d208120962348b1a8f9f015c2a18e7a88d31f3c2348b62901716f41da4469a0fa1f3c2348b5b208e40fc5a58b091a3240d43e687d90436368c7f780410c2e2d7a234c7cf16b61f3c841850d03ee41f44058469133e012420a8824933f31fc20a83e316be2af45a58e530f9a1f647da882488d300e44059083082a41f43e78363142a286410e813919ca3564140826308d201248368d531ef61192234d0830a1a1f3c83e880b043a285450c8415027233941408b5f18fe07dc1b183ad169611a422c899e9017420c20a907d0276202a841c7cf16b614340fb907d0f9e420c842903f0092103c412508583ee0f8c01590191579420e3e78b650a1a41f43e7908307c600ac1ab8b5f210a03cc56b50858b9a07dc83f426784ce2cb2841c50d20fa1f3c7a381f707c600ac5a5805701e62b5c1f1804f06ae1db4834849d2103042c5ae507fa10a3c6283ec7cf1eaa143263fc39318fd3c9621c84971e4941ee07c8ad6904b3b8c0328b5f024a04cc412849f15ad3e161ff8ff89eab01e45784e0f8c5618f46694cb186c205ec0114c6f8a9e151c6374c83800e0e12303c60709b51fae3438576887701ec57440c981921fac21d47cf80fa14361b187cf0a1a320c5f58b650c56) (ReplayFast.packedGroup 6 0x25444a6499f9e02037a4a8cf0101be3f2c5b1494d820a046c6f98b3a8237046c85c811b020a3f2c81b494588263b123e7c4ad02863b5208dc11b020a01ec1ca80df0a3f38d457d411b823642e408d81051be629ea286c3b31ba5046e03d811a892718a43178b82823704145768df3210504164a2810506c6046c126ca190499046e286811b020a0d8c1be80d5075a0e541eb836314de2a0428f80c5092618cc21b8951150a2a344a6852708991436539811b80f60414841839501be2bec2868f970bb233847c4811a8a1b0e5406f8afb0c662bfc5038a090c06402c1f88df90a1a1bc4806833d1fae178c0d085bb0f9d0416082894596122b9c03d8a748deb04a474d849f2111041685b81050dea267c4a28e09210542ee2ec8e68933f251403d8123133e42e63178a86933f157c7a189538c662a3237ad0b7020a42e45378a73128a0fb41be860301aa2a041cd80c50dea1bec4cf8a87076615f44a98f6f0b1a17542ff46f594de29cc54080c5073603544a2837d0dea29e285cd0b7020a251403d83ed1bf2267c841c62f15f137e655883dd005242e45754da5858637e40f183cd1b4925164a290378c522a224a2c6290c4301ec57d4105a16e04145b1862112893a4e15d80f09bc3157c1b949458246338408d462196c6188455e8af106fa180c06a8b5b018a25144cf8b61076615f44a98f6f0b1a1754749499f8abe40324a2cabd16b603141be8b2d0deb096437a8e0907651bd61f6894504e215a434883728c430df41c983ed142a28644ad8b610abe0dcc221843d1cf213342fb410595e229fc55e8029009e10041ac85cd07d207f46fe876d0ee241a43bf84950c420fac37a839316b6031408283e903fa37f43b8877f0eda1f64200862716ce03145f3800701060e0c30b8ad708ae2d7c0a1899e8c432af453f83e903fa37f43b685cd009e2d74310849d16be2b5c2098143024608241618de100d51bd61f5804f07d20d6455e8af103fa37f43b69069092a1dc43bf85cd005210045ad80c521760416596903721061bd429384cf020a10b47468ad6a06f0d640829036a1770fa40fe8dfd0ee21dfc014825917ce0274005842d0f36150c4c850b796762bb4171c07b14f5093665d8b3b216e0b8c1264feb8252137a126cb63049a0ba61048ff3212e0064033824305d23f5a700c0e31c022d7c0928fea849b29fc1f18a15165a3dcc3b887d1049a2d847f3c209212e00647f3811e85c72cec85b8af116c629fc1718dc916590b8e1f181f91ee61dd43e083f11fe6176415d85fd0dae1bc4171832916cd42e60fc9097200605d42a1879a9fcf090c120806306263f9a830c3f104123fcc2ec8243061e09042fe81d720c142de59d8cbb06fa40fc06f8a7ea16b0a8c0e250b38dbe1302858c68b04e1137626e8e9aa15f104c22d50ad9fba347478f4f7380523dca855c259138142a6302838089bb1374402c7971009003600687f0a14f0f341e08e70a147224c0c488a097cf00b43ffc2590129065612c81948f3709643cd80568f1f116409484dd093e1ff43ff878f0fba2f9c07041458826051284bc2091cbd423e1b083c307a217f47ef85faa1131e3c3fe84dea0c33e24378834ca0a70f5c1ef8bc28a1b12841f883e30a4e14323e7c3e300561bc43ac87230cbe175c3e78dd48a1b1bc4286446589ca11923d4c5190f51331e28d8cc6a04f03c40904f9795d607e457341cd83a207341484e31857638c27b6c49d097d31be72687d31a361c1421c901501062e2c0928f6d012d0be663782f91bc531be17c8aa693cf1c244f34be7800e185a17ccc6f05f23e5c55e8be716b53e5e0388a8f17ce2a8272bc6f10a5a3ff217ccc7f18de0f8c8298e5700e201b47e58af11a6607e4596833b1b92091c5ae8e4d08721f343e98d011a36409c7cb906105f203dc15d8d9315ad418636b908f097d409e2fc8f430dae2d9c260851316b5395e54f8fcb1cae2a540fc8a989f97074c2b090271e99395e0a6833b048e3f2c5558633155a3d0c37985bb1f2e1d843ac8e5705f1414e6378d5718de2a3a828c07120a13bd677a8e22a0a301b4622502d891212144d54e7b987e20f46204dc18bf217ec71c8247048217547d28ced0b8531be6378dc1205a2d7473d8d7987c600ac6bc4ddf8cfe1bfa637cddf021601c4637502d80e2377a811c5f90df239da6efcddf15413f261f1802b20463f0636e8da697a704a45e94ddf9bbe3704549810b07c600ac55184311af12ff61fd8bfc9b8337046f18dc1154d3df60fc8b0e9b8331fc7be8dc103f231fc6998a951efb00e47bdc1d30ac23642799c6dd098131fe06f8d4f18fd081e1038fc89b8337040368ddf80f62a7a6e0cdc11bbe2a62749c6fb07e217fa6e0cdc11d253ab60388af09d2704245494e578a56391a6e4c5d91f113706038810915e1353e0388b6298ff037c5544bd58812127c0968f32842701ec109497b862a187a109c07117a9083e10782128faf1a7c34d85c68bc70cf41234547849e094c0d1421384260a421c2cfc100c90bae6758240833700e48298019008a353a09fc20b1b31037e0df802b07c6037c1c28af116c2151c1b587cd0fae1f643bb806d153e015c0fe8b091b36082440d897b16ca2d2c1e68e571b0903b61058dc081bf00ac1f1838501be3ab41c290971ef603b465a8b4b01be31fc584908905d6)))) (q (q (ReplayFast.packedGroup 6 0x190c8274c4b82a2312a3eec51918a5155680d8554874f34bc1d346558cfa19520eac3f50fb902260ea8088811712a404542e387ba0b8a700c3a11e2937e62ef8f688cdb0a8c3364ddb87be376a05dc0bb1d3d28f61e08a3c8ecb014c3b24de187b239ba6ebc6cd07a936ee0938d998a2a10c41ef849d1b763c5c79d87f09b0b0f642888fba99c304b424f85050db5135626a8b3099bf0d648344cdd88223cf2132c55304c90dae1b587f7097901361d4804c85d73654022821503420baa66dcd95009239925b6c41516d90cd66ca821d0669333e2ec805907aa005407781e898eb1f2c008842a98df18646b28dd098c30cac59b4b6d9b46177c10d801900360f5403480ef1b312cf636c86df166d2bfe0178c6e907b07cc41e4a1d8e0e136a4a7c2e703d112464a7849094131cfc50449d18e561ccc39489d094131cec4fc4a0784760abc61e4a0387be38ba308c611037a05ea4d2c53f0e39267e256835d1f71263676e8f0692a3016400a8e22929b12a425583d308221c4c77c85fb0c321bac75f47dd8de63be23b1c3e7204114fe1f88ed6837706ec29f8590810f05e404346db880e116471089948ccf0acc34087550d69195614c809304bd163e2c781f303de31822c7cc7503f2315a2b2cfd70c3d1096212856513961ccc4fa45658e621d0c4e944258e7e1cf439589ce81cf039c66e84ff1989039e280850b197902e628e8cdf197e145c66d40a18172039c050842489cf0d6c1f58df4863b019c18e806489c3139c27083d48ab30fc43788ef88aab103c80e4429885202ec047454d8d061ad2129c315061e1b520f1c25304a2078a2a3c071140515161288fda8a4f0124207838e8a3f0e0c50e449b83a615840d2425584a609541ae8f7e8933174c1f88df488570fb42af83a906ed10061f6855f0bed0f0681583c1140601d450343c1941632ec503807b13f90e9e333865d04a6093c01a8d27074e15c40d543a7806a0e9a0cac02d032904fe1298251027d0e9e0e98546873b1794333865d049e060412c81fb0a9e15dc4c6438384a60944790437187da0ea46f0436987423a2a174c215082a174c30e42e387ce0f8c64f42c987e239dc37b85f8858b1bec7a642658aba39b2126c1d30ac23d340d285c90dee3e420cdc19b07420e9c5a1419b967a0e8c5b64183841232d2078c01d01e2206c082417b8a7a163a08bcccb0a06333a082c07b14f903c600e881b1695022613285650349007665d800715e2420c0038a7315e20f745038a09020a0d641be801d01122bb457f8ec515ce2bec01481fd022e2bd407e8acb20b23c62058c51115e5022680080df05d22bea00ec00714e62bc41ee8a0714120414575801d15f6022401d83ed0abe360c1bd8af315ea10b422084490a2239e471385f715ce1b5c7b98d1d09810226003801d15f629cc57883dd06fa2bb4800802b01123e5c02b87710fa20dac2a182091fe6425c72185f900320b240354089800e147c00ec0070c522bc2003ccbb020a02c4003801d073601ec540401d87260df453f801d010b256c5b0401d807600745b183ed1c91007600e81fd010a2c2200ec5cd1b0e2d741f3804f06b200742a18567161200a402b87750eda13dc83485f3093a1b7c56b80fd165900762e68d8716ba0f9c027803b08020d641bb837916b60f042168515003a2cb457f8b090052015c3b680fd06d241a200ec3e7009e286436f83bf0982125c24e87f916be2b5c3bb81431ee62c240348ff103a60834108819a800f02c40038ed900f60072042c56703a61b6a00ec6291c122a22003c0b1020a0df43018a7f143228540428b6101122d743128b6312a20fb45848de71ede15642b4800703f22cb41048ff3212e338415d82c5003a006456b86691c0211043c887dd1cfa115c21583cb00cd001e53f802916ba0f9c2be810500ae1db468087d91b0a39f4003845701e22cb407e8ff31c622b5a078ca1514320b2c7f99097134a047c00e83711da902261be83b31b0d021653f80b1020a05ec5ae8df3161202147048b62810b00a41f3804f1426285c048840106b217340fe80570eea1db427b87c10fb241a475384950932126c24e8b5f15ae104c044814301fa03c459682bb0dbe08242f982e500d615342a28183008219543b18085070505ee50a8a1914fe02c408284451b060fac2a1855f0ace15542b18b5b16c62c24666817b022e2cb20bdc1fd07d217342008f730eea13dc31385f316ce1b5c26780ff09f6149c56b878f16bd02c6058817b073a25320bdc0b11db20932058c37d0162341403d837d016205de81f8b3a81630934171824d00f6267c126810502ee29d454180b114f2146401883d701fa29c424e8f1708622a02058c9fd14020b2c3148fe715110216058808482ef0df403d903703a600e43018561034e05ec0bb85931bad093653f824d1d362cea4cfc99f1bf23b6603d90b89bf3267c8308df8972f15745cb4df98c5201ec544499f94fe093459d899f1bf13b562b48e1f058e3b62762c3ed0076157c1bd844120452bfe0e985671f6d1e4e1f1905281c7127c3c980e2820b32ec082439d872a0e745a1424d849a2c224a6c37d20622cea1b4c49d15ad046e7c18368820b046c53f811b020a0df44a68aff167640c474dc0df1bf338d45b14dd387660dd257fcb6112a218945b1495186fa14324a6c11b020a) (q (ReplayFast.packedGroup 6 0x32fa06bc28704f6035a870c4a106b6110c21e8db89b0b12746c24f338a2e3cca3c7c5090f1d437e05484cea1bb15845434f1b9e36385286dcb7b1546365458f50d98c8a2ca27a9c3df1ea5435e85e8d250c3143561ef8f1d1bb5434e3a889eea0db41b45ae49d78a22275a4d7c4371829066e0cd8fd1167526ae4d789ad0e5626aa4d7c7310e7a26ba868c24713c9433e14485911ac9031e14f80c7065d0e2605b8388a19b17642fb50cb87522ffa864ca7501be2c4275fcc4901ea2f32185c30b04563afa863c29b0e35415636587029287250c242848f13511ede82a81ca86cf0d9c3db4f6f8b5e3dba80cc67120311e86188823b06a1089633b818504b61e8411250c58bde2cca861c41f15e133be1788d5a8843096c2108cee9f5b05b406a427588e602bc13a4465817a119218cc0e90632283a6d4c16b1b51358e150832f1ac61c6a112c2251f5943067478390a17f1a0c4f74e959d2a01aa85ec619037a187a85bc3ed0ada17ea6dccebd1b713a7e1f68e9ea15b06ec2c8836100453c1e2e986189b6b42a40cb438b8d421a7c1c54ccd837e2cca1b9c3eb094612946f5837308860f2c1e98ccd0b06150400c838e84fb333421e8db51e0d053e140827d029d42a625183cb04c9429e1e88021211f0c3c18881eaa1130f441e186e90bf9420e1e1801700b12ec614d8bb0a0ef1a242254f598dc21bac6d646e98dd21be46d6417d82fa085c72f41e78bb2105410d8e5f03ce0064010806b01de3e42136c68b04d93c9e041849d087239343e687d31a021c1468d8f269e9f17647ac82f686d70f7c2fe85fb0dae150c1b547bb89da3d3a114c1b1045242d23ccc7990f7541d6189814e9ddb125c20283be9c7710e41ab84b90fe21fd43b387d10b9638ec6ed477b8fe61dec77684bc9de332ec778506ba14e3452834c1f1162913ae21384eb09653f9677a85fc9f2317641fa83d49d971d2c38e4db7887629da1d2c3a51ca50bde2ec83ed1fb605e42b6803d05ed32c618e814a898b105426484c5099a36da175c41505d5292e30d861f0a7a1642520c02b093a3c5a51bccb10cd1021e01c8086819311cc05785350a5e054425a80c893df0acc359421384262cb23c2c2f11fc911763428f9084df1a14156826e817f02fc4f744218ff61ec2065c0af0842024c22e8785019528b63418450941f0bbc7654221844235a42fe4a0b8bb2132c2fe43b988b20ef41dc8505141620043034a0b873611641dc87df215127f61ce8547141d1fa6263844a873b0e7428f43a78b9a10243f4439d942a282c1e081bf0c5228b41e0854714160e9c0868107027e2904525839d146d151e50581e313fa151c50a49fd9a4e27f2516c13f1459078e10481e2a0c3274450489d482d305a403246cd806a1b32829c049081e41aa828c4130a5204ec6cf504f8f4e20dc7d84a2580fa2892513ca2700f228f23e5ca0b142a01f44fe43778f9600441d48bff078e17741ba8377084637aa826c4eb1ba128a630e871c944328a451046d58daa36b2818c35b078617f42bb502b862a1c7a5c7c14d171d408e18a874b06a115962e98564a04311a44f24a3b80fa2a32514ca29147601f451f4c639daa40bc631443b887638bc58d4a45948a2c7a703c187161d05360a68e06948b01f45ae4a2980f201ec5224a23825a39f2510ca21144601fc514501d87da0dea785c60f1e1529ce5398e2f087630c2805c3ed1bf530ce1518e4e97cb16a47d84bd997ca2f64039807718892f665fa807f17b12f966198be500ea3222800c3f50bed3fde551807716b9039e56b8077152102e607380b89f6f2e8c8288fb697472f648288ba29fcf06c47844e13836242d415186711c252e9600e8aee973f2e9400e8b9e971f29b453f807514e5084e1098b8e9fa3066c7fb4fbb8d361a743ab4fb98ac217224adc5430b423ee21d8c35b06ba16541d8895b11ea165c47b4fb9911a168c4934fb780ea2f1a781c6cb1e053e5e321862b194d0e261c48466992f325c0fa81f7176d3a6e22b8e9a9f0b17741ea4f838a261b643b14da78db2369a716c4eb0c31388e6b28ef69b8b17647ed81790bf617f42b5855b1dea1b2c6d68669095e0f5268cc3df15fd344e00a8ddc973b1ecc30d4b8f973a01d45c748418416210238dc66f0b421aa2366cdc5078e0162110c6cd0e3506de0db8220832f1054689418f89960bd43804005832e00140c746d38da6388a201c4031c5a34623c7c3ff0f1d3dfe1ae835b076126fe4df82cd13993da6332865f09653d561ef84311e8a13026d0c3e11a32205c3e983bd1b41205e01888169e7b195c32f85769e77199432c844a9e4319c42448d5e903b20743544f198b2e3c522dac5b51ad93c5630588469db3211c76bc60319d93b568178b429d7f183c423c70b0c9e207c4234e9f80763aac1bb442b807610aa74dcf23100a3f42745cd8b1e362e2a40ec81d0c9d089e0d8822703910d4e34b829d03660d4a148c24f05520a42722c5af1c891afe18386be9adf1ccc4fb49b385be0b5c4d94bb18ce635bc758451d865a358c75840e789a2147407349b7859e0b7416c89b697532ccc5d484911761333e1fa8cce9cfb0f7c83b436987ae0da2003c151000d39be1f390ac9ccb0d6c8474e4986b23e125c5c3df1715383e3218e0e9c630f7c83a4e2f80fa3d5221dc07d08753886321904c98a7) (ReplayFast.packedGroup 6 0x18041458285062a0c4c18786970662248c46d887709ea1a1423588cb122e0b5426a46018c0219e4159879f929e0d2a397c739113d18065a4825f0daa0ccc33c82b31a12180476546d58e72248a33ccb4909162d240b790f484bf2d2412f86788d2f0f441e7828d061e1b5233ec35d205d089e3d282268cf31cac394893284bf072c5a48021002e19e434b8ddf0e5e398c3cf88c90cfa1ae4333892906ca097c47d479f8e522d2212fc4550b6606a412f472f8e52242a12fc70707920f4430c81cb16921ca449488c9111e24bc14b81890c1620446398815086e1eb412f46978e521cc448f4679846a2d2439488ea846b2d2411a870721cd189e1ad835d075908d65a48323091643f449b8b4906c20d7c1ae86271a9a1a042d6888f1a7a24bc397829d046a06cc46c86970b3a2ecc7df824b05fa245442f80af1d21189e87e81cb169224a43978ddf121619e41b288fb1efe11542ca85b3111e398c497829d046a06cc4648539031207142a886270f3d444e47e892b06ca24326efc35b06be13246ef511189162d2287fc36512311a463488452a14f4414853472f8e7643fa396c72f0e59443e344835b06be112a886c47110a23e04470510b8e862472884c021002e06aa7e6c36106b63f32883c021002e069a882c7430e66248a86bc021002e435c0d551038e8611da880c18b11451d0607c8cfc8e6b20b43d6867b113d1cbe39a89230e5e247239ac7410e6a24d287fc743123d43f639d8b48a14f1cc44764bb386be0d745d950a380420bbc0f4481386c20d6c0c28187119224a434785768c4f204c31388109bbf1a0c2254d1f86c20d6c34085768b770d841ad85710aee16ec7f64ccb8042005c3438cca85e70bcc68f41cb9692072c31f835b1675072e0e58d7386b62d12684c0211bb925ee1e883c9062225ea656c059171d32962f688a0981b229439b88a297db019c5c74bbd80ce295e8418b8e929f0f44010894e92b708ec0f24885977a2fb40388ca484f7256c656416980360f240b441cb84f608dc0e547278e56249a139c8c70e56232a116c22d112d072e393835b162d071e0e58273038d212e8518185030e230a374c8eb16920d7c1ae848b0b5a1ce439488e711c623b41bf8bb311c1163e238890e856f1d0c443427ba1f6163c33f869b214e0f441e1836106b6005c1af83c9003e34247318d7304f60adc42586e90dce21f46ef844b10fe221405582cd012630322c7c58f07a20f0c2fd458f8b1e2d244788a570aba0f441b0802106be34f40f450a7a1f6163c52b8b4907a20f0c1af888121ee23c434e86c50bf60e0c6b847e98d121fa26efc69b07a20f0c1b083c90d961b9c6ef458fa1f6163c157872707a200848538fe1069543de1e883c30b7617ea875c3c3002e01644f2458f8b1e22448758b490e563e94446458f8b1e43ac393869d062a0d2c1c186e88b1f43ac393828304f60a9c37483c306b6005c43c8fed0b1d43ae5a4888f07a20f0c2fb87370e72223433388869b8b37144474a5794ae0d6c5a147c98d961f2261cc07f1871433e503897c9ccb0f4401081e49b8b1cdc44647ef84fe1fba5dbc36106ba239c6b688809767138c2314bab87a20d841e4835d219d295e5a4872706b6191c3228c7894a71a743628dac8b1f01642c78bb7176607b45d541df83b6077c1418f64949f1a042ba43ab8756220a393c22313fa0f0c5a48a53149e399452b87270792371252bc35b14ae18b452c50d79a9a068a52ac92d0e5624c2527c72714a60f441e1835b07920d744f690eb14aa43dc86b8a4f0bf943ee1e883c30bf943e61e1836106b60d7c7f685751ced1ace13d865d0d6543de1e18e38a1d72d241ad86451675293e1e883c306c20f2437386c51ac11c9e5298b4907a20d6c1e490eb14ae1c9c4f68a588e4f0d6c1ae8a4f0d3a1a6c34f857d125a24c4393872f125e0bd447350eb844627f48444a5396920f441ad83c921d6294c4f6863314b1094e1e883cf0566094c1a650f5a1ea247439b891ea1d70f441e190eb0bf9409e1e7801f02c2409a87ac7390e7a24ca879c8f30e7223ea875c22313fa43aa878c8a70e56228a875d0eb21d943be28d88e2a1db0f4401081e891e323c4399873f126922d639588b4a1d70f0c1af86cb1ae2400a873c7330e7624da478c8ed0e5623a2245c48b11d61cdc474448b8e7e1cec49944778e7e247223ac477091611d4489447791f211dc478509f8b3616744464ebf8372164a5a4d083169233145b34ccb8d1606a2662d09f151932e63488270996f1324053844c995b22242d4892699370b3c1668892831b002c0c64b4986b62d241e1801700b22a3465b8b67193632b45c3835d06c216341ad83af11ee2d642be8b8c995b2d9c6568b290036365484e4cb796ce326c65b8107198932de2ca8cad16522d9c64d8cb705f22a3265bccad1652006c1e48d06995b05441ad835d1972439c5e68ca9196e043c0838ccb18323afc0868c2b166e32b487150e786b62d248738a3b020e2b22873ccb9151a024464d8cc5821e03d408690e7166d32e603e8b66995b0e5c6624c9b86b60d7465c8c9b073632b265cc395074232e2874ce6301551a9e33886a6a1cf2b2457290e316f943964818f851211438e1ef8f27805e3c9a7c2c35f06ba123c23b885517c223fa74ac41309563e12625cdcf1d29140e6258cbd0a06))) (q (q (ReplayFast.packedGroup 6 0x36434d87550e9613bc4fe80cb09d20ebc491890f10da0c3426c8695166221143d180c90eaa0cf411181c703023e3c46082df113d0ebe1d784e289d302d483a44e387860d6c00b835d10d621dc20f84d3197e3284659839705f201645e243af82ae430a06cc223044a032406c8757048e1a744fe80cb044a0324123834714ad036612380d904490c16151830481b303243a68f81068e0f3c00d83c901b2035403284f9171e045429843ab8c1a24c218dc1810bca15da182c1c91aba19b213ccd95171d089e1ad835d02ed06f61ad835d075a05dc4414187830e068e1ad835d18c60eaa0c3c22501921c9411183d107860d841ad835d034606040c385e5037a17dc2ba82270cd6318c1d788f905463ec441987a5103e1934301858d11ee06cc0e4418786b6068c0c080db06b60d7463183af11ea061c44d41a387a20f0c010801704f2069c0d185fd1f990b1663f8a8884f32c3c0dec5a307a20f0c1ad81bd04f217f406d42798b3a2492113c36106b6293a0dec36106ba16440de8240844b089c1128929111e0f441e1835b002e006c1e488a500b217fc0c38279072617bc6338baf1a0e31fa13cc22706b60d7447d8d3f160d089e8838225844a24cc1e883c306c20d6c3408227049717f42b84227844a24cc1ad835d0b7223ec0bbc41d02ed0896120888f0b52089439282c50546088c1e883c306c222942fe8227049640c433587b684970894123888f07860f442fe88a5044e16a439282a30d46088c7f6824b0eae09d448586710f6d092e2d4872505460d841ae874d19ea247c49781b3216a1e9c41b8f8d1c9e242a112c2c5111e0a8c351822306c20d745a4823504be23ac49b8315044a33d487a90fb114a24bc2d481b3044e42d43d3883704963bf47f6424b87a20d841ad8f3d20623c34335868d122a1ab4238890a844f060440942259166097c49b822506362364182824b046a23ac18a8721111e06c45a482a30d261a8c87a84e909c616a443a89150166089c13c42c587a200841628697044a097c49b831b03d51a5e44782c5116606c449485a50d2d0b1644789290b4a1a8c111836106ba0b143928fb31066207c35c81af036624bc2c986030c9a17bc45246b99252223c35185a5058a1a5e3928fb310661e94151822303910b16494888f06c2008400b835d04be24dc67a85c3114a069c703424d858a0932237c02d08dd1a4627d90a68b771a042dd468589063e12114c5a904511a0e1b18fd08cf30f946d342dd85ba26ca33bc7331411094e0628252854b0a9480c4675857233da333c1630f09063e3a9818e8cc30fb477246018cfe434a2f6c4270f7516d618a90428b670e7452140c98dae03222d5c0151d8d038e02980e28aff0f7c7084551881a19822a6c02720fd14e624b8de0878b0f144a6411b805e046a237c1f90f3510861ef8f16870b0f9479243518fae3762178c3e5216503c60a880f085630f944124253805e417a112c20b0481083e1b0835d0b69032631380c882cf062449540cb80360f2415883848193059c06580c904be072c5a4836106ba083c18a82f111f210841a882af1b8a16ac1128253116108960b380cb1692097c107831501920d4415388c7055e3714149834305960894606442182ce0bc406580c90786005c00d83c90842223415787a102d9108617881671692097c10788f9038209041b0835b06ba33d42e38c6285e31cdc5a4425399ea171c817420f8e6e24d20b3c20f1bbe032c159869b0192097c0e5836106ba059c129834d050a0a2418a830f12f636b473188cb11b6164c335868105aa444c22a82f082cf032c15980c904be0f4401082cb02ce3dfc22a85b30b72398c35a866b0cae0bc418a90231b5e3b2a198c84b111221f40c5887885e32244498892b119617b414b81890841059e1078ddf0196097c0e581670cce444a0b3d0830192032c10782b320461a6c0e58223073a0bc41b0801b06ba0cc467a846f0b8a27bc5c78657128a059a237c20f0cce032a198c01b07922fb2178c2b300360f243d08bbc841f2d2412f86d5041e0d7c1b086831a7a43b2107cb49041e43cc06480cb0566097c36a90230d360c541a681cb04460e74844802105e2347c6a68a3521ae1a0467742f183962d2439c90ff1205083e0e580c901960acc5a4825f0daa408c111839d062a1a6c1e883cf06be0f241ae82f10d722f8435a85b30cae40ac38e84f10c3a02d410742f181960acc2a680c91692097c36a8315069a0cc4178873911810cc612b80c901960acc5a4825f0daa408c34d8315069a072c111839d21120f3c1e18017003e133c05587391206216404983310db21cbc86b8d1f1812062c48c4331983e17b431c89190b7230720b6c05917d9032e11a8b4902da444411a8331117219dc5a480cb11ba3dfc22a85b90b2a16cc44088e511ce0a5c0c481b30bda14e42a886350afd032e11a825f11da2ecc4708ddf11be072c1b2846f11ca353434086e911023efc14b80cb10a113560968aca8663398c888427586b60d7c05484c90d21032611a8331169203240b6c73911c5032612f8235066223b433c8ddf1766237c470867502da214413a85291cc622e414c8093019109d60b68ddf002e007c8748ddf11be05b442884730cea05445a48e6311720a6413a80930f0e306c3d686dd1aed0cc60b7867904be0f3c1af83c906ba) (ReplayFast.packedGroup 6 0xf2430186190c9e16bc1d7422986c20d7c1ae8ee70b8619a435d86cb1e16234c45783091f5e33b20c3c16d036e19c4064823713fa0764107828517ca20b43d688330f4a2d240e0836106ba1bbc343868b1232170c46081890caa08a442c88af062233b40b581871b510a16395873d1245083e33885a9038210b41af87490b6a294c5a481cb0d0e1a2c665873d123223041b2818911e62c3c2e186150be2097c2388389121d06de0ec816d046e27f40e080c9123a107c0db85b514a61a1c3458ccb04f6249c4638189161e316430a8240836f076448e841f02da08dc4fe81c101920d841af89350e622d240db869f0476165410781bd1a2e172211dc36106ba13642c6420f82da08dc1ad89fd03b2247449a8731169203240e0841f036e1a7c1b0835f0b2a16bc49381bd0cd21bb43458ccb118e06246368c65086231aa0dec36106ba1aec365830b11ae22c41848ed8836f24d41ad89fd01920f441e1836107921864277892d0c1632345318cd3194e3d642e385c319ae0e4c34380df0aee34b45e5416d81920f441e18361002e006c1e4835d02da1c940e581bd036e25ec142823b1b2a016430f861d1dee35b42d885b70b2a38e45c7833b0e02083c81f852911360be41d785ef17910a164bd82af0f3d06de39280c90b6a06dc1a4828511690d261e880211fc2281a142c2011cc906de1e8802112b606da115c60f075506de06483d100423f840db41d99f4a03220dbc33d019216d4157801b079230f41a5806706263e944968935116221cc305822b08cd05b60648b490ea607640b688870ea222342418595083e1d2444883d1079206dc30c888b0c16330a0dbcb490ea6221c3a8888d09061a9c419881f083e1d24448836106ba06dc111864f0c06183c676887a836f2d243a98887083e1d24448836106ba06dc676887b09f2183c64641b796921d4c4438751111a120c3538833103e107c30185c10c9d05b60648b4906c20d7c157816d036e1a7c19e897b050a0d2484183378f961b92142c01b079243ac0b18064836f2d240b680c90e920f4401083c90c320a1419b84e9036e279407a8a0f03d513a619f80c907920f44010801b00ca04cc77a4285969205b452b82af01920f44010801b07920c747f0834883bf246448e88c10cde08d20b6c3c3002e006c1e4834702d907660648b490ea61d443a483c3002e006c1e481d9068e077c0b6c23b02d9077e1ae836109b21634448888709de222c305841f19a507660648b490e920a141a281a306ba0d8426c858d1692077c1d881d909d232247078cd089d338846298c9283b303242f281d9051f147c7ac41d9851e291c53081d900fa34bc51541df81920d841ad835f0d0e15c42ba86e10a8a3d6414781de850b0d741b080c90e9213642c6875106b60d7c33684ef07620abc343857109d215d437086f314423d9414283488cdb03241ad801b07922f6418e866d08d21bcc1a482af034519b663e8c391945167e63d8c910a9e316a0e4c2a30366167c82781c88caf01fc576430588d2138a112c30515d10326064835b06ba0eb4112462790aa056c46f45f1923a3f9c45745c1846221e22cbc35b06ba350a27cc237045621ea277d09f111616a449644e986c20d6c2ba8d2f0ae1138e5b18077155113661e8801700360f2400f835d217a42b430c448b846e08e4440447f962a01f453c44799666124423f898e81930f0c1e885fd002e0164064895508d235ca162c36106ba0b12233c05f17d10ebe20e841f11e50cf61b0835d1d7d0c1603a8a9685ff06e4162c5b70b21097e872825f0912121448e425f90b21a1442e415d84be215c0ae885484bf097c0ae84791205097e487848511fd092e1e7835f07920d742318467017a13d211ac29b17ba1aaa0e7c35f06ba02f4235415d88e611b442c40db81b6056c0ae88e281b721440af885881973dfc47b40c986ba0d8406580c90b2a35b41e883c306b63dfc63188f70b36165c47c88f50d02092a064c0c901b6073a107c35b06ba0eb481f88f4839f032c1e883c3019217dc0108d7312b6083c84180cb046a075c0e783d1078603242fb822306ba0e7431385c10d3640fc162801b07920c746728afb151201ec5b1420fa106032c11a81cf07a20f0c06485f704460d841ad801b06ba083c2c985b7091636545a48885171e097c3ac815119ea40fc47c88ad11ea0bfc6b142df883a207212fc8dd083a2d8a11ac0c907a20f0c2fb8b8301b7036c65288a481b717c42f789288193032c1e883c306c20d6c1e4835d01b61c9411a80c904be23ac49b823b062a17f416f8d6d0ae2187432b871c85bf0f441ad83c903a616c479e8a2884ef3edc5d18bf500f62e5206dc27701960c144bc83d107860d6c1ae85fd01b63f346578181205e3dfc47d88f9113622ec16f8d46860b032c4bc827716920f441e1836103a616f411388fb11f217f444d90310d1a1a3c47788bb05be2ccc5d8833d0122024c3b08fad10a509de06582770b7a0896113822484ef0d6c1ae8f7f1daa089647d85f11135061e1e180170036365465640cb844a03241238347037a061c11180cb075e1d543a6859501921c941ad835d075a089c47c88fd0cda0c1435e882b035e09dc41f8faf06a10ebe1ad835d075a089c479885301b3057486140cb844a03241238347067a06f40c385950e4a088c1e783c91f02)) (q (ReplayFast.packedGroup 6 0x2b406481af14a606ce348910511c506be1ad85b3078228f452f832b21dd05ae0b581b3019105ae03c80c906c20d7c0b58251035d05ae0b5835b0b660f04513416b815a2d247e280790382047c06e80c907a20d84010835f14a619a435d81eb015a0d841ae816b11da233418482bf0f72210c38581c78c06182c0e2cced11cd070605688e3047236da0d9c3d1214506be3658a210cd1061e351873d030d01e605680c90cd61a24343867f0d1606bc06d81c1036601e439286ef024602440e2815f123223040ef818b113d071647288b9046a062c44b41c1815a23a40af891c80f32d240d780c90d1219fc05680db0366070428d8c8f00f22f3a0e0c0c90d161a1c056835b0042005c471891906520cac58a86f90356167a0d9d0e51f0207020d7c0c90cfe06bc0d980ad1692071439f88e2838b1cf45a441b3815a2d2488588e8835f0324345867f0d12005c00f86ef024602ac0d981af21ca3e040e0891d08da244a0e0c4830b1d06ce06486eb0dde1a2c34380ad0042005c45c81ab112608bc2488b9a835f0d6c61b80c90dde048c375868b0cfe1a1c0568021002e06cc4748927035e06ac451822f185906ce04880c90dd61c94343866b015a1aac11a829b105a1eb412e81af11420b6447241af8a9e31320c3c0ad08ee238a0b7c69b0d3a1cb20b5c15f047205aa0b4cb8f14ea06fc58841678cfe294a0b1c0c901b30d6c1af87e8815b03241ad801706be007c17a80ad030e088c0b781cb073a0364265818f02d2420c0b18efd17c641dc05540d9830e088c0b781cb073a2d2406c80ad01920bd40b389030d12133452987011246420c0b1834d05661cac48e416f81b203240b3835b06be05ba0c3c0d9015a032417a816706b60d7c1a1816f8ea606bc481416b883e30c20b1c2f507a20f3c1e1836107920a3418783130dce3fa206cc16b02c603620b5c0c906b60d7c0d78167015a03241e88021083e05bc18c81e882c713ec05680c905ea059c0528163117a061c48681b30e4a1d448728909083e1aac0b7882b107e05aa0d9c3d10042423c5f141878e9234e20b1c0a702c5036600d9083015a032417a80d90e9216d413c834281b30364430416f8e0e13ec1e783c910d213d40ab84d7188505ae18c88cf1f36134426981cf11fd02b61e1801700b202b20b1c68902e102b6064816f02ce02b448184cd0192059c8878902815b05bc1e4801b02c601940648167079e0d6c1af80ad0e0e13d40d78869083e1cc426b8b49178a2fcc1a3806f190d02b60b380c9015a093c7c6868b14a62432056c0c90366058c0b5815102ce061c39287490ea2218446580ad126a1e2c41b8fa2830f03240c381b382d605bc1ad835f1f4a097c0d7c689099a112a0c3cb490192059c39e841f1f4a297448489350d12294a056c90d10ee21843448171015a0a646aa417186b60d7c266845282db006c1e48065171d059e0648fa502cd05a606482f502de132c841812282cf05a42ca816d046e03240c3875303960e740b381af0366231c0db817110b906de0e0865482e305b406481870ea605a42ca823703960e740b381af0366231c14b81b702e20bd45f141c18f621e940e341b786c20d7414482fb062225ec18983151162164c43981b10456017c10181c4836706bc0b682370192061c3a981cb073a0d8400d83c906ba1a2c52981b305120c4418e897b062622c42c988730456017c55541b38ea63bf20d7c0c902da061c11b875303960e740b4859502ce2d24151872b036606dc3458a53035e384c45a83111df906de3a988cb062a3bdc0518f0f09a207620d9c0c9030e05b411b81690b2a0f441e181b30d0e17ec0c741b38ea62d24395867103960e740b38a53035e06cc45341af891206ba0d9ca530e560d841af8f09104606cc1698a5511b61a7c365866882cf1d4c5a481811f5206dc0b3868714a609cc0c290f0836f231c0c288a282d305b411b80c9030e1d4c0e5839d1692070430081c902d206047d481b70d0e059c4638189124d059e0c08fa90ea62d24151872b02ce0c5477b80a31e1e13440ec818910de31dc48841d990ca31dc45f416782ce09ca0dbc18106c20d6c529857504e60624393892a82d303240b681c1046e061c3a981cb073a18040e48b49036e05a20e4c36106be13bc13d869f04761a1c6a4416981921d4c0e5867d0c020e745a483c3161e332c529893509b208ec52a860b192a34b45e880c914a6136453587530396006c1e480df05f2338c18e816905e643e20dbc237038216a4338872b161e332c529823b14aa06cc7908f09035f21842388f81122d061e0b68237019227f40ec81b70b520a8c338820f050a1edc064816d046e0d6c4fe81d9036e083c0c3823b050a19c41b081811f523f7c11b81c9124a0624462418782da06dc33880c9046e0d6c4fe81d9041e0a145f28833103e16a41b08187083e19442f2822903021fac0ec80c902da06dc2d4823713fa083c1428671030e107c0e082a3103a180c241836106ba170c2c981af1abd08a611b85a90ce20a8c20f881d0c062f9441987a503820d6c1ae90b5035e0eb41a8418782da06dc33880c9046e0d6c4fe81d9041e0a145f28833103e1e94415883f054616a40e083611246061c11482af0692246c0d9860b038a0c6c326434986c20d7c1ae869f1ede33b433483af115e1aec18542af87a2) (ReplayFast.packedGroup 6 0x4432048c0ad00f203243a788e90e4a1a24343868b11be239445c90c710661fec04888e7112e062c67d40918e4a02b403c80c90e9e23a434588b90d0e2394863882d0f5a1a2446f80cf1102062432a8f6310a202447d640cf819201e43a3823b015a1c94476874f11d21a2c45c868711ca0a6c2d0868911be19ac05480cd1eb20d7c1b086e507860d6c00b833d0b6e180c46e841d06ca016444b8c971039033612782511172233414d8673018e21144178be50d5216542cd8bb6818f1b0c184836106ba3c2c38581c7115502a6056807901921d1c47683d106b60f2434f89ed11ce182c52c80a914d2299c05680c9086202d688788de815302b403c80c90e8e23b434f88e70c161a8447083c907a227b43a788e9098e237c2388a6680f3032403c80c716921b8c37680b5015a02a4471836106b60d7c7e2841f0cd229441ce82230f9611a40878a3300e628f2063c7250396059c28f8641073902d60548079015a03241e883c306c20f243788b490396061c0b788e90dce1acc1ce90f7091502a605480b5064e27f40b340b581521c940e580b506560e740b340b581521c940e5816700f20e7451e810f0222289459640a980f203241b0835f16921bb437180a90cd202b47e28b48815308e44fe40798786005c02c8079044602b406483cf06c20d7c4fe816716923f140b586e5019a1d7435d86cb015202d4471892311a605c406780c7118102d620f80b4818f3fa40528172816b0f3c0648079044627f40b38b49015a05ac1af83611f8a1b94066875d0d9602a41e484f5165a01e405680c906b6092c88780b502ba036c06382cd028211b405288bc8283029445f40c791c211b446f40a9819201e411189fd02ce2d24056816b06be0d847e286e5019a1d7436586bb0ebe19fc1ae80a9018e23b4466841f061205042ca830b108e3c544558603038902d628180b4828323b41b0835b047615c44738f1911c9031e03c80cd04460d6c4fe8167169202b40b5835f01920d847e286e50eba1aec36580a902be031c20f80b501b7092c88788d108da233a063c079019a088c4fe8167169202b40b5835f01920d847e286e50eba1aec36580a9018e107c59640c7859a0b3c03c80cd044627f40b38b49015a05ac1af80c906c23f14372875d0d761b2c054815f02e2107c06380db109e0a7c19787c5107e048e465811f86c20d74785870b1152180c3058ced1189036e1ad835d02c230d461d8e7b1741031e03c80cd044627f40b38b49015a05ac1af80c906c23f14372875d0d761b2c054815f014a01e411189fd02ce2d2405680cd06be03241b08fc50dca05ac3ae86bb0d9602a420f824b221e0d6c0ae80b5998232745e081bf187d02a6064822313fa059c5a480ad0ebe19fc1af83611f8a1b940b588e31246234c0b880b5019e230422e8091014a02a442c80c704960572067c2cd101e2cb459987c50c521e2205ac0ad11c6088c4fe80c900360f240a880db057202d46f680a504260b3446040cd80f2088c4fe8167169203243a28a530d0e1a2c06680cf123a230448c8735218d033e06680c900f2088c4fe8a530d160d7c0b38b4906c202b47e286e502d61b142bc80cf023e22f420f8b2d05b22272067c0c900f2088c4fe8a530d160d7c0b38b4906c202b47e286e502d61b142bc83cf002e0f2400f80cf09e205040918f81015505061e783c909e202b47c08172819f0f241af8079044627f40b38b4901920d840568fc50dca1d141ae816d02e6033c8138e470416348412281b9058a0ebc2318140819f0d6c1af835d019e11ac1d683af028311d45ad411f819201e411189fd14a61a2c1af816716920d840568fc50dca05ac36285790e8a006c190811f0e4636541ad8017003e0d745c781610156097c1d683af20da327208fc0c900f2088c4fe8a530d160d7c0b38b4906c202b47e286e502d61b142bc8141023e050c5c74141802e007c0b081351b990336064807904460d6c4fe8a530d161a1c335835f02ce2d241b080ad1f8a1b940b586c50af21d1436b88e311d2237c47288b9083e168414d90c7090620744158833106a180c69b881f101219442f785e7019a134438b852502a2055c078827710ce088c4fe811f024605040488ceb0b9208d464e8393102d03361af835d0e463bbc145886708d603344704167815a03240d98167035d05ae05680c91f8a3d6203cc0ad019205ac5a48fc500f21794147407982d62d240568fc500f20704064836106be0cda03cc0ad02d62d247e280c907a20d841ad802106be08e42d986e51eb201e434581ce80f308e41af80ad02d62d247e280c906c20d6c2d986e5162a3d6403c81510042005c64d82030cfe16ec82a81ab041e2252101c23906be02b45a48fc501920d841ad85b30dca2c5464d8f590042005c3af8a530d0e06ac0ef820f1142080c1808d62841f0b6423c85ef1185080e44a831910c5077e46382d91145076633888bc82e30c0c17e88da815302a40b841c1838203241e88021039f41540f441c1815a225c0648021002e1a1c34586ef0dd6239445c81ab08f22ea4248818b03ea2e9a0b5c0ad02d606be88188e30e7a23a20b5c725015a03241e883c30cfe05ac6a681b30d8a17ec37e416b82d60704056822d110105ae06480ad02de19fc1b0835f06b616cc33486cb21d901e603c81af02d5070611982b6835f))))) (q (q (q (ReplayFast.packedGroup 6 0x237c428836511ba115424580a51101006e0568091002e22e4124801f11ca00840e58b4900f203241e883c911e223a436280a30d260a6c054886711be0d9446e8bb311c202cc3f6847109a23c146b4871f10560bec18f8bab1aca1dac45585b70362220200bc01f012200840e58b4900f2032439f8239073a024c0518a53015219fc48488c7124e21cc1b28249052a055418088f91766244c34c80b3015602d449680c71162442488080c90042072c1ce8a530cfe249c1b283c9003601e4051806500be0be400b40c7836a18343d54017924e032436280210786005c18f871d00b2228c71c85ef175d017e0648079014600840e5839d14a619fc43983c9003601945ed8c2d00be22c418f8ef70a52200a05ac36106ba0bfa055c02116921cfc06480790122007c04980a3039608e41ce8a530cfe21cc49388c70792006c03280ad06c20d74665888d03122c3c2e18cf51162091402f8bda812708e40108b490e66072c03c80ad019223c449588cb1bbe3ca4486911310c211540528890803f024401081cb169201e405680c907a20f241ae8687016a0e7452988f11bbe3ca42d68d4d0c32007c39988cb121a218444881b7030a229a00fc017003e02ac47688b911be214447380930c162b1a05ac0ad047208c444b40a982c601e2052c189036d0246064868b049e294c0108b4900f202b485088f08043032403c874f004202d434580cb019e093c04880a905420f241e887470af61864392836106aa0d7c0528303018e0cb419782cb04ea033433886a9105620cc41f881f0c161c2c387881d0c9a1aec36186c1082e106403d866901c628bc2f28703020628e2065c57b06c20d6c2ca909f076206742ba40c78f8a20fc3e3882f01220c0c05482a100421c9435486530c161c2a052c0b5012202a4150807901921d1c3928239018e032c41b8769065e056c0528860819702a4010807901921d1c2cd809105421c94354867101b22432063c0c9012201e43a38301018e05c205ac0a90042024403c80c90e8e1c9405a88cb0b3608e475888370ed2203c46d80cb0602031a065ceb1106e1da440788db05420cbc0aa80c7863221da05ac0910472024418180a900421c9405a80c701962114417859b1d61032e054809106060a8401087250c16166c3878eb109a220dc3b4832f02a201e406484cb0a61031e04880a90542008403c80c90e8e1c9445b859b018e048c32986a9106e1da4197815506322192063c2a106b62114424882f0ed21aa4197867102b622f465b884e816b024418180a9004215ec03c80c90e4a1b0c06380b5023d031e150836106b60b34407851d0f8e16541d887af0d0e15d40c08faa816b0a841ad8845109220bc3b4880f065e056c2cd884f0d5232dc0ec40a98042024403c80c90e8e1d3c39289350472182c18180a9118e02d446b86c31f3a203a05ac09100f203243a780a90e8e24d4010860b04720f241e8857b0c321b2c12888c7052a0c0c39283d107860d841ad835f03be228c19687c70f8a1ebc41f867b0e16249c329868704b619a40c08a4d1f1615da054c07901921d1c3a789350042182c048823907920f442bd86190e4a02b41b0835f06ba093c34580a911ae1b2c17686690d420a0c5248a5b12263e9c1bf88f910623dfa054c3030d861c2c424876901b60a7c0654021812201e406487470e9e1c941b0835d004224d44968239060608ec2ca80c70d761b2c0de88d7083a02d447c88c70b6e223414e80a901b70cbc0ad80cb814a2172063c07901921d3c010892d0d3e0d841af80c7118e093c3458668818f01e4064874f004224b434f809104721d1c49a872506c20d7c12b80b511ae09443728f590cd21a1c49381df218a228a05ac30306c20d7440786c301531f1441f8fa10e163b5c4584021812201e406487470e4a02a406380b50196033c06d8021119621f4181814111863ecc6b1882b02aa20fc432812306321b0c45b41418b5e089c45d40218d3e036c067809105420324392836106b60d7c3398eb1106e1da440780210d0e27f47ac86690aee1b2c0c087b710fd00863928eb1105a1eb406d80cb019e024403c80c90e9e02b41e1835b0042005c0d485c90726016412383311a8e3d8c62b8ba705b240242658c5c81b7032c06780910e4a0cf42db85b10c060a8406d86731d622074416841d0f5a23d433d889a81b7230c45d866f05bd033e11c80908197024411c807901921d1c048869f0d160d841af824f0cd21b2c0b882a10e4a032c4158837107e1da4197869f0d160d841af824f0cd21b2c0b886bb06ba056c05288611e161c2c76b884c819b02b406480a50c4d032e064869f0d160d841af824f0cd21b8c7ac809105421c94056835b0e361aa433881e1120a16bc2bb88ef1062165a05ac0a901220a8403c80c90e8e1c944988239060602d446280cb065e1f1c41786a90ce2036448340c781520244150807901921d1c392823b126208e418180b5118a1a2c06388370ed20cbc065c15b014a216a063c72506c20d6c38d86a9124a19c42b889070de2443a05ac2a11d62147441b82cd0ed22354197831902aa21c2054c07901921d1c2ca85a70476032a048c07901921d3c05688e9012216542cd85a9176d02460568725019201e43a388ed01521d3c47480cd06c20d7c04886690d9623340638845105e1b8c05a86a7054a) (q (ReplayFast.packedGroup 6 0x38c0f38a9e853f10ec5398db700fe29fa13acab500fa29ba0cbc29d031b0a8c4f2413f831a026a071c0e31a5e016c6cd89e481c70df409f807500c20a8c09f837d00ea01840cb80f7027e01c40718e0914f5038e0cb813f06fa01d4030807101e629d40188a7907ae0e5453780f9150610e472687d31a363ccc5468df701c62a120cbc197027e0df403a806100e2174c14f8f8906762a0c3308a7107b229ec13a8aff021229ba14fc29f032f04fc1be807500c2065c151c10d0541065e69d813f8ba604fc15182a504463e244fe866105660fd40898e391df22af4080855d0aa606e45ae8ff5032e2cea159c2a30563016c5c742a3827e0a8c157c20b1e590a8e09f805b021a279209fc13f05460aa66898ec685470a8c152cb1b00e62bc2151c13f054303d40b3425b9fee32120b3c3f5040504fe02d8b8f04b604fc7048bb8827f04fc07982a0827f096c09f8b2d0ba60a845848b3b16ba2af40fc83ed16b6059c7378b5e85430a7c4ef425b84b629fa14fc37d0165096e1b1825b13bd04fe02d8b8f13be03e41be813e84b7016c2ca825b05f10a5622c81ca840310544f68e5a8167082c100884119fa03b42b280b31c85096e7808b3a847f00a40138c06827f0fc42e99003027e082c14a855d0aa602b477c884104b6082c059cf03016608fa14ec5d312c10a6e0e78d711c710a6608c81e6852f04ac26a429587963d041f885d3030a18745cb8ea8832f10e477c8e390dae150c86a40178ba610544f683f5032e10e41ef8a1515ae2bc40418e0b16be005c254828f9ae20702146c2f919450a262898762850b390413ecf690966196c2ba41a3834602920e1cb611636070c584427b87d600f4091420583fe07dc58a41e5867605e410482c10e2a08140f281d1079a339213cc447087d09de1ec84ff1a8906b624e81ac84eb0df46824273887a385a137c3d707b22eea0efc5d703bd09ae2ec90b684cb1274158425f886610bc3f3417f87e2174c10590031cbe3be42ac8687037605fc12d425d87da1bc4296901f1f763b7c2fe425b841621040dc8b9c84a3082c6ee8841048606ec19983471a42186c20886d10e3d09262968248849f33ac6e0424b9fe6425c10480190486019c031833b1fae04cc73f41c9839239d2124c55f044627f41a38e571ca23f1476e40d9842a036472d423b87362c7211ac7bd08c6128c267423188ae28720e5c7db0ffa0e1c26d857b0395048e20a812304620eca119cb250abe2c8a118c56f0aae159c13e837a82db177c0b6422f84e225da116c411030a177c0ab422b8abe0702114ccbb1531089e10585df0ec9084e28c8060841f438c57f8517162a0cfc59442038bb216ac7f242018416210467e861a83d7366c55541e19bee2a920e7c411039d077e25580c883b30e5454d41cf8956177406441cb8e0e186a0e4cb97028503362e980cd082a27b20caca8f003a2ad2005c00b0329071e548810115310716554801d171106e6208816f0371033e1fa80cf19b507061fa9002837b0c9463041b9882227b468680c8836f014c76941b5a10a2e3a00bc0171d2906ce00b8db8817f005c05f41b1802e3e420cbc017032d06be00b8cce8353005c74441a3802e1382043c017010d067600b82648327005c7364189802e184a0c3c01708b5061600b8daa82e3005c766416f802e1b220b6c0171be905ae00b8ebc82cf005c6854143802e3452064c01707a9027e00b809e8047005c01140af8fba3142030c0af00c22e3c84280c8818f1c4c06340af94e601865778d270286058c57683d7072a01841f98115023234b45588aeb15ce09640578afb03f6153c3148d1115fa05d46ee40af87e6046476380150206176471e4061872a010c1ac83fd00a22bd40308113156200bc72687cd015e2bec0808acb093a15fc04190590b961d941058afc815f044c5588af5072a0d641fa8101159615fc0ad85cb1f16401a030c39515d6018457d816115ce366c8524061872a0f5c502822307ea34bc7638ae7004a00540198ab10872393412c87d50f9a1f4c08d879d0f821de43ec87051a363cdc4ca809b1e6602bc00585d91cbe07a480185fd04020aec2a186d700c20b840c9830106a5050e0a18a9282c31b7c0fd816082c7050c0af4161883e36820afca9300ee2ba20aec39b19c1056e1ca8e3082af1b4c0f441439976349c0a18aed023e11a20aac49709fe12f20a1cae90c6e2bf20a0c4310a221082091c3eb098a0dd2001c7f50efe000a08fc21b0b56397a071c49709fe1082066c0170ba60fd40cb8415093203348548581200239447118f0681b7005c85740d98d3e40a2067cd95002210541758059078e27b2065c0cb1f95033600b85d3082a0fc46da8dd481970fb42b68de703a63702064cba515f9031e20880ec816b17640f540b3837216c469240ad802e41aa04ec77f207502663468dc280070274001809881570aa40ce826a81531d1469a40a5802e37446eb871e8147049441440938bbe139a048c359092e37ba03cc1fb20d1017e7618afa80432e7c5e58007177d007e7c7810904dd006e03b8a9c802f006c00b85950042072c5a480ad01920d841ae864711e20e7452981c90d0e35b41d8401b802e165401081cb019219fc7bf86b31b02294c33e81a30476167447b4017812200840e58079015a032400f80171172239400d8ddf1e52) (ReplayFast.packedGroup 6 0x2cb47678a98815702ac34d869d033d02ae4f285f90ad6156c7eb8199002e091c0e88d81015602fc145826f01ae198c121426f966e02cc18b824283330444086819913ca17e400b810d0ad615b4084833b18c6081c39083131b02035c07b826e86270cec8684199821a066408689e50d3a1a6c19d819f81ae28c20ccc9e50bf2156c7eb80170676081c86880bf8332074467881cd033e02fc86043119b22069401c8d5a861f0f7c4f0422d82e208b217ec05305f90a16691828483ab1ce40ea41cf8e76073a0d6c3e503590c2e1f88e7081331a8404c415787a6055a184c4a91d390c0e1ef8e3a86033eec6d842ff87d6438217ec3570afd0bee1d4837285bb01441d342db87ce2902168d03f16710b36099829e857f0bac5a5429b8cb2197c37f42999fb61f246f8429780c230ea147c4cf21be3e62142cd511a52069213ec941205a269a00dc01b04fa0a146638c42851b0a5c5e98bd6822f00bc0158a6e8037006c08b8c48850b143c2808c4084fb14843ee850b189d09be5c7817f16fa2cec60c8d191855033e51d8b66802f005c69780ce82df17d40b78d60819f033c00b8e5913c908c64c9898b059a2662117c4290045079e0f389f30e7e27320f3c73b0e721cdc4e541d58e861cc44ea41cf8e521ce44e741bb8e521ce44e040a5864202920dcc6a11ffd06a60d489bf138d06a60d482db05aa270a0d4c9b505a226e20d1c2fb150d065e1468bc6831b0f74137417fa13a2a32059c0b313060b744dd82d31389035e4e890610cee1cdc4e940cf9b36005a059c323136e260a057cf75171d006e3d480ae802f006c00b8b4b032e02cc08c8197051e02ce0cb83f51d0a103400d85d3016616147838d65019e044c0ea8e3905fe41340d1855d053612a45ff844f01ae29742dc870c819f065c05983830351033670e822e8167065c066801b0166033c08682a4819f0c040cb80cd019e0fd474285d307060a1480d819707ea3a140e784a90605033e0cb8101019b079c00d80b3032e0a8c15240b3832e088c4fe80b303720632059c197044627f41fa840d1df205bc71c8e85046202cc693827c8167065c11189fd07ea38e477c8687081a174c4f68e1f1d09006e06781970036179428f80cd0532005c54e82fd0ba63e2408180b280370a64067801702fe2c640dd801a8533065c0678119032e033c147c5d319320fd474284a507ea25420ddc1970532033a0d4c28f057d033e2f2851f032e0fd400b81bb0226075406781a905360c245a78abb16b22b5428b811f18c638c459c4309832e179428f81bb019e06e6763801103710c0e8298589203e1be433441b987ea174c20880c91df21be40dc85891c5a257a14dc3f50ba6104406484a913da0a6a180c197023f00dc76340cf8376179428f8197002e0434180811f00c2033c6404301832e06ec0808d2703aa0fd42e98e8505fe0a1614285fa85ff10342e9858518dd063620681d5031906ee2f2851f032e005c0dd81e70462047a17ec0771631047e1fa811f169e2a745a883d900a201d424b84ff00c2349c0838b391c762aea118c3f50ba6104406481cf13da08c215fc3f51d0a10342e9858505fa3c1c00c8c5e851f0fd474284af096210342e989ed051d06ee0f381bb032e0a8c0afc22500fe057a118c2bf0461079e0f3819685fb10342c28f0707221b3c27542318bf6358480f41bb832e0fd4742840d0bca147c2e9822313da17ec80f868702de1bfc15f80591a4e00440dd83f500b200940088d270bca147c20685d313da0afc2fd8e85203e1a1c36b84950c06397407a853b0462436c03a8af4846310341c783930ba60bb417e836b0fe22d043f183f904610bf61ec84bd05db146483341bb896609f42139062832f06ec0cb8017169506ee17689e51aa606ea176c1bb043635fa0ddc1bb081a082c690858b1fc505fe2f2851f02fd06ee81989e4832f0bf44f282ed00e2065c17e82ed00f62a4c32290471559065e17e89e505fa0bb40dd8071154e31d454d8fcf032d0bf681981ba85f701f45914231881a3c1c118839085e71c1c79884de85db06ec81989e503762e3c1768d53150d0bb68238645151906ee17982ed0376005c100c07d163106ee2e985e50a3e005c0dd8b5304020ba603d806083770ba42ca81ba85e7005c53e42ed802e0bae6988a7c85c332c403242df805210d404e42c587be0b120a7c14f1f290b3e03a806082830e840a042c59bb61fdc4f042c188724352154c64921b1063642087b301d904fe12c813e823f0fe41fe8bee802f0aa40c68017023e0a7a00bc37d0552005c17481bb8376425a154c18d171e0b0415482a5854a2a7a154c18d05522e3a160c37d00c201fc154822482c707e40b1429d887200bc210418d853a0632128ca19141a01f4500418d831a005c1be8250857f174c20883c501910ae67b98d1d1c190ade8178ca285673d242fb41d9886610bc3e1409d84b23dcc237809d0ee1058e2a58ea481c701f453d4017802e0aa407181b5002d038e1518e0901c505567b98d1d02a9038e0b185d3002e088c4fe820101c616540ec819794da0be454d41638ba6005c11189fd0402038c54f401781c6065c14f82b31d8e044c08c8101006e005c0b1807f163e146455a8acf02b62c5a00bc29f153e2af45ae801716750ace0cb829f01c60acc0b1807f03ce2a5a159c197053e))) (q (q (ReplayFast.packedGroup 6 0xfb439282210bf203fc4fb85690e6e27bc4fa420187da3d5c7fe41dd8446151c1f68f89203e3b7a0e7c2fb06e2103c4c641c9840229f208fc11f053d054e1378b2681af035c00b864b0c662c9a06bc01b02a6005c31980d683071ca439589f282df42fc4f785691ff9054e319801b002e349c125814f951601c455540ff839e35bc4e640d79a4e034e1548a8a8157352c123401b8036005c1368b5e8043006c5af801b056e2a1200dc3110036008406980ab0206143c00b811516ca1c24202863518421bd460540ab81a602ac14f40d380420fc400d850f062202ac392801701ae2cb419480d3022a2d94384840501fe00746968ec70022040c0ee8c110dea309207fc103002e07240b740d3804202ac188801b029e060c00b80d316c903a6207814281a70fc439280170e12035c59683290a1e034c29a82210636273c4ba80e90cce272416989c081a72cb41f887250e120ca428780ff0a6a005c11089cf01a6054c4b3418381ae005c5968b65003a1c2419483f10a1e1c9418a80170442273c65589750252060c612414f802e0c4400d8021048602ac5b2862d0e4a14d40a741c987e2282a0b7c28d029205bc7b08972829f005c06b8b2d16ca1c2419483f10a1e1c94110831b139e05bc0e4814f1721072603682f903f22fd41c98bdf01fe09320b7c28d029225d206bc725002e143c13e87090a6a0fc439282210df6407c80684cf13ee1a3439b81cf13ea0ce435a40218036143c18880ab0e4a005c29981c9165a0ca4010834301ae1b744e68d69052e273a06bccc90c6a3212010c24300360c440e48b2d065202ac39285330a1e005c01083f50442035c6648709139e32ec5f8814f8256053c4ba40d78e4a005c1fa822106ae2cb428783df092e1b747e087f10fc609f43848405124227dc26f8767053604ac2e586050c1217ec4f889b102de33b42078a9e8043090c00d831103922cb405580d716ba09a420287090a1e005c24b8fc10fe21f8c26f812502562a7c1208183004109061208e35161109a600b8cc917960904638806d1c6a2fe20e4c0ab0e4a14cc00d850f0622005c0e4828b04d21c2420282e707ea044c11089210c6a32140c68c0a85cf02ac0e4829e84d3143c00b8cc9191a36f424b80170226305c13482c4851731e431a8ca6839302ac39285330036143c1888017048607241fa811304420b9c38484051242040414582ef182a1bd461342ef86ae0f7c181877b18061ff47f542e7802e332460b90931d65072612180ab0e4a14cc00d850f0622005c14b827d05ce081c7f9872103910b9e20287250a66143c00b82070e4205345e18b91092e04ac4ba84df02921ff407e87f314062e6214bc70916c9090e1888b3a83930b9c17781cf13ed006e18880ab002e311c18c80ab062230d400d8dc903920a5c3928017188e0fc4110870904860c563928534848704541f88d2d180a2cb41218c2e8393072400d42978a0e30fa0e4c017188e18b46228315003a0a5c20781c88487090c85541c9947e28f40e4431b844226b200dc017188e006c18cc6351861006e62084970e4a14cc00d8017188e1014384831907ea088449083f51d8e00cc1818c048633005c6238315003a206c14b4315829a2e82188c64b062107762078e5510720b841068cab050202f46748247191616dc0ee4313803a206c53e4311856e02ac00b8633164e18cc1888cbb002e2a2a188c01706210b261648afc862318cc3929005059301d455542b78c6602ac00b82a980f62bf2136c633170102ae136863501550a2e7fa849f184d02ae14580ab04962c6a153d04b1cf90a668088554851718cc136c26d04f90a162838cc285073f7468e830e84db09b400b82a304df01f4545426d802e2c9c12580aa84d3150c0e040ab8546279415180aa831b125c18140ab8156063453f424384d23e3c1538424831b09b4055c2430e4a088c4fe80ab031a09bc5848b5f153e04440858abd165a07e41f18e8120f509f600b8b6484df2cec0c6c18d1aea16542f082f8831b005c0c64243848629fc1218b5f16ba090c59d8725044627f40558b09153e0904596850101ee2b5c0968e7d02122af2121c24304db005c3198a8a8487005c0389086848307e47e441d1961e07e45e340bf83a2090405f8c88815734bc055421f928609f20cbce17216e1b1c70d40bf8c6a334a055c9e50156065c05f86fb02f2176407c8ef4832f15840e988310d5e422c18840bf843e02ac12180bf0072065c19d8298832f40946b58017032d090e10f80ab04860cec6b390cf0349090e05f80ab002e091c6a581979ad2065a10fc0ab0ad63f6c36582ef0dfd066637d856d1c2e10f46c18e43059237a414181b904da087a0cbc52f084906363228633170902ae7a680aa81af0b8c3c9818d177102ae05583f11fa502ae697801701ae066405587ef1faa25f2055c01701561f842fc85430ada0afc0cb817f19b233545fd8bcd195215f402182e300560e647154197815617e42b6824304de0adc0cb426f802e18b45b242438bf2191460090dc81af34bc06b42418c5a191c64641d18c960aa43198c9481af2794142801704863e7c06b80bf82fe2d9a055cd2f1fae17e42b680ab076a0e2a055c5f90ab63f5c0558199002e07446958333017d07464f285f90ab615b47eb801701560d041998e8f076a0e3c7888240833f) (ReplayFast.packedGroup 6 0x2a12048cb8f002e2a241058df901222a1412dcdf7025f18fc0bf4091802e2a245368ecf0dbe010c1fe805113f627fc30183d9092e107431f8a810122185c22c825b0db6173c2e887df0fe604bc400827709b6097c75a4305860a0c540a74305860a2a2a18cc0dd1036349c18c89fd0646053c026832b00e22aa431d8aa686572a2c194c04d064f2a2431d8a868647005c0a743199a4e0c62190cacb15e6361455840b18a3202c218dc4ff1b190c66182831580e218a4554862f1c122a9a182d0370c5e0c12188c4ad21750c167048a8685f73dcc54a42f3881605aa173caa900e22a22047c40f0092322c1c883a91e220d3c30886651ed20324047836f0045022e220808a85a735647a840cb81961432152c209212e0064031404d854a10341d4838b00990a9620883a9219616141c5846108be0ddc30c8d650e3233ac6f585c4848f37e40cf404d87520134123400380060bc206ec2a505a60bcc06e82e7168a0bd6086816685cf18a417342f381ea2b4a169ccbb05a50bbe763803302390b9e1528cbb168e005c5a282d305ce2b4c24e810d16561b7c6cd8841160a0aec08381fb157209646c587bf05c90b9e1528cbb01ea0b4e54d82b780ea2bb2152c2a514f50aa63148b4500f6092c57642a580f601c45768a9b054a092c5a242a5a10a18a45a3429b83a63ee422e849a852f17647c5429587be0fd42ec81c10bfa150c36b8f3506d90a3636f828b87be153c75b82890faa0ef481c428987be3c7475b4285872e380a13ec1fd20b20772139c485013509c636e828884df04b40418bd5100a3a62067c3f9019d06a628281a884cf0e8421889d6840b08145c5425b892e0a52121c3fd07f22e4a0dbc1b7135e32f211dc77705b908be1c68f71045d08162468096836f06dc21a8439193906de6098431181d02fe36f8359093a06dc3b387db0fe202fa0e4c4ff092e0e5414e416f8a0a05ba0d1c4050fc6181c7fc416f88b20e6c1dc8359092e3ce43ed87fd0702182c26d40cf87fa2ff2000c001019e2c92000c0011a4e033c0d180cf02de089458d41a388d22c5a0b7c0011a4e05bc06780011636068c58b8183092e13fc14e81071569068e0878b1e8003000414f4183962e0e8458e4001800204440d1818307b605bc00080cf13ca20e458f8b1d024a04cc24b8acf021209d478d8f1e8347033c53b816f030600040678111009e0f6c0e48b1f163a042413a8f1f1cde1fc42f58ea68307033c58d4001819e05bc8108b1b00022c5c4f283eb16da18a40a9400194ee060c58d83db162a081458b89e5163e125c27f8f5d0fe21fe43ec8777163a18a402b8b27000220ec58c823b0c2d060e58d863b0345039e017808318aa1e3440c40cf8306033c07386570485039e073810f04cd090e0c180cf1675060e23484e30c8611a415280e708d2043c4f240e7819e039c5a2830501cf190c0678b3b08d2096c23482a5030605bc2348243092e2d6c27e86cd0576041c07a8abd1d16039a134c3850fee39320c1c469153e090c0c18269165a033c1378101161205bc3158407092e2d945ad8ad70bbe1614206843109fa04b430c82f31d6d09be5848b6703e20cfc1d6903f0472265a134c16f161209a45ad426d872e100a134c4311d6e1fdc09142438c86090a133c243019e01f48108a7a8487033c8108b3a819f349c067824304a301f4544424786ee1542121c643019d090607c8a708443141427f8b68819f2d8c0678182840331b412c8c1483cf0fa40278f870eda1dcc7538d1b0bd21d8a0eac3e907ca2f0a0e8cd27053d060e31e8b608247125c1f284fd0dbe12da067cd27019e279441d9034819f05bc14f80cf0ace27943e58251007a29fc5a583e903ee0d640c18b5d07d6360c0918abd16ca17342a6907a830729fc0fb83e9009e2d6c24b8e6f09fa075455e87f11eba099a067c29f02de033c4f2818314fe2d2c584802903a242041f4804f03aa07763b68f8683ab2d6c27e849708b20ffc3f18cdf09b640f45b241d196b62d2c22c83ff14fe0fa45848183157a39bc5ae81d502222cb412c81dd1ee607443b641dd88861ef4138898883ab14b401485430ac60444596827104b202742378f73131600244cd876c83a329fc1f4804f176a03e400a8ad7093e3a0466f8a9f1b8e2d920ddc0c516b5060e0f881f7175905be5908b5f00ee060c5af8d2702dd066621885111e6a38020cbcf530bd20d9a0c1cb4108d22a920b7c07d1509002e0058be681ff41745a040bf835a120425f40b981363a8c25f40ab803638243928017017e035c00d8d270172060c07f801b1a4e1bec59680170e4a35a40558601135605bc31681d082df088c2a3819881ff060c384801b1a4e02e41f68725002e03fc11087250e72075439e816f13f1060e00d8d270172035c3928017032e35a414280171a4e2f2c111854701560c8c0c1419781ae005c6698a630036349c05c82230a8e0fb4392820103ba110c2228edd165a1ac46618c170bee141c352856d03ce27cc63882711ec209640dd40b98e4a02e412182410e12035c3168bc7002e1c946b4801b07da0c6c05582f5165a065c7be42438e4a02e407fc01b002e03fa120c0d704f902ae39280ab0849060e00b8a630df62cb437b818318e207e44d586011331060e1f6856d04e639da07fc5f90ad20fb43928221048203fc4f781828483)) (q (ReplayFast.packedGroup 6 0x11c0048ec7002200cc75c90571569011e14f8009204200241b18183002e2c9c0e5804713ca036c1f886f10a5a029c58c8b2100120d8c58e83ad0a0a116411a89dc814f011c4f280db164203e4567849f14ee20e409280f9159e002458e8fc302162ad2023c00906c6060c58f8017164e011c59089e514ee005c5938b1d09fe0fec0278009086205bc16d8b191e962b3a023c3fb039627947718047008200241b18f471a822c640a2813b082628344fe852b1b1e3d4405382751c9a34643e68acf0fb239843e740a780120d8c0538b1d075a099a0d7c10d0327103c0c4c1af1071021e01c897d1be2098c043415d876a11344ec40cb9aa60182047c81b00c10026004808f1a4e2c5a047c009162e023c58f83eb053e05740c981890195072e3198b288327002459381930012023c58f8b25162e0fac31782330c662ca437890cc832700248204157901629942934155806e04642ec8155028638744b18156831312847f7818920a105764f2800982ba32ec0048a9b011e2cfc0ae810f056d057600489fd14f601c454d908502ba2d0c3178b4682bb01c454d807b15da284472d8b4700e20aa454d4091a0a60ed41a78091191501360c9900c8013349c047804d03d608848428b8f210a005c17382eb02ba01c40858a8f02ba01c40498aa50416366c54a8aa101f2116428281fd00e20fdc1ed8603152237f424f876d0ede16fc3f18e490396136c31f8009057a179c237415d94da024c5428a8102ba0902110c08f009a07ac11e822100c2034c00e81048443013404781eb047a093c110824b17110886047804d049e07ac11e825d04ee27f404781eb04420f741048fef01f238246f98f2f15c22dfc5888b331ee61db472483b916dd09761258b54849f07ac11e89fd049e18a45458a1f03ca097431d8b8484bb2c4c0fe80f915c608247f78b81093e0f6c7978b351ee61db472485cb04ba2b1c6be85bf024a0aec4ab806284bb361c6c185bd048a18fc1a38b8c849f29f4127863b16a507960f28de4849f03e456a82091fde2d4424f83db1be6042c5838abb03fa35f42df8125057601a403183cd12ad08f65c7814f13fa08f41738e09044109260388aa8847b18a40a741eb83d6349c3018a8300e227ac86d41eb9a4e2a0c038807b15462bd40f5824b16f107ae3148b7a809b349c02641e79976026657a8075154501364fe80991eea079c0268aa7002e18ec55441e780e2005c19440998132206c0f38e09154e18bc55541e783ce206c55441e7903641f204cc08f0132016c0f38b8f00e207aa110c6330c5e124c12e8b8683d72a2454581eb21710386041812d01c220145ea41eb8492254a0f3c07103c318a454541a590362e3a0ceca6d06262a2a050c22116e9026604c881b154502660388a8281230fc420780490942117c0ef80c90baa184473c8cf1196a1bdc2728091051e028413c80991eee069401f416b876a05aa0c9c40f0092067422f906f191505ae2aa852719160a0413f8e668123128422f84e503261bdc267401388160ea41c583a907d6102c17f816b06ea264400983091bd5023e0488b171a4e024404789e5053e2084048808f0197005c0658b24811f024458b8d2701222c9c04786291649023e0488b1713ca29dc59383fb07b227f414f808f03ba078477180110826283425a89fd0bb242ec2548ebb203a0fb415941e19e8e2c6477180410032004420983ed03be28342ec82f721762c042548ebb1d3e407408483931bfe2c542a08f730af638a43b6408f81222c5c4f28a77164e0fec59081e7159e023c1fd804f03c1023e27f829f096a395441c8125026e07ac13a8e9b011d07ae21580dc83cf0a7c53b804f07f604cc41c81e1963205bc58e41dd88260c420aac0370bb206c470e8e1e816b42ec07785ed1d2e02d206ec8391caa103c02490bb042e3da42f68eae819718fc000409181ba0c640488cbb012242140f080910196007406940cb83c202444fe815501ee07740f580cb1712079c8468b8083cf2b8c50f81e703ca2c4a0f3c4ff005207f40f340cba11a0cec25a80cb16e107ae04889fd03d642341ac821115ba286c5bf823d03ca2c3211ec02904f908461fb804f02de18a45b741eb8122423419d8091096a07ac5b580cb8196082411e82a51c1205f484d8d29056a1ed41d9852f08f507ae1fb804f02de13fc25a8209040e382484d872113d20ecc5b9852f13cd0776545903714e228041f681dd150a3fbc0a282112172157c12741dd80a60fdc0f5415583c2024412f82e9009e0d6404882091bca3fbc80b8155166a2c0c01482fb16663cfc0fe81dc85f7092c048415584123fbc6f283d90496091c36f8629162605545c042e9951629e4538805306b208247f78a850a7209de1258a8884bf024412dc133041201a403183cd1d81091e02783f717122dfc0b78b6e83d705bc54041e18122421453e8b5705d20244125862916a904be09982a48123349c182809105d604bc28b84ff02fe078403880c7154907860638a84825f2e3c00b860307b204bc0388a91155212740f582af033d04be0f080171512031c09741e194e229b4542815d150102461828091171e01c4123851709fe07840bf4247802e01c45548b8f048e096c5524247802e01c4554860307b2125c12381eb9eba1fe43bb81eb05f5024653e8b8f0122145c27f817f1bee) (ReplayFast.packedGroup 6 0x1445448a71093a18a454581631b3605a20b1c51108620f5c1ab80310a9e065a0a7c11101ee058c00b833b07ae0d8c0b5812d825a053a0b5c017053205aa0b1c0171e8e053c19d83d7025b04240c180ed950629c457f8a6e80c72b8c5bd8d19158d01665708b791a322b12023c033008e018c0768059020604b202cc059025b018403d8b8f14fa007484280d281db00cc023806301da040c0d240ed8066011c03181a500b30fcc65d820300b2017c00a8ddd0259033e03a8a8f06d22a82047c0f115e5018e0238033011e079c0478063008e00cc00480cf197603ec00b805f07ae05bc03a8a99151e1b7c0cc8aa0819f058c65d82c9019e03ec0b982ed07ea03b45498af7156201440c6416381f632ec164816302e718a402f416f87ae2bac55886df03322bca0b1c3f50bb2267c030821301db01d40764161838a2d52076ca8f005e10e414a408f808e023c01940c195ea01ec5414063808e00cc0048063011e32ec08d809905de0bb402f816107460e5477881ad0c521fc41648d011082030407680ca82c332ec08d8ef10c5205840d682c90fe2366c4208d0115ce2a54076c2bb1ed5032e5538d53153903060658af8811f2e3c842808f0626034a031c0470066018c65d80c101da04b402f40ed8822210467e80ec825b18a4164411b959601d454840c180c6011c1774063808e00cc0048063171e00241d1839300660d8c02d80c11a0a2a1c7b3819c818300cc047c07b011d018e03180c102362a22060c0df0c41018e5c78413212e00646834047808e03e403140ad950a06fc5bf4063808e043c019800900c605bc125819e80c70304019800900c606fc056817f037e29b45428a750c522a2c54085e504da29f46a98326815b06fc314817280c7030402380330012018c83880090066011c0608063072a02b45aa881b049102b6019824b0bc20022031c06315120fc40568a8d01cf1bc47e940ad86c60082031c10b00c637947798c7f05f202b4322909c80c70f5c1ab80e70496206c1048b1115c22dfc562900f03f23dcc24f8d7d0eda16fc0928ff90576018c2e5895681cf0be40b189a281830304023810f008e00cc004816f002e039c0cf40c1808e043c0048033025a03020bfcd9b03c104b60df811b8c52046a060c047021e0302091c393049a1a0a073c3f11e8e36248288fef0826051418f81df1af62692060c04700660024060810b158a039c5888de505cd039e54483d71ee61dc43e88e0116dd030602380db0942005c0a780ad0c6605fa023c033001203040738b2f008e2cc427f81230452288c0838ab6808f039c0608047024703d45684047806603040738b2f008e2ccc004849d04520f5c1ab8107156e10e40918b030d9a366c15d8b351b161e5c16e4123893a0d5c1448eb7167a1f3406390591669039e0608047006600240e580f502462dd456d8b79093e0fe41eb835719762a8c083812d158200bc07380831c662ddc2e68b7b044e354c0218b4e8247048c36f83571976041c0f583a3072a07345488add15be2b5402885391aa62b8a0e6c39507460f5c31481cd158e2b0c6a98aba83d7041c31481eb155e09a456e41eb8dbe0f5c0e68ac71b36058455941cb818203d40238009006603040e58b7903d62dec063863f16f907ae0238009006603040e5862916f1072e09181cb07420e541d186df07ae041c3148abf039a2b8c56f8d5315a9073621c849d051212fc3f88d011b260aec42086cd1625072e31483d7020e18fc0e58f2715c6031c57241cb958e031c564412386c62fac57090e320e503060238033001204bc0b780c1039607ac0e68a6d150a090c028907115122a0424b84ff0dbe0f5c1ab843102460efc2f38f4483d7096c01941cb82de0f5c079908d03962a2453786df03322a020e5c363037e2fac63f416f999a29e2060c0090066011c097836306ae03040b781cb074607345448a711a0a2a1454380530a72354c54541cd837e09220e5c35718fe2a245388a8500a614e40b08a8b1b3643220b7c0090066011c09780c106ae05bc5448a71150a014c29c8173a10a2a2a0b7c0090066011c09780c1037e05bc8428b8882df002401981bf0c06206c1238b54825f2a0c0df8b7881834234060411b9516031c31f8a8c81830d8c0608beb037e41c2060cc7f151229c45368a8100a60ff40b7404785420024019804720e2011c12585e0808f072c02380c1039a2a0c542849709fe0a740798a6e818304bc0e540478396005c1eb80f3026a42340a7819f039a2a0c53784390c662a341a3852b02e6030408d825914ea3f2c3178046839b005c0e641cb83d62a0c538824b039507ae00b824b039b060c0a741cb9502127400b8a8b028218cc3178031151a011c6e58a74830718bc17c40a7868e14ac76d8fc50399011e17c8a868067011c01980a702062b3a053c033008e00240538ae9022a2ad41b48b1c814f011c087803380120d8c0c18009006611a41128047014e00240198469044a2c7c1eb81cb156a083c71841cb801200cc2348225020e011a0b7c4310a2212741eb83570dbe0efc2f38f54806700241b1818302de2ad40198b210012011c58f82a31d662ba20b7cec9008d00ce023800906c600cc112810d020e2c5455a8183163e002402390e3014f03d45674033808e00241b180a7159e060c01940a7882612b40d84033963e)))) (q (q (ReplayFast.packedGroup 6 0x2c60038b66815f001c5ad40ad800e285a050c00718c902760038c588133001c5844095800e31b2048c0071759023e0038a9e80ff001c5a5407d800e2d8203dc007167501de0038b5c80eb001c58d4071800e2bc2032c00714fd018e0038bc2804707a471b802280c31e047c9401184b20042005c0c50015017e12c849d00b3020c05c405387e605b2023c1d9108900ce0bc822c804b10d47b987710efe1db43ec87750f3a09640fc8029013a04fc04d8599190500460418273012900260a382191969001e00380090c860044003800900fa2a246938b4480230044003800900fe018415180070012005c31b8052802300946938011000e0024111847c804b00440038bf7001100460128007168a349c00840258022349c0088007001206bc32b40118a3e001c0048251004a005c024840f2036001c0048223217600cc70c81cf094a128c755900d00220a7c03e847f00ca01ec06b8a8c8067009400b8049081e001c004822300660a7c0328f4702660372008c049081e004200ac5d907da07a42ff80151e924072019c40f21760ea464585ed1071009600380e3001100866cb82fe802302d465a4007800e01dc0038063059e011c008811900410046003805b004a026400883a1004a017c0034011800e01dc0038075004a011c0088113156239343e98d1b02020c82012c00700ee018a008c00700b600945c740078022001c11184690c862aa2003c04700e20464003805900e2018c0238033011e2a4c5518aa502262a3c75981c90746032a047c4151b2a339c02281010342052a003c0710066001c65d8aaa80b3011c019807100c6044c08c808f19762a745518a8f072a084c02c408f811e011c01980710232044c0318f7515262a8c7e78a8f0a3201667188058811f011c03881190226018c003808f158e2dec080837d0426056c571408f96ae2aac849804902023ae4089811915c60494563901516f501c60318033000e06d406940078c6e001a02fc07515e5016616581c6800f001c0238101000e011c08c811300c60fec301801106ae016402d807500be026408d80ad1562173424e82fd0fe2106c18740598c52001c01980470232044c031860300222bec5548161158a2de45708519054d001e00880252042001c1118020804b004402c82232041004600b8011004a014c047807116f5023e00b8011004a014c5ab8395011e0184109807f008e044c56381011c622b8a047c017002200940298b57072a0f5c0868107166a2b1c79380f515c5014e0a9822300c6034a012c05300220094038c119008e01fc087806080a70044012805300e2018403f8101008d01c602980f50049014e01283f5002201c4030807500fe00cc023811300a600741ca81951546046c1098e3080a7005c0089013169e2b5455d821300a61274181407185ea00960088025000f018414f8b8f000e0412012c63700b1004600b8011004a2aac03b8063059100960088071002e016c0248025022604345638afd00fe046441c90db024a040428c8e7d15c50096207818900e1004603880110232011c111802502be103c008807107ea17640a18103094a2542012c011021e01c2008c637004a01c4023811300c60fec1fa83630a6211340508011074203fc5b48abf092e10e448083028023009403880470226018c0198101011e0044067811a80233b1c0088101002e103c72a883905c2083405e8ce9071a39140e04025806601c476380250022011c080811300c60fd42f2851f06c6024408d8099019e12740a08af28123102c0dc8017128a20e40a2831d04fe0ce47af83b520a605ec64584ed0191023e57a8ab1159602c471840718042088c00b807102a501ee29686f1026e2a142f2851f002e050c10b8dcf094a03bc6c78eef0eb60ab40d48a8080e318dc010404d9fb625f46c88df102fa0c5c148402180c6011c0198009009a01c45c7802100f63dd40478afa80432e3c1b1809100423312048c0171e86055c2f14071971e016c7ba819c809b018c0238033001227f40388b8f009a3dd45c7805b033a1884047c0df0742023c849404d86c62e3c00b901b009a0242056cafd1596416457d407180c6002405689fd001200cc023806300e202bc07680c120b62e3a076ca8301be2de2060cb8f00b620e40ce812501be2bec5b78d9915c101c603880ad874241c403d8af280e3005c205836300e22e3c80d8049028a0c746f68ff11df60ce401f8f5f076a08ba038c0c101622e3c00b840b06c6406c0248e551072051418e8ded1df60ce41308f5f076a414c1c68cf31e22117c2328f3b1342278c4de826703162c2a031c047021a016602389fd001200cc02c811101ee04b4050903f06760f5c0318109022e03b4038812f1545018e09680a1207e0cec1eb8357015a005c0848063022e04bc5ba8b6915822b6c5a78e01093e11640d187cc825f053c80b8140815b04b409780ad02c62a24314832701b22a2a0b1c1bf210a2e241088b54825b03dc81f833b07ae42340b180170259058e63f816b1501053e5a68abf02b62b6202cc047006627f4004810d00b1028618d80a080b301641d090710d0601c414c8aa080b304440a7812f06760f5c0b780ad07f2125c02c8c7f151229b45408051064e058c418816880b30cec7a5810900b206fc076416f9e8e31fc54080f702d704bc63f8a6d07fa) (q (ReplayFast.packedGroup 6 0x54402d80a700aa003c042808d00a2008c03d81170862125c27e802b007210847bd8682819b008c028808d014e054402d8055010a003c7ed811709fa0334161807b024303b451180c0819b13f424b807b005610c421083930536066a01bc0370bb208ac0af81db0199029e02882a300c90236046805b02a205bc02a89e4811b01dc0858077014e02340a8805b02de0154007805102460f8c0768e530f9a34047398194814f008c08b408d82a2016c0b78055029901460b6808d025a054402a816f0046045c27e83df08620d5c02885cd1dda1b7c053408d809605b2037c17f00c9008e011810d00460a84096808d00dd029e0868140811b008c0468091820e03b2046c151004601540b7802f00ba03d4060406f8046012e693807a80470194037815100b60194042800f13fa05540b6802313ca15842ca82f903a6126c1c981771b7e3ee42e28e430fca1f5c1c68e63055a161c7da402380b627940a8805b010a066c0aa8065001e02442188f5b0f9a34040b680231fb60aec09f81091b2603b2011c15100b602140cd815500ca27f4007809108623d6c3e687d905f205ec0b687d31a36340425a83b50c06050415f840b1ee217647ed897d062e023401c80f30182127413880230162012c053408d9fb6052c1da819b089a0484163808d1eca05742fc862d0b42168c05889db12fe1bac35b416d82a2016c032808502fe27920aac15100b60536042807a826b0e0c0aa413383f60a3207ec3ff1a1d038624e8e8a817f0f7c14240ab83c6079204dc4d10155024603d819b13ca0be463f8091021601da048c3e301da01dc1d28e190f9a05cc03f405d8b9a10c41ef83570812014424e82fd010601743b387830fe20812010c4a10041022e0d38e4b035502164f2800f1be6003c135817d00c901761f282dc80870f9c15c40158ad21124805400f801e3ab4099400f801e2792009c06f00e9003e0098065001e021400a817f02120f9c0148141007e1dc43b987d11a3601ec218836d0a8617e407986d71eda030200ac065010a088c4fe8013001e010c00a805d0856378a02ec109005205040fc803f0eea1dcc27b8d1b00760f9c03e812d0752173436f85f30a860de421684bf077603cc045401582120f9c0a08625007e1dcc68d814b025a0fb400a85d9022e125c27e8eeb0979010e11189fd00ba010c03f809100fa052c762409186b200a409681fd01fa022e1f380c1093a08ec02b404380ba0afc0a083e700fa3824021840900a204b42e680bf010303cc060405d80fe05ec3ed876f007e04240a0403f87ce3dca00ac3ed01160bcc7559002802734cc048400f801e0534099400f93ca01946ab822313fa01940ad8015002634cc042808101c2382401f82070bb210d42ca814b00f603dc1ab82f9031a0304168849d01064044747800f012e026c2468282801f020c24e80510efa1c146808f23004601740ba800e813710d404b809b091a062c162401f9a3a007a070c43507ce050416f81f904b2150c704844d130e42c42fc4081810205fc6a783e703fa3f743b887730eee1dfc68d80e1026a04fe07b80c0826b10d424e808305ba12e404b848d113103867ee876d07ce01441d4807f19be03dc24e80c0810310d41f38141004a07e412c87750ee239bc3e0877f1f26026c0608081025a045c25686df026a3a4c1724085802601da00fc4c1076e12ea00ac9e50026088c4fe80651a6605b46f180ed00ee005400f833b033601ec07b8d190181007e21a844d07ce056c0a0802505be07e412c87750ee21e743bf813f0b4a261c00f89a8802b005407640259ee6050200ac3ed07ce10d4012814b0bb202140a080f71f160304058849d0a2612e407087f1022e34042058d931cd20aec2548ebb002902161f382df0a86400a012c3ed07ce1024042807f004a17640a08f8b031105b684c812c8027004c073c10b00e1004e4f28183002603b40b6814d02fe165403d82f901ce40fa0bfc12d037e01ea009c16d1aae060c704816d044627f40c18d33029a353c00981fd07d2045c74081948027056c009819903fa0fa407c8dfd01821dc4041877f032e09640bf84870135066607c82bf03fa0fa46fe87710efe1db43ec89950182020c0cb825902fe11cc04d418d872e0be20c1c16d1bc606340c1419782220502073c3f11c32039c08b80b10a0e09bc0cac0f9018106361f880e7031318b4058418382da05f60be8de282ff00a43ff417d8c4a04b20b9c7d902f505ae12c87710efe3e4a0b3c16f02e6349c0b340c5818a2c14559802f160a2acc586816b1599059e08181150232059a095c12b00f5059e04c80ed02ce01ec096812b825603020b0c16101d903160628ab282573cac3c08252819f04ac06740e585aa03920bdc39f1ef105ce0b78151171d002e0fd800a82df01dc0b6c071021e01920b5c43701063a347418818800f001c0db4169800e0752042c0070109058e003820082c3001c0dd415f800e070a0adc007047d055e0038ffa82a7001c509414f800e28520a5c007143105060038b2c826f001c5e44133800e2e82097c0070a4504b60038b628237001c63c4117800e2d7a082c007193d03fe0038c0e81df001c60a40ed800e2af2071c007181503760038b6481af001c61840d3800e308a067c0071851032e0038c268183001c56b40bd800e308205ac00718d1) (ReplayFast.packedGroup 6 0x3b4096814b022e02ac73781fd0131001e079824b0026019406e804f04123fbc80b881b025a052c03f8cdf01561db47e38098800b01dc03a80af000a001c23481d11f2e2d12003c00701ae00440068db71a4e038c08d8015020202f2003c11f1c5e01c40088007001900561298ea31f79001e003844d0a2a03540b089590a6e0a5c1fa806480230034089829e801b01d4008801500e9001e003800c802b0054038814102c20a7c06a83250a2a008c6978d2701da026422683ad02ee10d40f6899c80470e0c0a0840f203606c408e84ad0a62252c4a08e1f01d60d0c375894705ae259200acec9053d0046096862b01b900160028011148a04340314011800a004408680648023004400280af021204b403a80dd01da07dc7378117027604fc0fb8fdd0eda0f9c027849d19be0022008c005021a019400280af002204247a783e701da01ec01384351fb603dc15d80c11b26038404187910efe1f4404b848d1ca5004603a83e7000a0b2c0a880af0212056c04c80ed03de10d47ee8e6f0eda1dc43b98d010efe346c09f849d010616fc79184bf012e0c1c35f80c30f3204c2004c83900fd001600280dd00ea18ac0964005815e00146978065148a050400480750296053c07681f31cde045c017814100ea07cc076814f029634bc03d9009072605dc0cd8c8b0a4e395422f84610b063f6c6e780891c4900260a08075001201fc41e826b00f500260a7814b005e00e412a901b009225f4043856119e6414a002c0dd015e001404c807700120504008806500ea01fc07680f503da10d4016825901823e4c38287d3017e00dc03d4011820e0192004c19300c90016057800501322914014814103f2002401f87710efe0044076843504b239bc7c9811703ba0302008c14f029600fc3b98d1b07ce17641f680150046157c805842d0882010c08b841303661254008402380ea18c403e40118abe402c2168e3f080100260bb8009012a027405a883d0141002652281f9004601ea002c0990bb2050405781f900120fb4002801100ee0304076899f1cde045a008c029028201dc076803f086a05aa002c42b02be020420790bb092a0fb402480af00ee00147718116800b00fc3b98d1b0eda34043ba879d005207e427e80430ec610b46fd8543000a03940c84009828202bc1718009004a1dc43b9877f1a3600447a580c0802301ec014807701da00445c540098102103c02480af0012057c0ed819b076a149c7b8809f02ca019c49e89811e22121479d897e80130504171807b1ee61dcc68d81f9009201dc0a7849d04e210c478980b11af212fc82e852b07261b5c83c80091916085c2308300805f385c2b6803d1e9e05e40458039010e0114026402b809601d2005c14100f207d404e4003815e000c06e80170015008e2188d78801704b4011800b0122002c011802b005e00c404c810f00ee01540a086df07ca0fbc208802d086a09640b881850182125402c403180aa0fbc019402f801600c4011807b005e02640f8805b021e050403b86df08620a2a017c00b0062008c02d8107021e01dc0a086df00f610c401a83e101da00bc31e807d01ea030424e90e301060e4c0bb82c10172340c2a182570355016e0118055821a002a018c0231a4e002c01180751b36041c0868141021e03d401883e50dbe026402a80ff01a600b421a805e80ab001c0994031820a03bc0b180950196001c01880611e5500063208000805700ac69380228057008c005802b00aa01ec08b807709fa041c0904055801603d4011402b8046043c00540238046353c09b402380b6279402a802b0046002c032804b012601dc06380b10db2144c00f80ed01e603047c18df30ff202643bb80291f0d007e21a801f1fb9015602d89e500aa031c015405580da01f2015c12d13be019402a802300ba045c27e8497001637cc04c802b055e050202ec07d00ba01b631c80b080bb411c005405580ee01940058055021603b202ac00b07d2045c07c80c11d02012e0fe804a805700fc68e8f5c8047016c4f2806502fe002e0058070801f129c064400b8046005c039802300560ac4029802b05620454005802b056204b41f98363020603b4696812b0189002e01582b1022a0ac403d816101aa00ac1f9805b0232050402a8103025a052400781170a1224ec0ab80ed09921e543c88e870f3a1dfc69685430016026202ac053005701d4036802b00ee000c218806501ba0154042812d02260172042c4310a2a0d8c06a844d02c214c44ac4055886204b402a805d828204cc0254055822610c428a836301aa11340b08959018e14da028c3c70bba176c6ff837a805700ac03d404b9b360262015c06d1a4e0192011c00301b9004e25a83e702d204da007c127019d000e001806d0095003621a80fe8007004c011840900ca014421883df00961454001800f07ea03ec060800d1b76172c7138682801f000c025851507be10c4204812d0b9a00340154003809610c425a8363001e113407680d502c224fc69784310a2a2564017812d00ba030408081410dbe000c4ae82d9031e2522028c0650026419403b40138046003c0328013086201c428a80990062014414a812c80a30f7c20485cd1d6e00343e980c11a360bc408081408097003c038402b81f60302006c127001a4112011c04b00c9004e02d816700ed003e0538013019a))) (q (q (ReplayFast.packedGroup 5 0x26400a807520ca0194009812d0022037c7ba8176802700540098074802b000c0a8800d00f6088c2348001013234bc011400d801a052c0a7800700020264001801504f600547ba8002802b000404c800707d6000c0068d2d002100360a881d08003001c00a8075001a04b400c80010c56014c06e401982a20a7c00ac00319760052006c00302a2005c00c84a7003a03a4006401d80320544081829e8033004c060801701ba02bc001818101b6045c2848405003201fc3c78459072605dc26e8d8701d90066060800301b6045c09480af0a12052c0a8840f028600640ed815f003a17b464583b5026a0a7a00ec4c312d50066001840f028617640a5814f172e15246ea4013802e000c0a8881b001900062f280008007000c047400580060012003c003011e001c03d801308d232ec0378071002b421400840138006004a004c1250011001e0018007025a004e00b8004800f001c08b8077002603b46938065002a05040ff8e6f015d0056001801301da01dc0038d2700ca009c1f28117092e052c0478015018200643b6805703ee07f403a80990096206c055800c8033000c027808f1a0238546c58125057620e4413807f19be037200ac00300ee001c0098d2700ca013c1f280ed022e125c04782c3002a01fc00e8fdd0eda337c06e8da3003239aa00ec003011e07dc6d2820900e90056001808f1072206c1664013800601dc00380050026000c819808e8027045c057807f0006005c09684fd092e023c00a87f1002601940898f5d0281004e001808f002e04b430180ad02a6367404c802903fa013c1f2801300ad005610d85df07fe116427e8415092e1f643f180fd09b60494383806b0c4601046d9401387fe11641f284fd092e1db43b987e31d4e346c07e84db0b9e17447068679097a0c340238efe800f000c00280071a4e02bc03b80ed00ca005400980b0802b005c09686d90a261904015801e8027000c047814b029e004c10d801480270874209821519fe3dd419a806919ba14f41228ea103ae1642003c0030296023c0a7803b000e004c10e801d053e085467f8f75066a337429e824500a216c42c8402384460a7a00ec21d082604ec295813905a500567f7829e8027000c04783ef02262db2003c0af002e01dc05885130026019408385370006023c083807100ee04b405886d91976044c03a8343037a001a009c003011e086c0098003011e086c03b80b1002e04b41f284131da2012c6cd8071013200a402b87731a36099482480c080273fbc21d40078e022732002c08f00ee001465d8005015e001c006881b0009004607880dc801b037400e807e800f001c125908d00ca) (ReplayFast.packedGroup 4 0x208482880048017053c00a813b0a5613cc4108413003a001405784a1021e04f48468023030e002c00c8f8f003e087c0858cb8803f02dc1558c4a8033006400a841302762084002810f211a008c0c3800b0282007c250813d0a56367c00e872509a21d0400284b5015e05440598231021602a4266812f1286203467c8cf70ed20a4c010809d01c6056412c8984804308e411b85728033104c09d8821000a128409e852b09e60d1400c401fa11a0054209813b104200140878023030e002c39284b502a2134400f812f100e20bc250813d015e007429584f300423d1c05b8fd912da00940688c4a804b33e433a8969186625c2010c13b082624e40858485091e25b44b880211459008e41081110009007e2098821000a04ec08780150a5604440c3896f0017002c23c4019828a312a00ac01d002a006400f84230896042c228401f802a00747a38fd9027614ac27984130cba3d4200cc01d002a04ec29584f3082600f400c8d9f0ade1c447a38423017635ec1438045146d005600e813b0a56208400f803d09e6104c00284a10ade0fac00a845f04aa06ca00fc13b0a5613cc41080050a7e01ec0558468803b14ac09d8ee90033208400240159dc2374a006c71d028e0032009c00100e1004621b80ae801b0c7c0344001801a01ec00380030002)) (q (ReplayFast.packedGroup 3 0x40734011801a04b40038003000201c40088347212900460058065001a0004038817f07d6000c0a780050022105406c8f7519ce085410e80a51495004684880b0800b0014009400d8026001c00685d9061500360068099029e052c0018005016200bc00d400d800e000403881110282002c032800d00f60f8c00a807503de00040388029000e03e40858057018203b43b882590efe00447c9400d800201c4003800d0abe001408b83f1219a1bc405884cb0135005600080710496000a006c013002e037403e8003049618c403a400b800e043c009400580063d1c4108005002a3624005882108260514702800c802b) (ReplayFast.packedGroup 2 0x28011001a002c001800700ca04b408b807508d20fa40fb807b07d6000406e8415002603b42ef8009001e0302004c49f1afa028c2df4001800e004400680030016019403a812d03ee0fa40008071000a045c2e680f90182004c076854d1afa0d640044013800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24799 : (runProg 6 (evenMask 217) (s24799,get4 s24799 0) p24799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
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
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h56 h68 h78 h85 h86 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R (R Z5956 u4 4) u68 68),Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z7172,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2805 u86 86) u120 120)⟩,⟨⟨Z406,Z4272,Z406,Z406⟩,⟨(R u91 Z1381 91),(R (R (R Z6724 u4 4) u68 68) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2234,(R Z7653 u108 108),Z2234,Z2234⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z705 78),Z4593,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1559 27),(R (R Z6794 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2438,Z3208⟩,⟨⟨Z883,Z5375,Z883,Z883⟩,⟨Z1786,(R (R Z6876 u4 4) u68 68),Z1786,Z1786⟩,Z2621,Z3417⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1199,Z6044,Z1199,Z1199⟩,⟨(R u57 Z2067 57),(R Z7335 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u78 Z492 78),(R Z4348 u86 86),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u27 Z1401 27),(R (R (R Z6741 u4 4) u68 68) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R Z7743 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z722 78),Z4669,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1598 91),(R (R Z6824 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2455,Z3262⟩,⟨⟨Z929,(R Z5466 u86 86),Z929,Z929⟩,⟨Z1829,(R Z6938 u104 104),Z1829,Z1829⟩,(R u56 Z2658 56),Z3509⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z6394,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2152,(R Z7462 u104 104),Z2152,Z2152⟩,(R u56 Z2874 56)⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u85 Z1475 85),(R (R Z6758 u4 4) u68 68),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2355 u14 14),(R (R Z7800 u104 104) u108 108),(R Z2355 u14 14),(R Z2355 u14 14)⟩,(R u57 Z3116 57)⟩,⟨⟨Z763,(R Z4959 u86 86),Z763,Z763⟩,⟨Z1649,(R (R Z6843 u4 4) u68 68),Z1649,Z1649⟩,Z2537,Z3283⟩,⟨⟨Z989,Z5637,Z989,Z989⟩,⟨(R u101 Z1889 101),(R (R Z7009 u104 104) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2694 u120 120),Z3603⟩⟩,⟨⟨⟨Z326,Z4120,Z326,Z326⟩,⟨Z1345,(R Z6616 u104 104),Z1345,Z1345⟩,⟨Z2214,Z7512,Z2214,Z2214⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z640 u14 14),Z4524,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1523 u14 14),(R (R Z6776 u4 4) u68 68),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2411,Z7836,Z2411,Z2411⟩,Z3186⟩,⟨⟨(R u78 Z804 78),Z5033,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2580,(R Z3316 u120 120)⟩,⟨⟨(R Z1041 u68 68),Z5766,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1911 37),Z7091,(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u101 (R u85 Z2745 85) 101),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1177 85),(R (R Z5972 u4 4) u68 68),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),Z7212,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1387 91),(R (R Z6728 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2239,(R Z7663 u104 104),Z2239,Z2239⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z709 78),Z4612,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1566 27),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2442,Z3219⟩,⟨⟨Z898,(R Z5435 u86 86),Z898,Z898⟩,⟨Z1799,(R (R Z6881 u4 4) u68 68),Z1799,Z1799⟩,Z2632,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1208 56),(R Z6072 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2106 121),(R Z7372 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u78 Z504 78),Z4372,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u91 Z1422 91),(R (R Z6745 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R Z7747 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3074⟩,⟨⟨Z728,Z4688,Z728,Z728⟩,⟨Z1622,(R (R Z6828 u4 4) u68 68),Z1622,Z1622⟩,Z2465,(R u56 Z3266 56)⟩,⟨⟨Z933,(R Z5478 u86 86),Z933,Z933⟩,⟨Z1847,Z6948,Z1847,Z1847⟩,(R u56 Z2665 56),Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6488,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2163,(R Z7467 u104 104),Z2163,Z2163⟩,(R u56 Z2878 56)⟩,⟨⟨Z588,Z4464,Z588,Z588⟩,⟨Z1496,(R (R Z6763 u4 4) u68 68),Z1496,Z1496⟩,⟨(R u78 Z2368 78),(R Z7806 u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u121 Z3137 121)⟩,⟨⟨Z772,Z5003,Z772,Z772⟩,⟨Z1653,(R (R Z6847 u4 4) u68 68),Z1653,Z1653⟩,Z2554,Z3294⟩,⟨⟨(R Z1014 u4 4),Z5692,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1894 101),(R Z7013 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2699 u120 120),Z3619⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4220,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1354,Z6668,Z1354,Z1354⟩,⟨(R Z2221 u108 108),(R Z7531 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z647 78),Z4544,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1530,(R (R Z6781 u4 4) u68 68),Z1530,Z1530⟩,Z2418,Z3193⟩,⟨⟨Z813,(R Z5193 u86 86),Z813,Z813⟩,⟨Z1734,(R (R (R Z6863 u4 4) u68 68) u108 108),Z1734,Z1734⟩,Z2584,Z3339⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5789,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1915 37),Z7116,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u56 Z2755 56),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,(R (R Z5992 u4 4) u68 68),Z1182,Z1182⟩,⟨(R u101 Z1998 101),(R Z7257 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2845⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨(R u91 Z1393 91),(R (R Z6732 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2243,(R Z7670 u108 108),Z2243,Z2243⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z713 78),Z4628,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u91 Z1584 91),(R (R Z6803 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2446,Z3240⟩,⟨⟨Z906,(R Z5443 u86 86),Z906,Z906⟩,⟨Z1817,(R Z6893 u104 104),Z1817,Z1817⟩,Z2644,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z6100,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2128,(R Z7426 u104 104),Z2128,Z2128⟩,(R u56 Z2866 56)⟩,⟨⟨(R u27 Z528 27),Z4412,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1426 91),(R (R Z6749 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),(R Z7770 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z749,Z4708,Z749,Z749⟩,⟨Z1635,(R (R Z6834 u4 4) u68 68),Z1635,Z1635⟩,(R (R Z2483 u104 104) u108 108),(R u56 Z3272 56)⟩,⟨⟨(R u27 Z941 27),Z5571,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6971,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2677,Z3568⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4080,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6538 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2167 u108 108),Z7478,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u56 Z2885 56)⟩,⟨⟨Z603,Z4484,Z603,Z603⟩,⟨Z1504,(R (R Z6768 u4 4) u68 68),Z1504,Z1504⟩,⟨Z2382,(R Z7812 u104 104),Z2382,Z2382⟩,(R u121 Z3144 121)⟩,⟨⟨Z777,Z5014,Z777,Z777⟩,⟨Z1657,(R (R Z6851 u4 4) u68 68),Z1657,Z1657⟩,Z2563,Z3303⟩,⟨⟨Z1026,Z5750,Z1026,Z1026⟩,⟨(R u101 Z1899 101),Z7032,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u37 Z2708 37),Z3635⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4236,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1358,(R (R Z6715 u4 4) u68 68),Z1358,Z1358⟩,⟨Z2226,(R Z7544 u104 104),Z2226,Z2226⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z670 u69 69),Z4560,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u78 Z1538 78),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2430,Z3198⟩,⟨⟨Z822,(R Z5219 u86 86),Z822,Z822⟩,⟨Z1752,(R (R (R Z6867 u4 4) u68 68) u108 108),Z1752,Z1752⟩,Z2588,Z3375⟩,⟨⟨Z1108,Z5846,Z1108,Z1108⟩,⟨(R u101 Z1939 101),(R Z7146 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u56 Z2768 56),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1188 85),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u56 (R u8 Z2027 8) 56),(R Z7271 u104 104),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,(R Z2853 u120 120)⟩,⟨⟨(R Z482 u14 14),(R Z4331 u86 86),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u27 Z1397 27),(R (R Z6737 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),(R Z7734 u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u78 Z717 78),Z4652,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1591 91),(R (R Z6820 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2450,Z3251⟩,⟨⟨Z913,(R Z5457 u86 86),Z913,Z913⟩,⟨Z1821,(R Z6909 u104 104),Z1821,Z1821⟩,Z2651,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z6288,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2135,Z7449,Z2135,Z2135⟩,(R u56 Z2870 56)⟩,⟨⟨(R u91 Z550 91),Z4428,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R (R Z6754 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u14 14),(R Z7781 u108 108),(R Z2351 u14 14),(R Z2351 u14 14)⟩,(R Z3103 u108 108)⟩,⟨⟨Z758,(R Z4922 u86 86),Z758,Z758⟩,⟨Z1643,(R (R Z6839 u4 4) u68 68),Z1643,Z1643⟩,(R u57 Z2490 57),(R u56 Z3278 56)⟩,⟨⟨(R u91 Z971 91),Z5601,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R Z6993 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2687,Z3591⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4096,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1324,Z6564,Z1324,Z1324⟩,⟨Z2175,(R Z7504 u104 104),Z2175,Z2175⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4508,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1511,(R (R (R Z6772 u4 4) u68 68) u108 108),Z1511,Z1511⟩,⟨Z2401,(R Z7817 u104 104),Z2401,Z2401⟩,Z3172⟩,⟨⟨Z787,Z5022,Z787,Z787⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6855 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2573,(R Z3312 u120 120)⟩,⟨⟨Z1037,Z5755,Z1037,Z1037⟩,⟨(R u37 Z1907 37),Z7078,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u101 (R u85 Z2736 85) 101),Z3642⟩⟩,⟨⟨⟨(R u8 Z367 8),(R Z4256 u86 86),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u27 Z1377 27),(R (R Z6720 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2230,(R Z7644 u104 104),Z2230,Z2230⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z701 78),Z4580,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1548 u86 86),(R (R Z6789 u4 4) u68 68),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2434,Z3202⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5364,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1762,(R (R Z6871 u4 4) u68 68),Z1762,Z1762⟩,Z2593,Z3382⟩,⟨⟨Z1112,Z5872,Z1112,Z1112⟩,⟨(R u37 Z1960 37),(R Z7150 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z2801 u86 86) u120 120),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1173,(R (R Z5958 u4 4) u68 68),Z1173,Z1173⟩,⟨(R u37 Z1971 37),(R Z7180 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2806⟩,⟨⟨(R u1 Z411 1),Z4276,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1382 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2235,(R (R Z7660 u104 104) u108 108),Z2235,Z2235⟩,(R u121 Z2975 121)⟩,⟨⟨(R u78 Z706 78),Z4596,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1560 27),(R (R Z6795 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2439,Z3209⟩,⟨⟨Z892,(R Z5431 u86 86),Z892,Z892⟩,⟨Z1787,(R (R Z6878 u4 4) u68 68),Z1787,Z1787⟩,Z2623,Z3420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1201,Z6056,Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R Z7354 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2858⟩,⟨⟨(R u78 Z496 78),(R Z4360 u86 86),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u27 Z1403 27),(R (R Z6742 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),(R Z7744 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3052⟩,⟨⟨(R u78 Z723 78),Z4672,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1606,(R (R Z6825 u4 4) u68 68),Z1606,Z1606⟩,Z2459,Z3263⟩,⟨⟨(R Z930 u86 86),(R Z5467 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1830,Z6942,Z1830,Z1830⟩,(R u56 Z2660 56),Z3510⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z6454,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2160,(R Z7463 u104 104),Z2160,Z2160⟩,(R u56 Z2875 56)⟩,⟨⟨Z569,Z4448,Z569,Z569⟩,⟨(R u85 Z1481 85),(R (R Z6760 u4 4) u68 68),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u78 Z2359 78),(R (R Z7801 u104 104) u108 108),(R u78 Z2359 78),(R u78 Z2359 78)⟩,(R u57 Z3118 57)⟩,⟨⟨Z765,(R Z4963 u86 86),Z765,Z765⟩,⟨Z1650,(R (R Z6844 u4 4) u68 68),Z1650,Z1650⟩,Z2541,(R u56 Z3284 56)⟩,⟨⟨Z1002,Z5656,Z1002,Z1002⟩,⟨(R u101 Z1890 101),(R Z7010 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2695 u120 120),Z3613⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z4196 u86 86),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1347,(R Z6624 u104 104),Z1347,Z1347⟩,⟨(R Z2217 u108 108),Z7519,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z642 u14 14),Z4528,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R Z1524 u14 14),(R (R Z6777 u4 4) u68 68),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2414,Z7849,Z2414,Z2414⟩,Z3187⟩,⟨⟨(R u78 Z806 78),Z5039,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1712,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1712,Z1712⟩,Z2581,Z3317⟩,⟨⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z5768,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1912 37),Z7092,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u101 (R u85 Z2746 85) 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1178 85),(R (R Z5982 u4 4) u68 68),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1995 101),(R Z7230 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z2811 56)⟩,⟨⟨(R u65 Z441 65),Z4296,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1388 91),(R (R Z6729 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2240,(R Z7664 u104 104),Z2240,Z2240⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z710 78),Z4616,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1571 27),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2443,Z3233⟩,⟨⟨Z901,(R Z5436 u86 86),Z901,Z901⟩,⟨Z1812,(R (R Z6882 u4 4) u68 68),Z1812,Z1812⟩,Z2639,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6088,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2112,(R Z7376 u104 104),Z2112,Z2112⟩,(R u56 Z2863 56)⟩,⟨⟨Z509,Z4380,Z509,Z509⟩,⟨(R u91 Z1423 91),(R (R Z6746 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),(R Z7751 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3075⟩,⟨⟨Z733,Z4692,Z733,Z733⟩,⟨Z1626,(R (R Z6829 u4 4) u68 68),Z1626,Z1626⟩,Z2471,(R u56 Z3269 56)⟩,⟨⟨(R Z934 u86 86),(R Z5491 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6949,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u56 Z2666 56),Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6526,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2164 u108 108),(R Z7469 u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u56 Z2879 56)⟩,⟨⟨(R Z589 u4 4),Z4468,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1500,(R (R Z6764 u4 4) u68 68),Z1500,Z1500⟩,⟨(R u78 Z2371 78),(R Z7807 u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 Z3138 121)⟩,⟨⟨Z773,Z5005,Z773,Z773⟩,⟨Z1654,(R (R (R Z6848 u4 4) u68 68) u104 104),Z1654,Z1654⟩,Z2557,Z3297⟩,⟨⟨(R Z1015 u4 4),Z5735,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1895 101),(R Z7014 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2700,Z3620⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4224,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1355,Z6696,Z1355,Z1355⟩,⟨Z2222,(R (R Z7539 u104 104) u108 108),Z2222,Z2222⟩,Z2946⟩,⟨⟨(R u78 Z654 78),Z4548,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u78 Z1532 78),(R (R Z6782 u4 4) u68 68),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2420,Z3195⟩,⟨⟨(R u78 Z815 78),Z5201,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1735,(R (R (R Z6864 u4 4) u68 68) u108 108),Z1735,Z1735⟩,Z2585,Z3341⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5793,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1936 101),Z7133,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u56 Z2757 56),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1183,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1183,Z1183⟩,⟨(R u101 Z1999 101),(R (R Z7265 u104 104) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2847⟩,⟨⟨Z475,(R Z4320 u86 86),Z475,Z475⟩,⟨Z1394,(R (R Z6733 u4 4) u68 68),Z1394,Z1394⟩,⟨Z2245,Z7682,Z2245,Z2245⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u78 Z714 78),Z4640,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u91 Z1585 91),(R (R Z6804 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2447,Z3245⟩,⟨⟨Z907,(R Z5447 u86 86),Z907,Z907⟩,⟨Z1818,Z6896,Z1818,Z1818⟩,Z2646,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1218 8),(R Z6138 u104 104),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2129,Z7430,Z2129,Z2129⟩,(R u56 Z2867 56)⟩,⟨⟨(R u27 Z531 27),Z4416,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),(R (R Z6750 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,(R Z7771 u104 104),Z2325,Z2325⟩,Z3100⟩,⟨⟨Z752,Z4724,Z752,Z752⟩,⟨Z1640,(R (R Z6836 u4 4) u68 68),Z1640,Z1640⟩,(R Z2485 u104 104),(R u56 Z3273 56)⟩,⟨⟨(R u27 Z945 27),Z5587,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6972,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2681,Z3572⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4084,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6540 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2168,Z7482,Z2168,Z2168⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z612 u68 68),Z4488,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1505,(R (R Z6769 u4 4) u68 68),Z1505,Z1505⟩,⟨Z2388,(R Z7813 u104 104),Z2388,Z2388⟩,(R u121 Z3150 121)⟩,⟨⟨(R u8 Z782 8),Z5016,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1658,(R (R Z6852 u4 4) u68 68),Z1658,Z1658⟩,Z2568,Z3306⟩,⟨⟨Z1028,Z5751,Z1028,Z1028⟩,⟨(R u101 Z1901 101),(R Z7060 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2729 101),Z3637⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4244,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1364 27),(R (R Z6716 u4 4) u68 68),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2227,(R Z7550 u108 108),Z2227,Z2227⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z698 78),Z4564,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1539,(R (R (R Z6786 u4 4) u68 68) u108 108),Z1539,Z1539⟩,Z2431,Z3199⟩,⟨⟨(R Z828 u72 72),Z5261,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1759,(R (R (R Z6868 u4 4) u68 68) u108 108),Z1759,Z1759⟩,Z2590,Z3376⟩,⟨⟨Z1109,Z5850,Z1109,Z1109⟩,⟨(R u101 Z1940 101),(R Z7147 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2778,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1190 85),(R (R Z6012 u4 4) u68 68),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u8 Z2029 8),(R Z7272 u108 108),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z2854 u120 120)⟩,⟨⟨(R Z484 u14 14),(R Z4332 u86 86),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1398 27),(R (R Z6738 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z7740,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z719 78),Z4656,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1592 91),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2451,Z3258⟩,⟨⟨Z918,(R Z5462 u86 86),Z918,Z918⟩,⟨Z1823,Z6934,Z1823,Z1823⟩,(R u56 Z2652 56),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1232,Z6304,Z1232,Z1232⟩,⟨Z2140,(R Z7453 u104 104),Z2140,Z2140⟩,(R u56 Z2871 56)⟩,⟨⟨(R u91 Z554 91),Z4432,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,(R (R Z6755 u4 4) u68 68),Z1447,Z1447⟩,⟨(R Z2352 u14 14),Z7789,(R Z2352 u14 14),(R Z2352 u14 14)⟩,Z3105⟩,⟨⟨Z759,Z4930,Z759,Z759⟩,⟨Z1646,(R (R (R Z6840 u4 4) u68 68) u104 104),Z1646,Z1646⟩,(R u121 Z2516 121),(R u56 Z3279 56)⟩,⟨⟨(R u91 Z977 91),Z5606,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z6995,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2688,Z3595⟩⟩,⟨⟨⟨Z300,Z4104,Z300,Z300⟩,⟨Z1329,Z6596,Z1329,Z1329⟩,⟨Z2193,(R Z7505 u108 108),Z2193,Z2193⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4512,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1513,(R (R Z6773 u4 4) u68 68),Z1513,Z1513⟩,⟨Z2403,(R Z7818 u108 108),Z2403,Z2403⟩,Z3173⟩,⟨⟨(R u8 Z794 8),Z5026,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2574,Z3313⟩,⟨⟨(R Z1038 u68 68),Z5758,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1908 37),Z7083,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u101 Z2738 101),Z3644⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4260,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1378 91),(R (R Z6721 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2231,(R Z7645 u108 108),Z2231,Z2231⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z702 78),Z4584,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1553,(R (R Z6790 u4 4) u68 68),Z1553,Z1553⟩,Z2435,Z3204⟩,⟨⟨(R u65 Z866 65),Z5366,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1763,(R (R Z6872 u4 4) u68 68),Z1763,Z1763⟩,Z2594,Z3410⟩,⟨⟨Z1113,(R (R Z5953 u4 4) u68 68),Z1113,Z1113⟩,⟨(R u37 Z1961 37),(R Z7151 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z2802 u86 86) u120 120),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1175 85),(R (R Z5969 u4 4) u68 68),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),(R Z7194 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2807 56)⟩,⟨⟨Z429,Z4280,Z429,Z429⟩,⟨(R u91 Z1383 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2236,(R Z7661 u104 104),Z2236,Z2236⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z707 78),Z4600,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1564 27),(R (R Z6796 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2440,Z3210⟩,⟨⟨Z894,(R Z5432 u86 86),Z894,Z894⟩,⟨Z1788,(R (R Z6879 u4 4) u68 68),Z1788,Z1788⟩,Z2626,Z3432⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z1202,Z6058,Z1202,Z1202⟩,⟨(R u121 Z2100 121),(R Z7362 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u56 Z2860 56)⟩,⟨⟨(R u78 Z497 78),(R Z4364 u86 86),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u27 Z1404 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),(R Z7745 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3069⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨Z1620,(R (R Z6826 u4 4) u68 68),Z1620,Z1620⟩,Z2460,Z3264⟩,⟨⟨(R Z931 u86 86),(R Z5468 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1832,Z6944,Z1832,Z1832⟩,Z2662,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6464 u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2161,(R Z7464 u104 104),Z2161,Z2161⟩,(R u56 Z2876 56)⟩,⟨⟨Z578,Z4452,Z578,Z578⟩,⟨(R u85 Z1482 85),(R (R Z6761 u4 4) u68 68),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u78 Z2362 78),(R (R Z7802 u104 104) u108 108),(R u78 Z2362 78),(R u78 Z2362 78)⟩,(R u121 Z3132 121)⟩,⟨⟨Z768,Z4981,Z768,Z768⟩,⟨Z1651,(R (R Z6845 u4 4) u68 68),Z1651,Z1651⟩,Z2548,Z3291⟩,⟨⟨Z1011,Z5661,Z1011,Z1011⟩,⟨(R u101 Z1891 101),(R Z7011 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2696 u120 120),Z3614⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4204,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1348,(R Z6628 u104 104),Z1348,Z1348⟩,⟨(R Z2219 u108 108),(R Z7523 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z643 u14 14),Z4532,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R Z1525 u14 14),(R (R Z6778 u4 4) u68 68),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2415,Z3188⟩,⟨⟨(R u78 Z807 78),Z5040,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1726,(R (R (R Z6861 u4 4) u68 68) u104 104),Z1726,Z1726⟩,Z2582,Z3321⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5771,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u37 Z1913 37),Z7114,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2753,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1180,(R (R Z5984 u4 4) u68 68),Z1180,Z1180⟩,⟨(R u101 Z1996 101),Z7238,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2813 56)⟩,⟨⟨(R u65 Z450 65),Z4304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),(R (R Z6730 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2241,(R Z7665 u104 104),Z2241,Z2241⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z711 78),Z4620,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1572 27),(R (R Z6801 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2444,Z3234⟩,⟨⟨Z904,(R Z5437 u86 86),Z904,Z904⟩,⟨Z1813,(R (R Z6883 u4 4) u68 68),Z1813,Z1813⟩,Z2641,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1213 8),Z6094,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2117,Z7399,Z2117,Z2117⟩,(R u56 Z2864 56)⟩,⟨⟨(R u27 Z518 27),Z4384,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),(R (R Z6747 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),(R Z7753 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3076⟩,⟨⟨Z739,Z4700,Z739,Z739⟩,⟨Z1628,(R (R (R Z6831 u4 4) u68 68) u104 104),Z1628,Z1628⟩,Z2477,Z3270⟩,⟨⟨(R Z935 u86 86),(R Z5493 u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6951 u104 104),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2675,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6528,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2165 u108 108),(R Z7471 u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u56 Z2881 56)⟩,⟨⟨(R Z591 u4 4),Z4472,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1501,(R (R Z6765 u4 4) u68 68),Z1501,Z1501⟩,⟨(R u78 Z2374 78),(R Z7810 u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R u121 Z3142 121)⟩,⟨⟨Z774,Z5012,Z774,Z774⟩,⟨Z1655,(R (R (R Z6849 u4 4) u68 68) u108 108),Z1655,Z1655⟩,Z2559,Z3300⟩,⟨⟨Z1016,Z5736,Z1016,Z1016⟩,⟨(R u101 Z1896 101),(R Z7015 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u37 Z2703 37),Z3632⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4228,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1356,(R (R Z6713 u4 4) u68 68),Z1356,Z1356⟩,⟨Z2224,(R Z7540 u104 104),Z2224,Z2224⟩,(R u57 Z2947 57)⟩,⟨⟨Z656,Z4552,Z656,Z656⟩,⟨Z1533,(R (R Z6783 u4 4) u68 68),Z1533,Z1533⟩,Z2421,Z3196⟩,⟨⟨(R u78 Z816 78),(R Z5213 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1737,(R (R (R Z6865 u4 4) u68 68) u108 108),Z1737,Z1737⟩,Z2586,Z3372⟩,⟨⟨Z1106,Z5799,Z1106,Z1106⟩,⟨(R u101 Z1937 101),Z7134,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u56 Z2764 56),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R Z7266 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2850⟩,⟨⟨(R Z480 u14 14),(R Z4324 u86 86),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1395 27),(R (R Z6734 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z7683,Z2276,Z2276⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u78 Z715 78),Z4644,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1586 91),(R (R Z6818 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2448,Z3246⟩,⟨⟨Z908,(R Z5452 u86 86),Z908,Z908⟩,⟨Z1819,Z6897,Z1819,Z1819⟩,Z2647,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1219 56),Z6168,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2130,(R Z7445 u104 104),Z2130,Z2130⟩,(R u56 Z2868 56)⟩,⟨⟨(R u91 Z544 91),Z4420,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R (R Z6752 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,(R Z7774 u104 104),Z2329,Z2329⟩,(R Z3101 u108 108)⟩,⟨⟨Z754,Z4728,Z754,Z754⟩,⟨Z1641,(R (R Z6837 u4 4) u68 68),Z1641,Z1641⟩,(R (R Z2486 u104 104) u108 108),Z3274⟩,⟨⟨(R u27 Z954 27),Z5591,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6979,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z2682,Z3575⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6554,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2169 u108 108),Z7501,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4496,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1507,(R (R Z6770 u4 4) u68 68),Z1507,Z1507⟩,⟨Z2389,(R Z7814 u104 104),Z2389,Z2389⟩,Z3155⟩,⟨⟨(R u8 Z785 8),Z5018,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1659,(R (R Z6853 u4 4) u68 68),Z1659,Z1659⟩,Z2570,Z3309⟩,⟨⟨Z1030,Z5752,Z1030,Z1030⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7071,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u101 Z2732 101),Z3639⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4248,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u27 Z1365 27),(R (R Z6717 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2228,Z7633,Z2228,Z2228⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z699 78),Z4568,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1542 78),(R (R Z6787 u4 4) u68 68),(R u78 Z1542 78),(R u78 Z1542 78)⟩,Z2432,Z3200⟩,⟨⟨Z830,Z5297,Z830,Z830⟩,⟨Z1760,(R (R Z6869 u4 4) u68 68),Z1760,Z1760⟩,Z2591,Z3378⟩,⟨⟨Z1110,Z5851,Z1110,Z1110⟩,⟨(R u101 Z1941 101),(R Z7148 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2796,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R (R Z6018 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u56 (R u8 Z2030 8) 56),Z7279,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,(R Z2855 u120 120)⟩,⟨⟨(R Z485 u14 14),(R Z4336 u86 86),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1399 27),(R (R Z6739 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),(R (R Z7741 u104 104) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z720 78),Z4664,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1596 91),(R (R (R Z6822 u4 4) u68 68) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2452,Z3259⟩,⟨⟨Z924,(R Z5464 u86 86),Z924,Z924⟩,⟨Z1824,Z6935,Z1824,Z1824⟩,(R u56 Z2654 56),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z6318 u104 104),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2148,(R Z7454 u108 108),Z2148,Z2148⟩,(R u56 Z2872 56)⟩,⟨⟨(R u91 Z557 91),Z4436,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),(R (R (R Z6756 u4 4) u68 68) u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2353 u14 14),(R (R Z7797 u104 104) u108 108),(R Z2353 u14 14),(R Z2353 u14 14)⟩,(R u57 Z3106 57)⟩,⟨⟨Z760,Z4942,Z760,Z760⟩,⟨Z1647,(R (R (R Z6841 u4 4) u68 68) u108 108),Z1647,Z1647⟩,(R u121 Z2525 121),(R u56 Z3281 56)⟩,⟨⟨(R u91 Z980 91),Z5610,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6998,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2689,Z3596⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4112,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1330,(R (R Z6602 u104 104) u108 108),Z1330,Z1330⟩,⟨Z2194,Z7506,Z2194,Z2194⟩,(R u121 Z2934 121)⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨Z1515,(R (R Z6774 u4 4) u68 68),Z1515,Z1515⟩,⟨Z2404,(R Z7822 u108 108),Z2404,Z2404⟩,Z3174⟩,⟨⟨(R u8 Z795 8),Z5027,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2578,(R Z3314 u120 120)⟩,⟨⟨(R Z1039 u68 68),Z5761,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1909 37),Z7085,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u101 Z2740 101),Z3645⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4264,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1379 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2232,Z7648,Z2232,Z2232⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z703 78),Z4588,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u27 Z1554 27),(R (R Z6791 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2436,Z3205⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5370,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1765,(R (R Z6873 u4 4) u68 68),Z1765,Z1765⟩,Z2600,Z3412⟩,⟨⟨Z1114,(R (R Z5954 u4 4) u68 68),Z1114,Z1114⟩,⟨(R u37 Z1962 37),Z7165,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z2803 u86 86) u120 120),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1176 85),(R (R Z5970 u4 4) u68 68),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),(R Z7207 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z434 65),Z4288,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1385 91),(R (R Z6727 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2238,(R Z7662 u104 104),Z2238,Z2238⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z708 78),Z4604,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u27 Z1565 27),(R (R Z6797 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2441,Z3211⟩,⟨⟨Z896,(R Z5434 u86 86),Z896,Z896⟩,⟨Z1791,(R (R Z6880 u4 4) u68 68),Z1791,Z1791⟩,Z2630,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1207 8),(R Z6070 u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2102 121),(R Z7371 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 Z2861 56)⟩,⟨⟨(R u78 Z498 78),(R Z4368 u86 86),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1421 91),(R (R Z6744 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),(R Z7746 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3073⟩,⟨⟨Z726,Z4684,Z726,Z726⟩,⟨Z1621,(R (R Z6827 u4 4) u68 68),Z1621,Z1621⟩,Z2464,Z3265⟩,⟨⟨(R Z932 u86 86),(R Z5474 u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1835,Z6947,Z1835,Z1835⟩,(R u56 Z2664 56),Z3515⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z6480,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2162,(R Z7466 u104 104),Z2162,Z2162⟩,(R u56 Z2877 56)⟩,⟨⟨(R Z587 u4 4),Z4460,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u85 Z1493 85),(R (R Z6762 u4 4) u68 68),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,(R Z7803 u104 104),Z2367,Z2367⟩,(R u121 Z3136 121)⟩,⟨⟨Z770,Z4995,Z770,Z770⟩,⟨Z1652,(R (R Z6846 u4 4) u68 68),Z1652,Z1652⟩,Z2553,Z3293⟩,⟨⟨(R Z1012 u4 4),Z5691,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1892 101),(R Z7012 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2698 u120 120),Z3616⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4212,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1350,(R Z6648 u108 108),Z1350,Z1350⟩,⟨(R Z2220 u108 108),Z7528,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z645 78),Z4536,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u78 Z1529 78),(R (R Z6779 u4 4) u68 68),(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2416,Z3192⟩,⟨⟨Z809,Z5041,Z809,Z809⟩,⟨Z1733,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1733,Z1733⟩,Z2583,Z3323⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5773,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1914 37),Z7115,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u56 Z2754 56),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R (R Z5990 u4 4) u68 68),Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R Z7249 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u56 Z2815 56)⟩,⟨⟨Z455,Z4308,Z455,Z455⟩,⟨(R u91 Z1391 91),(R (R Z6731 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,(R Z7667 u108 108),Z2242,Z2242⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z712 78),Z4624,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1580 91),(R (R Z6802 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2445,Z3236⟩,⟨⟨Z905,(R Z5441 u86 86),Z905,Z905⟩,⟨Z1814,Z6890,Z1814,Z1814⟩,Z2642,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1215 8),Z6096,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2118,(R Z7403 u104 104),Z2118,Z2118⟩,(R u56 Z2865 56)⟩,⟨⟨(R u27 Z522 27),Z4396,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),(R (R Z6748 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z7763,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3096⟩,⟨⟨Z744,Z4704,Z744,Z744⟩,⟨Z1631,(R (R Z6833 u4 4) u68 68),Z1631,Z1631⟩,(R (R Z2482 u104 104) u108 108),Z3271⟩,⟨⟨Z936,(R Z5507 u86 86),Z936,Z936⟩,⟨(R (R Z1867 u68 68) u104 104),Z6956,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2676,Z3566⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4072,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6536,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2166 u108 108),Z7474,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u56 Z2884 56)⟩,⟨⟨Z592,Z4480,Z592,Z592⟩,⟨Z1502,(R (R Z6767 u4 4) u68 68),Z1502,Z1502⟩,⟨Z2376,(R Z7811 u104 104),Z2376,Z2376⟩,(R u121 Z3143 121)⟩,⟨⟨Z775,Z5013,Z775,Z775⟩,⟨Z1656,(R (R Z6850 u4 4) u68 68),Z1656,Z1656⟩,Z2560,Z3302⟩,⟨⟨Z1022,Z5737,Z1022,Z1022⟩,⟨(R u101 Z1898 101),(R Z7016 u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u37 Z2706 37),Z3633⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4232,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1357,(R (R Z6714 u4 4) u68 68),Z1357,Z1357⟩,⟨Z2225,(R Z7542 u104 104),Z2225,Z2225⟩,(R u57 Z2948 57)⟩,⟨⟨Z660,Z4556,Z660,Z660⟩,⟨(R u78 Z1536 78),(R (R Z6784 u4 4) u68 68),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2429,Z3197⟩,⟨⟨(R u78 Z819 78),(R Z5215 u86 86),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1751,(R (R (R Z6866 u4 4) u68 68) u108 108),Z1751,Z1751⟩,Z2587,Z3373⟩,⟨⟨Z1107,Z5820,Z1107,Z1107⟩,⟨(R u101 Z1938 101),Z7140,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u56 Z2766 56),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1186 85),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u56 (R u8 Z2021 8) 56),(R Z7270 u104 104),(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,Z2852⟩,⟨⟨(R Z481 u14 14),(R Z4328 u86 86),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1396 27),(R (R Z6736 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z7694,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u78 Z716 78),Z4648,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u91 Z1590 91),(R (R Z6819 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2449,Z3247⟩,⟨⟨Z909,(R Z5454 u86 86),Z909,Z909⟩,⟨Z1820,Z6898,Z1820,Z1820⟩,(R u56 Z2648 56),Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z6226,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2132,(R Z7446 u108 108),Z2132,Z2132⟩,(R u56 Z2869 56)⟩,⟨⟨(R u91 Z548 91),Z4424,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R (R Z6753 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2350,(R Z7775 u104 104),Z2350,Z2350⟩,(R Z3102 u108 108)⟩,⟨⟨Z755,Z4732,Z755,Z755⟩,⟨Z1642,(R (R Z6838 u4 4) u68 68),Z1642,Z1642⟩,(R (R Z2487 u104 104) u108 108),(R u56 Z3275 56)⟩,⟨⟨(R u91 Z967 91),Z5596,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1875 37),Z6982,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2683,Z3577⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4092,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1307,Z6556,Z1307,Z1307⟩,⟨Z2170,Z7502,Z2170,Z2170⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4504,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1509,(R (R (R Z6771 u4 4) u68 68) u104 104),Z1509,Z1509⟩,⟨Z2392,(R Z7815 u104 104),Z2392,Z2392⟩,Z3158⟩,⟨⟨(R u8 Z786 8),Z5021,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6854 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2571,(R Z3311 u120 120)⟩,⟨⟨Z1033,Z5754,Z1033,Z1033⟩,⟨(R u37 Z1906 37),(R Z7074 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u101 Z2734 101),Z3641⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4252,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1371 27),(R (R Z6719 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2229,Z7640,Z2229,Z2229⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z700 78),Z4572,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1545 78),(R (R Z6788 u4 4) u68 68),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2433,Z3201⟩,⟨⟨(R u65 Z859 65),(R Z5314 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,(R (R Z6870 u4 4) u68 68),Z1761,Z1761⟩,Z2592,Z3380⟩,⟨⟨Z1111,Z5852,Z1111,Z1111⟩,⟨(R u37 Z1959 37),(R Z7149 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2800 u120 120),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,(R (R Z6024 u4 4) u68 68),Z1194,Z1194⟩,⟨(R u56 (R u8 Z2031 8) 56),Z7280,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u78 Z486 78),(R Z4344 u86 86),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u27 Z1400 27),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),(R Z7742 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z721 78),Z4668,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1597 91),(R (R Z6823 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2453,Z3260⟩,⟨⟨Z925,(R Z5465 u86 86),Z925,Z925⟩,⟨Z1826,Z6937,Z1826,Z1826⟩,Z2656,Z3508⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3880,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z6320 u104 104),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2150,(R (R Z7461 u104 104) u108 108),Z2150,Z2150⟩,(R u56 Z2873 56)⟩,⟨⟨(R u91 Z558 91),Z4440,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1473 u21 21),(R (R (R Z6757 u4 4) u68 68) u108 108),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2354 u14 14),(R (R Z7798 u104 104) u108 108),(R Z2354 u14 14),(R Z2354 u14 14)⟩,(R u57 Z3112 57)⟩,⟨⟨Z761,(R Z4957 u86 86),Z761,Z761⟩,⟨Z1648,(R (R Z6842 u4 4) u68 68),Z1648,Z1648⟩,(R u121 Z2529 121),(R u56 Z3282 56)⟩,⟨⟨Z985,Z5636,Z985,Z985⟩,⟨(R u37 Z1888 37),(R Z7001 u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2693,Z3598⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4116,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1331,(R Z6606 u104 104),Z1331,Z1331⟩,⟨Z2207,Z7509,Z2207,Z2207⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z639 u14 14),Z4520,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1518,(R (R Z6775 u4 4) u68 68),Z1518,Z1518⟩,⟨Z2406,(R Z7826 u108 108),Z2406,Z2406⟩,Z3178⟩,⟨⟨(R u8 Z797 8),Z5029,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2579,(R Z3315 u120 120)⟩,⟨⟨(R Z1040 u68 68),Z5765,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1910 37),(R Z7087 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u101 (R u85 Z2742 85) 101),Z3647⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4268,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1380 91),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2233,(R Z7652 u104 104),Z2233,Z2233⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z704 78),Z4592,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u27 Z1558 27),(R (R Z6792 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2437,Z3207⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5373,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1773,(R (R Z6875 u4 4) u68 68),Z1773,Z1773⟩,Z2616,Z3415⟩,⟨⟨Z1115,(R (R Z5955 u4 4) u68 68),Z1115,Z1115⟩,⟨(R u37 Z1969 37),Z7167,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2804 u86 86),Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24799 ok24799)
