import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s18661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412670146501176623132) (lf 57349) (lf 57349)) (node (lf 125356406571140) (lf 8781641058972081029152) (lf 125356406571140) (lf 125356406571140)) (lf 1540278906820018198) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 1144050660901109880) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622121) (lf 140750776959046) (lf 35737416622121) (lf 35737416622121)) (lf 123710025162911) (lf 9482770504547611443392)) (node (node (lf 10671562903) (lf 120955675049996) (lf 10671562903) (lf 10671562903)) (lf 4362592287) (lf 1044962122311188646) (lf 3408231)) (node (node (lf 18144022454287) (lf 8781695092272004923406) (lf 18144022454287) (lf 18144022454287)) (lf 860169) (lf 140203773452463) (lf 963857191340261406))) (node (node (node (lf 9463472261) (lf 1117024659453181980) (lf 9463472261) (lf 9463472261)) (node (lf 12416589993) (lf 140749300564016) (lf 12416589993) (lf 12416589993)) (lf 6107586587) (lf 141304224653533)) (node (node (lf 97316511015049) (lf 1114120) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607913) (lf 140753058660456) (lf 132504104607913) (lf 132504104607913)) (lf 8657838173) (lf 3227925)) (node (node (lf 88520954912905) (lf 127552744914956) (lf 88520954912905) (lf 88520954912905)) (lf 9371810785588751483038) (lf 136905372803301) (lf 3375481)) (node (node (lf 122608365609119) (lf 8781541973183208931348) (lf 122608365609119) (lf 122608365609119)) (lf 1053962173398220994) (lf 1153054011597586608) (lf 1135009370343440442))) (node (node (node (lf 10134560903) (lf 1080987067146305576) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 1818718) (lf 1417261) (lf 1417261)) (lf 53332555767837) (lf 140204578693311)) (node (node (lf 14161191059) (lf 130851011411976) (lf 14161191059) (lf 14161191059)) (lf 1564839) (lf 1053968771944571074) (lf 3359031)) (node (node (lf 120409073868947) (lf 84671925010446) (lf 120409073868947) (lf 120409073868947)) (lf 565315) (lf 1958123) (lf 3441023)) (node (node (lf 123705863954589) (lf 130852219371546) (lf 123705863954589) (lf 123705863954589)) (lf 7449731087) (lf 7852564565) (lf 1144037460319125600))) (node (node (node (lf 756683911430455428) (lf 9371954901322555981888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702695) (lf 122058944790596) (lf 11879702695) (lf 11879702695)) (lf 8265136760400524181660) (lf 70926620958785)) (node (node (lf 117110136283283) (lf 84671790792716) (lf 117110136283283) (lf 117110136283283)) (lf 12953526425) (lf 134706081079493) (lf 3293515)) (node (node (lf 51129237020685) (lf 8117450176030667472910) (lf 51129237020685) (lf 51129237020685)) (lf 1630279) (lf 8855504637150434525356) (lf 702645114417414168)) (node (node (lf 7084274890716363292816) (lf 120957017227296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8043744303020015894674) (lf 141303956185273) (lf 8412426952121298173980)))) (node (node (node (node (lf 90119) (lf 8265105201110486532124) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 9445732852826087604256) (lf 11745435815) (lf 11745435815)) (lf 122060220809414) (lf 9372081034554964132026)) (node (node (lf 9961593105864873598986) (lf 7231754255613330292744) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369129474381414440) (lf 8781650087062056714310) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 8265145767599913156766) (lf 3178765)) (node (node (lf 14429642899) (lf 107761535320076) (lf 14429642899) (lf 14429642899)) (lf 8523341871) (lf 57731273498665) (lf 3309933)) (node (node (lf 52229017165839) (lf 8117288049742616723476) (lf 52229017165839) (lf 52229017165839)) (lf 876635) (lf 9372026984762365821102) (lf 1134993977180651550))) (node (node (node (lf 10000375941) (lf 9372062967922403770396) (lf 10000375941) (lf 10000375941)) (node (lf 15637881001) (lf 8781650074967428808752) (lf 15637881001) (lf 15637881001)) (lf 14832853203) (lf 1153060609606910172)) (node (node (lf 97317584773261) (lf 8117450172732132589576) (lf 97317584773261) (lf 97317584773261)) (node (lf 8855301943827363070096) (lf 8560289170271767347292) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12987084341976450695200) (lf 3162395)) (node (node (lf 828750302635278484) (lf 8191345237617185357836) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115691323553) (lf 1080992019110461608) (lf 3506553)) (node (node (lf 122608365592719) (lf 130851816718356) (lf 122608365592719) (lf 122608365592719)) (lf 15906611405) (lf 2007251) (lf 1135012668878323776))) (node (node (node (lf 11208351879) (lf 1080980470344876076) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 2097280) (lf 15906250925) (lf 15906250925)) (lf 12839366271999406669852) (lf 1153061709118423230)) (node (node (lf 1220629) (lf 8707908112678497615880) (lf 1220629) (lf 1220629)) (lf 4362543157) (lf 130307766132963) (lf 3391803)) (node (node (lf 981886983818403986) (lf 87970459942926) (lf 981886983818403986) (lf 981886983818403986)) (lf 1614019) (lf 68726792478765) (lf 123158389719136)) (node (node (lf 106113677910161) (lf 8191246166121964421146) (lf 106113677910161) (lf 106113677910161)) (lf 16040845519) (lf 16712114357) (lf 136355549151352))) (node (node (node (lf 106507) (lf 1135039061720793172) (lf 106507) (lf 106507)) (node (lf 131404458762415) (lf 140750642741316) (lf 131404458762415) (lf 131404458762415)) (lf 9298167940976408625308) (lf 141304358969569)) (node (node (lf 117108257235077) (lf 8117288045344570212364) (lf 117108257235077) (lf 117108257235077)) (lf 16711622809) (lf 9003074085041039229124) (lf 3342673)) (node (node (lf 86322065875085) (lf 8117459183229922230286) (lf 86322065875085) (lf 86322065875085)) (lf 963883583311200390) (lf 1957999) (lf 837755302262030364)) (node (node (lf 12148121769) (lf 107762877497376) (lf 12148121769) (lf 12148121769)) (lf 121510330785989) (lf 136905574121656) (lf 9371657643955939688476)))) (node (node (node (node (lf 1106053) (lf 9150593952646429409308) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 8560172052492199690288) (lf 15503515783) (lf 15503515783)) (lf 999917328870719638) (lf 68727329366109)) (node (node (lf 927828394321764486) (lf 8707493781512778776584) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030849705) (lf 129757136912476) (lf 132503030849705) (lf 132503030849705)) (lf 9371950412022486253726) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 8781532961585907662860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953575583) (lf 8121032805) (lf 3309935)) (node (node (lf 88521357615255) (lf 108861583835156) (lf 88521357615255) (lf 88521357615255)) (lf 1794253) (lf 132507192107185) (lf 1116985076229275688))) (node (node (node (lf 13221666949) (lf 1080959578684112926) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 120959433146436) (lf 128105521160329) (lf 128105521160329)) (lf 16846151899) (lf 70927023726687)) (node (node (lf 792721505079378060) (lf 108860778528776) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416622741) (lf 8707908158857985982556) (lf 12416622741) (lf 12416622741)) (lf 141302345474209) (lf 3326241)) (node (node (lf 32437673631771) (lf 8707863078881247084556) (lf 32437673631771) (lf 32437673631771)) (lf 141300197695665) (lf 1925227) (lf 3375485)) (node (node (lf 1318945) (lf 87971265249306) (lf 1318945) (lf 1318945)) (lf 647239) (lf 137455329886418) (lf 1135023663994601556))) (node (node (node (lf 7305658333200028598407) (lf 1080987067548958766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686285) (lf 130857453863016) (lf 11879686285) (lf 11879686285)) (lf 123709890978005) (lf 70927023841401)) (node (node (lf 83418980732527781374738436) (lf 7305550241306580729868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120705081) (lf 15906676963) (lf 3522881)) (node (node (lf 18143888236557) (lf 8117360104038119899150) (lf 18143888236557) (lf 18143888236557)) (lf 1613893) (lf 1639378441399468076) (lf 1026927927893983260)) (node (node (lf 106113677893785) (lf 140747824168986) (lf 106113677893785) (lf 106113677893785)) (lf 22549364814) (lf 16443547861) (lf 1144050654458658936))) (node (node (node (lf 1206980094170578948) (lf 9298276029010826690656) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040583343) (lf 8707908145663846449220) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 141304224686273)) (node (node (lf 7822122132367603810436) (lf 7305703363693911605260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1414197357364863002) (lf 131407277777123) (lf 3178845)) (node (node (lf 121506840682645) (lf 129751902421006) (lf 121506840682645) (lf 121506840682645)) (lf 581701) (lf 13503584176538181550126) (lf 1026906486611935260)) (node (node (lf 15369314437) (lf 120957017227296) (lf 15369314437) (lf 15369314437)) (lf 121510330671253) (lf 8389615675) (lf 9150341751067296202780)))) (node (node (node (node (lf 106662426886276) (lf 9150611967044938924060) (lf 106662426886276) (lf 106662426886276)) (node (lf 11342766217) (lf 122057602613296) (lf 11342766217) (lf 11342766217)) (lf 8255152219) (lf 141304224768221)) (node (node (lf 79724190736521) (lf 7231844327605877866504) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766697) (lf 129757271130206) (lf 106114751766697) (lf 106114751766697)) (lf 53332690051105) (lf 3260687)) (node (node (lf 10330428900450345598996) (lf 8781541968785162420236) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 17114325179) (lf 132506789404901) (lf 3424627)) (node (node (lf 88521357582479) (lf 7305793440084505690132) (lf 88521357582479) (lf 88521357582479)) (lf 1925327) (lf 141303419314353) (lf 954865385248292922))) (node (node (node (lf 1543626759) (lf 1117024659587399710) (lf 1543626759) (lf 1543626759)) (node (lf 15704899756) (lf 120959567364166) (lf 15704899756) (lf 15704899756)) (lf 9224371956933029675162) (lf 141304358887647)) (node (node (lf 1812111379) (lf 120955406614536) (lf 1812111379) (lf 1812111379)) (node (lf 1396149973103722518) (lf 8781713150650979549278) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 140752589668512) (lf 3211569)) (node (node (lf 102814874558611) (lf 81373390077966) (lf 102814874558611) (lf 102814874558611)) (lf 1153027620231119024) (lf 16846266603) (lf 3539325)) (node (node (lf 10625756967207516225564) (lf 108861986488346) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 7449731143) (lf 8121131093) (lf 1035951069262037088))) (node (node (node (lf 92919001325701) (lf 9150539925943575281722) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 8560181070686570725444) (lf 1433647) (lf 1433647)) (lf 139103322218709) (lf 70927023808577)) (node (node (lf 99516071190675) (lf 81373255860236) (lf 99516071190675) (lf 99516071190675)) (lf 12416622761) (lf 15906709733) (lf 3162439)) (node (node (lf 51129237069837) (lf 120955809267726) (lf 51129237069837) (lf 51129237069837)) (lf 954875284410613892) (lf 139104127590605) (lf 954870335869190202)) (node (node (lf 106113677861009) (lf 8191147090228696973344) (lf 106113677861009) (lf 106113677861009)) (lf 14295916691) (lf 13872528070710125199416) (lf 1144046256949018648))) (node (node (node (lf 774704907479523460) (lf 1117024664285020260) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715618958) (lf 122059079008326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 105785658228184424664186958) (lf 141303419248833)) (node (node (lf 2080579607) (lf 8707655913298387664908) (lf 2080579607) (lf 2080579607)) (lf 138001528610971) (lf 131407143526599) (lf 3318163)) (node (node (lf 990879889489084564) (lf 8707854072781503954958) (lf 990879889489084564) (lf 990879889489084564)) (lf 581641) (lf 140203907735759) (lf 1144000076923781148)) (node (node (lf 98967590600836) (lf 130852622024736) (lf 98967590600836) (lf 98967590600836)) (lf 1098999269653364884) (lf 16980599019) (lf 1080966175619760156))))) (node (node (node (node (node (lf 90117) (lf 1080980469271134236) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9445723845626832846880) (lf 1368103) (lf 1368103)) (lf 122609976631495) (lf 17114816699)) (node (node (lf 1171471) (lf 1144052859924365436) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 8191345269503022563398) (lf 35737416605737) (lf 35737416605737)) (lf 140202699612375) (lf 9482761497348356702400)) (node (node (lf 10268893319) (lf 127552744914956) (lf 10268893319) (lf 10268893319)) (lf 8523358271) (lf 1071983720075411622) (lf 3457383)) (node (node (lf 34636831121435) (lf 84672327663636) (lf 34636831121435) (lf 34636831121435)) (lf 1477237857080344584) (lf 140203773255855) (lf 1008893187614048286))) (node (node (node (lf 10000343173) (lf 1135039057962696732) (lf 10000343173) (lf 10000343173)) (node (lf 11879653513) (lf 8191345257408394657840) (lf 11879653513) (lf 11879653513)) (lf 8255135771) (lf 139104664527069)) (node (node (lf 97317584773263) (lf 127552476479496) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607889) (lf 130857722298476) (lf 132504104607889) (lf 132504104607889)) (lf 6510321697) (lf 3277077)) (node (node (lf 101715094446217) (lf 129751768203276) (lf 101715094446217) (lf 101715094446217)) (lf 1581121) (lf 132506789388457) (lf 3408249)) (node (node (lf 122606218076303) (lf 120956211920916) (lf 122606218076303) (lf 122606218076303)) (lf 14832738501) (lf 1666398940121808978) (lf 1144016569598197818))) (node (node (node (lf 11208302727) (lf 1080989266169593896) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 1900648) (lf 59926672416781) (lf 59926672416781)) (lf 68725987057693) (lf 140203773386943)) (node (node (lf 10403111059) (lf 140746616209416) (lf 10403111059) (lf 10403111059)) (lf 1564823) (lf 1876069) (lf 3424567)) (node (node (lf 837756402579759250) (lf 8117261024846317568014) (lf 837756402579759250) (lf 837756402579759250)) (lf 581699) (lf 1925347) (lf 107212853870620)) (node (node (lf 88521357598865) (lf 7305793443383040573466) (lf 88521357598865) (lf 88521357598865)) (lf 14966972615) (lf 16980582645) (lf 131956697333860))) (node (node (node (lf 756688309476966532) (lf 1117024661869101120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819243183) (lf 127556503011396) (lf 12819243183) (lf 12819243183)) (lf 9298167940976811344028) (lf 141304359002361)) (node (node (lf 99516339658901) (lf 84671790792716) (lf 99516339658901) (lf 99516339658901)) (lf 16711688377) (lf 16443613413) (lf 3178833)) (node (node (lf 88521223397525) (lf 8560172033800502018062) (lf 88521223397525) (lf 88521223397525)) (lf 6912925767) (lf 9298240007368015970476) (lf 711654512695427100)) (node (node (lf 8265006124671624773784) (lf 122056528871456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1744981) (lf 140754200461544) (lf 1080950782456741916)))) (node (node (node (node (lf 155655) (lf 9371909845535072895004) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 8781713116566119088160) (lf 15503532199) (lf 15503532199)) (lf 122060220809366) (lf 2072701)) (node (node (lf 96216999387271) (lf 76974940848136) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 9445732873716808532038) (lf 106114751783085) (lf 106114751783085)) (lf 9371954918371161194654) (lf 3195149)) (node (node (lf 10671546503) (lf 8117450174931155845132) (lf 10671546503) (lf 10671546503)) (lf 8523341855) (lf 8121032807) (lf 3342701)) (node (node (lf 52228882915351) (lf 8707583860102396117012) (lf 52228882915351) (lf 52228882915351)) (lf 12175328519692063621130) (lf 9372022478413690945710) (lf 1144001176435408926))) (node (node (node (lf 1155205) (lf 9372080982320913285148) (lf 1155205) (lf 1155205)) (node (lf 15637749897) (lf 8707908134668730171440) (lf 15637749897) (lf 15637749897)) (lf 16846135515) (lf 1139548161054703836)) (node (node (lf 97317584773257) (lf 8560172030501967134728) (lf 97317584773257) (lf 97317584773257)) (node (lf 1482805) (lf 8707863122861712195676) (lf 1482805) (lf 1482805)) (lf 141302345490653) (lf 3195163)) (node (node (lf 828746454143238280) (lf 8560280119092047478796) (lf 828746454143238280) (lf 828746454143238280)) (lf 141300197744817) (lf 1117020816129425576) (lf 3539321)) (node (node (lf 8191075032088930599054) (lf 140747421515796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14832738445) (lf 2056419) (lf 1144019868133081152))) (node (node (node (lf 13355835527) (lf 1080981569856520236) (lf 13355835527) (lf 13355835527)) (node (lf 1417357) (lf 122060555403356) (lf 1417357) (lf 1417357)) (lf 12839492374438441861148) (lf 1153061708313116862)) (node (node (lf 29139004497941) (lf 9445777875628221857800) (lf 29139004497941) (lf 29139004497941)) (lf 3825639449) (lf 128108474425541) (lf 3522875)) (node (node (lf 981886983952621714) (lf 8117288046444081840142) (lf 981886983952621714) (lf 981886983952621714)) (lf 1630403) (lf 1639378441399517284) (lf 16107307019)) (node (node (lf 123705863954577) (lf 8781541976481743814682) (lf 123705863954577) (lf 123705863954577)) (lf 14966972559) (lf 16980549861) (lf 138554572406908))) (node (node (node (lf 122891) (lf 1117024664016584800) (lf 122891) (lf 122891)) (node (lf 11745419407) (lf 8560280149878373056580) (lf 11745419407) (lf 11745419407)) (lf 1826911) (lf 141304358904001)) (node (node (lf 117110136316053) (lf 8191075021639542636556) (lf 117110136316053) (lf 117110136316053)) (lf 9150449853405299277976) (lf 1892455) (lf 3391829)) (node (node (lf 121506572230805) (lf 120955809267726) (lf 121506572230805) (lf 121506572230805)) (lf 1035941177349128326) (lf 13503584176538450182222) (lf 954848892573876252)) (node (node (lf 11611218053) (lf 8117450185926272122912) (lf 11611218053) (lf 11611218053)) (lf 121510330785941) (lf 140754200363192) (lf 8412471988117571960860)))) (node (node (node (node (lf 1204357) (lf 9298167905236374257692) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 108863462883376) (lf 1384489) (lf 1384489)) (lf 1794139) (lf 14020102025499227619436)) (node (node (lf 927837190414786694) (lf 78074452492296) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751783057) (lf 130856648556636) (lf 106114751783057) (lf 106114751783057)) (lf 1843297) (lf 3326221)) (node (node (lf 1253401) (lf 108861046964236) (lf 1253401) (lf 1253401)) (lf 17114341567) (lf 66527500738601) (lf 3342703)) (node (node (lf 88521357615247) (lf 1212436) (lf 88521357615247) (lf 88521357615247)) (lf 1925325) (lf 141303419363561) (lf 1134999474738790440))) (node (node (node (lf 1613957) (lf 1080969474288910366) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 127556503011396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14967070875) (lf 14093889002893577273406)) (node (node (lf 792721505079378056) (lf 8117459179931387346952) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16443154581) (lf 8781695135152958406748) (lf 16443154581) (lf 16443154581)) (lf 140752589668572) (lf 3375401)) (node (node (lf 85232590831888008332066826) (lf 8781650055176219508748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 141300197695649) (lf 7449976939) (lf 3391869)) (node (node (lf 53330676293663) (lf 87971265249306) (lf 53330676293663) (lf 53330676293663)) (lf 778319) (lf 2007157) (lf 1008923973939626070))) (node (node (node (lf 1122313) (lf 1144046258828066868) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 108864805060676) (lf 15906250925) (lf 15906250925)) (lf 139103322218715) (lf 70927023841377)) (node (node (lf 83418980840616371656237074) (lf 78074720927756) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 8120639529) (lf 15369789637) (lf 3547567)) (node (node (lf 51129505521691) (lf 107761669537806) (lf 51129505521691) (lf 51129505521691)) (lf 6778691653) (lf 139104396091621) (lf 131954482839580)) (node (node (lf 123705863938201) (lf 8560280126788628873242) (lf 123705863938201) (lf 123705863938201)) (lf 5839167571) (lf 16443547829) (lf 1144052853481914492))) (node (node (node (lf 1206988890263601156) (lf 9372063005305799114848) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040452239) (lf 8781695121958818873412) (lf 16040452239) (lf 16040452239)) (lf 69825498701855) (lf 141304224555201)) (node (node (lf 7822230220957885309074) (lf 96766418878476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1414197357364863002) (lf 128108608643271) (lf 3195229)) (node (node (lf 121506840682637) (lf 130851414065166) (lf 121506840682637) (lf 121506840682637)) (lf 7047012421) (lf 140203907735787) (lf 131951865495580)) (node (node (lf 12148121733) (lf 122056528871456) (lf 12148121733) (lf 12148121733)) (lf 134704470204565) (lf 8523833435) (lf 1080959578549895196)))) (node (node (node (node (lf 872488965) (lf 9371972895929856196636) (lf 872488965) (lf 872488965)) (node (lf 15637749927) (lf 127555160834096) (lf 15637749927) (lf 15637749927)) (lf 6241869851) (lf 139105067180253)) (node (node (lf 88520417992845) (lf 87970057289736) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751766673) (lf 140752387571806) (lf 106114751766673) (lf 106114751766673)) (lf 8657838175) (lf 3293455)) (node (node (lf 10330428896601853558792) (lf 9445624755439914237964) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819226783) (lf 128108608659625) (lf 3506547)) (node (node (lf 122606352326807) (lf 107762072190996) (lf 122606352326807) (lf 122606352326807)) (lf 1794243) (lf 1085498367919587504) (lf 1008908580776837178))) (node (node (node (lf 2617368583) (lf 1135039058096914462) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124076) (lf 127556637229126) (lf 128655344124076) (lf 128655344124076)) (lf 1810525) (lf 141304358887615)) (node (node (lf 5570207763) (lf 122054918258696) (lf 5570207763) (lf 5570207763)) (node (lf 1564857) (lf 8781713156148537688168) (lf 1564857) (lf 1564857)) (lf 6913040483) (lf 3309873)) (node (node (lf 120407060603027) (lf 81373390077966) (lf 120407060603027) (lf 120407060603027)) (lf 1153027620231119008) (lf 1941739) (lf 3359103)) (node (node (lf 10625756967207516225560) (lf 1261594) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 5302181903) (lf 8389566565) (lf 131956428898400))) (node (node (node (lf 92919001391241) (lf 1080987068756918336) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 8781541999571487998020) (lf 61026184060967) (lf 61026184060967)) (lf 123709890928797) (lf 70927023611969)) (node (node (lf 117108257235091) (lf 81373255860236) (lf 117108257235091) (lf 117108257235091)) (lf 12416622745) (lf 134705812644037) (lf 3490121)) (node (node (lf 18143888187405) (lf 127552879132686) (lf 18143888187405) (lf 18143888187405)) (lf 1026932878448541828) (lf 130307497500845) (lf 131954280783936)) (node (node (lf 123705863905425) (lf 8707655924293503942688) (lf 123705863905425) (lf 123705863905425)) (lf 14698602707) (lf 1693423836756607032) (lf 7822131141761518780444))) (node (node (node (lf 918820095555379332) (lf 1135039062794535012) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 127556637229126) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 9482770506747171700960)) (node (node (lf 5838675991) (lf 107761535320076) (lf 5838675991) (lf 5838675991)) (lf 16845856923) (lf 127008828350631) (lf 3440993)) (node (node (lf 990878240020267148) (lf 8781641049076476379150) (lf 990878240020267148) (lf 990878240020267148)) (lf 860229) (lf 140203907735727) (lf 756691608480841758)) (node (node (lf 125356406571176) (lf 8191345248612301635616) (lf 125356406571176) (lf 125356406571176)) (lf 1098999269653250196) (lf 16980599003) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 155653) (lf 9150539909450900865052) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 8707863089876363362336) (lf 3154452519) (lf 3154452519)) (lf 118211661586583) (lf 16846250171)) (node (node (lf 9961593097067773902854) (lf 6493884492663606050824) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369121227842879528) (lf 8781641079862801956934) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 122610245099679) (lf 3547567)) (node (node (lf 14429659287) (lf 130851279847436) (lf 14429659287) (lf 14429659287)) (lf 4228341791) (lf 1908841) (lf 3178861)) (node (node (lf 52229017165851) (lf 87970862596116) (lf 52229017165851) (lf 52229017165851)) (lf 745551) (lf 9372026984762366017742) (lf 131951999713310))) (node (node (node (lf 1122437) (lf 1144046257217454108) (lf 1122437) (lf 1122437)) (node (lf 15637815465) (lf 8707854091473201627184) (lf 15637815465) (lf 15637815465)) (lf 104576584825608357357961242) (lf 1153060609606975724)) (node (node (lf 88520417976457) (lf 7305793433487435923464) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497320616) (lf 140753327095916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 70925010313249) (lf 3375385)) (node (node (lf 101715631349897) (lf 130851279847436) (lf 101715631349897) (lf 101715631349897)) (lf 70922862469153) (lf 136904835899561) (lf 3424633)) (node (node (lf 122608365592731) (lf 127553281785876) (lf 122608365592731) (lf 122608365592731)) (lf 15906480325) (lf 2056437) (lf 131954281414720))) (node (node (node (lf 13355786375) (lf 1080990365681238056) (lf 13355786375) (lf 13355786375)) (node (lf 1450157) (lf 1933420) (lf 1450157) (lf 1450157)) (lf 68725718556701) (lf 1153061709118554334)) (node (node (lf 14161240211) (lf 8560280116893024223240) (lf 14161240211) (lf 14161240211)) (lf 1368215) (lf 59930162520133) (lf 3473719)) (node (node (lf 981871590655615122) (lf 6493974567954688507918) (lf 981871590655615122) (lf 981871590655615122)) (lf 680003) (lf 2056427) (lf 116561319952468)) (node (node (lf 106113677910169) (lf 107762474844186) (lf 106113677910169) (lf 106113677910169)) (lf 16040714439) (lf 16712114405) (lf 1135032460087623780))) (node (node (node (lf 756688309946753158) (lf 1135039060378615872) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702671) (lf 129755526299716) (lf 11879702671) (lf 11879702671)) (lf 9298167940976811278492) (lf 141304359002337)) (node (node (lf 117108525703317) (lf 87970325725196) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 15906676933) (lf 3211601)) (node (node (lf 88521223397517) (lf 8781532962685419290638) (lf 88521223397517) (lf 88521223397517)) (lf 98531217821735768159698950) (lf 9298226494919463764140) (lf 756690508969213980)) (node (node (lf 8265006124671624773776) (lf 127554087092256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 51132995510293) (lf 1153058410180968632) (lf 9150296715071022415900)))) (node (node (node (node (lf 548871) (lf 8412724189696705167388) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 1441840) (lf 11745419399) (lf 11745419399)) (lf 118211594469526) (lf 68727732019293)) (node (node (lf 113811198713999) (lf 8117197971152999383048) (lf 113811198713999) (lf 113811198713999)) (node (lf 106114751783081) (lf 122060555403356) (lf 106114751783081) (lf 106114751783081)) (lf 9371954918371161129118) (lf 3244301)) (node (node (lf 14429708439) (lf 8560172032700990390284) (lf 14429708439) (lf 14429708439)) (lf 12953575611) (lf 66527500754985) (lf 3211631)) (node (node (lf 52228882915343) (lf 8781370836397368541204) (lf 52228882915343) (lf 52228882915343)) (lf 1695949) (lf 132507192107241) (lf 837761899331797032))) (node (node (node (lf 13221601413) (lf 7822176178857304195102) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222793) (lf 108864805060676) (lf 101716705222793) (lf 101716705222793)) (lf 14832853147) (lf 1153060609204256988)) (node (node (lf 720655664502898824) (lf 8781532959386884407304) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 169332575764533) (lf 8781650099156684619868) (lf 169332575764533) (lf 169332575764533)) (lf 123710025212065) (lf 3277083)) (node (node (lf 828750302635278472) (lf 8707854071681992327180) (lf 828750302635278472) (lf 828750302635278472)) (lf 141300197744801) (lf 1117024664621465768) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 8560280123490093989908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15906480269) (lf 2056403) (lf 1008922874427998292))) (node (node (node (lf 13355901063) (lf 1080987067414741036) (lf 13355901063) (lf 13355901063)) (node (lf 1941677) (lf 127558113624156) (lf 1941677) (lf 1941677)) (lf 12839492372788973043740) (lf 1148555359906676926)) (node (node (lf 46732801155093) (lf 6493893502061884063756) (lf 46732801155093) (lf 46732801155093)) (lf 8120639541) (lf 15638241507) (lf 3350935)) (node (node (lf 1286173) (lf 8707583856803861233678) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 1639370194860933164) (lf 16107307075)) (node (node (lf 123708011454623) (lf 120956614574106) (lf 123708011454623) (lf 123708011454623)) (lf 16040714383) (lf 16980549845) (lf 139654084034686))) (node (node (node (lf 221195) (lf 1135039062526099552) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 8707854102468317904964) (lf 16040452263) (lf 16040452263)) (lf 69825498701915) (lf 141304358772929)) (node (node (lf 117110136348821) (lf 8707583855704349605900) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 61029942616163) (lf 3359063)) (node (node (lf 121506572230797) (lf 122055320911886) (lf 121506572230797) (lf 121506572230797)) (lf 1035945575395639430) (lf 13503516619794991923246) (lf 963856091828633628)) (node (node (lf 15369347241) (lf 108862389141536) (lf 15369347241) (lf 15369347241)) (lf 117112149942421) (lf 8523849851) (lf 8486258964412544385052)))) (node (node (node (node (lf 1204359) (lf 9371954881531346681884) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378440712) (lf 8707755012281399296048) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 6376104027) (lf 14020102025499227619420)) (node (node (lf 927837191354318991) (lf 7305604282303086018568) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 132504104607919) (lf 140752253354076) (lf 132504104607919) (lf 132504104607919)) (lf 6510338141) (lf 3162383)) (node (node (lf 18143619768341) (lf 8191246158425383026700) (lf 18143619768341) (lf 18143619768341)) (lf 12819325103) (lf 7047258153) (lf 3482023)) (node (node (lf 105014166282395) (lf 120956211920916) (lf 105014166282395) (lf 105014166282395)) (lf 1695939) (lf 141303419347177) (lf 131952939237420))) (node (node (node (lf 1105927) (lf 9150539910550412492830) (lf 1105927) (lf 1105927)) (node (lf 12550791341) (lf 130855037943876) (lf 12550791341) (lf 12550791341)) (lf 14698569883) (lf 141304358985967)) (node (node (lf 792721505079361672) (lf 8191246156226359771144) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 134152768102548) (lf 8781713149551467921500) (lf 134152768102548) (lf 134152768102548)) (lf 123709958095008) (lf 3522857)) (node (node (lf 85232590957988797898440714) (lf 8707908114877520871436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 141300197630113) (lf 16040960235) (lf 3416479)) (node (node (lf 53330676293661) (lf 96767358402586) (lf 53330676293661) (lf 53330676293661)) (lf 909391) (lf 8389599349) (lf 131955757809750))) (node (node (node (lf 84122371432583) (lf 8412670162993851039802) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577741) (lf 8117459212916736180292) (lf 130304007577741) (lf 130304007577741)) (lf 121510733455517) (lf 70927023841345)) (node (node (lf 83418980840616371454885892) (lf 8707502790911056789516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8120639513) (lf 134706081112293) (lf 3227973)) (node (node (lf 15944730714125) (lf 108861181181966) (lf 15944730714125) (lf 15944730714125)) (lf 11953940565910645915652) (lf 132507057823949) (lf 1116999920441557020)) (node (node (lf 106113677893777) (lf 8781695098869074690074) (lf 106113677893777) (lf 106113677893777)) (lf 14430150867) (lf 16443416757) (lf 1080958478769815576))) (node (node (node (lf 1206988891270258698) (lf 9372081019704308629600) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403384938639) (lf 9445777908613570691140) (lf 131403384938639) (lf 131403384938639)) (lf 69825364451359) (lf 141303956250817)) (node (node (lf 7822230220957683957892) (lf 8191147079233580695564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325083) (lf 131407277777095) (lf 3277149)) (node (node (lf 121506572181645) (lf 140747018862606) (lf 121506572181645) (lf 121506572181645)) (lf 4765294601) (lf 140203907735783) (lf 1116978479159509020)) (node (node (lf 15369412781) (lf 127554087092256) (lf 15369412781) (lf 15369412781)) (lf 1098999269653364932) (lf 8523833403) (lf 8264979100320919928860)))) (node (node (node (node (lf 1409392645) (lf 1080990364875931676) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 129754184122416) (lf 97318121824393) (lf 97318121824393)) (lf 6376087635) (lf 141304224719085)) (node (node (lf 97316511015053) (lf 7231916385199915925512) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607917) (lf 129757942218856) (lf 132504104607917) (lf 132504104607917)) (lf 6510338081) (lf 3326223)) (node (node (lf 84122774184073) (lf 120955675049996) (lf 84122774184073) (lf 84122774184073)) (lf 17114325167) (lf 132506789404841) (lf 3539315)) (node (node (lf 105014166282383) (lf 108861583835156) (lf 105014166282383) (lf 105014166282383)) (lf 1925315) (lf 1153054011731837104) (lf 131953878761530))) (node (node (node (lf 4764852231) (lf 1144046257351671838) (lf 4764852231) (lf 4764852231)) (node (lf 15704998060) (lf 130855172161606) (lf 15704998060) (lf 15704998060)) (lf 68725987057755) (lf 141304358756543)) (node (node (lf 10134659219) (lf 127552476479496) (lf 10134659219) (lf 10134659219)) (lf 1515687) (lf 15504023779) (lf 3391797)) (node (node (lf 102815008776339) (lf 8117234003248553295886) (lf 102815008776339) (lf 102815008776339)) (lf 1153027620231053472) (lf 16040943843) (lf 3383707)) (node (node (lf 10625756967207516209176) (lf 120956614574106) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 7449862223) (lf 8389566549) (lf 1117015862554853472))) (node (node (node (lf 6198790635083801870468) (lf 9150593972437638709312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61027123601455) (lf 9445624786226239815748) (lf 61027123601455) (lf 61027123601455)) (lf 139103053717661) (lf 70926889590881)) (node (node (lf 99516339626131) (lf 8707529812508821061644) (lf 99516339626131) (lf 99516339626131)) (lf 16711622837) (lf 16443580645) (lf 3162443)) (node (node (lf 51129505521685) (lf 7305793436785970806798) (lf 51129505521685) (lf 51129505521685)) (lf 1026937276495052932) (lf 9298240007368016167116) (lf 131956428505099)) (node (node (lf 123708011454617) (lf 107762877497376) (lf 123708011454617) (lf 123708011454617)) (lf 14430134419) (lf 1693419988130267192) (lf 7895918118056491204636))) (node (node (node (lf 918828891648401540) (lf 1117024664419237990) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365801) (lf 129755660517446) (lf 26941189365801) (lf 26941189365801)) (lf 105785658228184424664121374) (lf 9482770506747171569856)) (node (node (lf 5838725143) (lf 108861046964236) (lf 5838725143) (lf 5838725143)) (lf 137451705688218) (lf 131407143297191) (lf 3490145)) (node (node (lf 990879889489035404) (lf 8781650056275731136526) (lf 990879889489035404) (lf 990879889489035404)) (lf 565257) (lf 131407411994799) (lf 837756401773658142)) (node (node (lf 125355869667460) (lf 8560280130087163756576) (lf 125355869667460) (lf 125355869667460)) (lf 1761367) (lf 16980598971) (lf 9371783744745506291740))))) (node (node (node (node (node (lf 548869) (lf 9371900838335818137628) (lf 548869) (lf 548869)) (node (lf 6912548903) (lf 8781650066171335786528) (lf 6912548903) (lf 6912548903)) (lf 122609976533143) (lf 16846119099)) (node (node (lf 9961593105863866925062) (lf 76974940848136) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 8560289158177139441734) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9371954918371161194702) (lf 3383707)) (node (node (lf 10671546515) (lf 7305793435686459179020) (lf 10671546515) (lf 10671546515)) (lf 8523341883) (lf 7047274597) (lf 3195245)) (node (node (lf 34636831121423) (lf 87970862596116) (lf 34636831121423) (lf 34636831121423)) (lf 876623) (lf 8855513644349823500462) (lf 1116979578671136798))) (node (node (node (lf 13221568645) (lf 9298275991627431346204) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 8781641067768174051376) (lf 12416524425) (lf 12416524425)) (lf 14967087323) (lf 1153060609606975708)) (node (node (lf 97316510998665) (lf 107761266884616) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855234388183685070992) (lf 140753461313646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8657838113) (lf 3408153)) (node (node (lf 6789122479188201341064) (lf 140746884644876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11806492703664705568800) (lf 9150666052579048063144) (lf 3449251)) (node (node (lf 122606218043535) (lf 129752305074196) (lf 122606218043535) (lf 122606218043535)) (lf 13758931085) (lf 2007267) (lf 1116998270368809024))) (node (node (node (lf 10134610055) (lf 1117024660258488360) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 1949806) (lf 11879686285) (lf 11879686285)) (lf 12839492374438441861204) (lf 1153061709118554302)) (node (node (lf 945840594210685075) (lf 8781650052977196253192) (lf 945840594210685075) (lf 945840594210685075)) (lf 104465954029718) (lf 64328745918533) (lf 3359035)) (node (node (lf 981886983952629915) (lf 87970459942926) (lf 981886983952629915) (lf 981886983952629915)) (lf 811075) (lf 1941613) (lf 123154966773771)) (node (node (lf 123705863954585) (lf 108861986488346) (lf 123705863954585) (lf 123705863954585)) (lf 13893165199) (lf 16712114389) (lf 131956831551590))) (node (node (node (lf 756688309946753156) (lf 1144046259633373248) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16040468655) (lf 130855037943876) (lf 16040468655) (lf 16040468655)) (lf 9298154428528259072156) (lf 141304359002305)) (node (node (lf 99516071190661) (lf 87970325725196) (lf 99516071190661) (lf 99516071190661)) (lf 16711622825) (lf 16443547845) (lf 3293521)) (node (node (lf 121506840682651) (lf 108861181181966) (lf 121506840682651) (lf 121506840682651)) (lf 127008023044231) (lf 9298240007367613317292) (lf 810733704497758236)) (node (node (lf 8265006124671490523280) (lf 130852622024736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12544308434414017740820) (lf 140754200461496) (lf 9297870667660967264284)))) (node (node (node (node (lf 548883) (lf 1080987066340999196) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 107763951239216) (lf 15503581351) (lf 15503581351)) (lf 122060220711062) (lf 70926889492573)) (node (node (lf 783713206245908614) (lf 8559919828922833928200) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524493969) (lf 127558113624156) (lf 97318524493969) (lf 97318524493969)) (lf 9371954918370892693662) (lf 3260685)) (node (node (lf 14429642887) (lf 8707745985290935238668) (lf 14429642887) (lf 14429642887)) (lf 12953575599) (lf 7047274537) (lf 3285391)) (node (node (lf 52228882882575) (lf 96766955749396) (lf 52228882882575) (lf 52228882882575)) (lf 1679555) (lf 141303419363565) (lf 131952670801960))) (node (node (node (lf 1220741) (lf 1080956280149180446) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 1605700) (lf 128104984289417) (lf 128104984289417)) (lf 14967070931) (lf 2089087)) (node (node (lf 792713258540826760) (lf 9445615746041636225032) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1387172460663054356) (lf 9445732885811436437596) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 141302345490593) (lf 3277089)) (node (node (lf 1269787) (lf 8781641047976964751372) (lf 1269787) (lf 1269787)) (lf 106115288670369) (lf 1117024664621449384) (lf 3219847)) (node (node (lf 8191210140627843104910) (lf 8781641052375011262484) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1062970472097415308) (lf 1859795) (lf 131955623592020))) (node (node (node (lf 13356032135) (lf 1117024660526923820) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 130856648556636) (lf 15906218125) (lf 15906218125)) (lf 12839492374438441811996) (lf 2105473)) (node (node (lf 83417800140907063963435012) (lf 7231763265011608305676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362543145) (lf 130307497681093) (lf 3440961)) (node (node (lf 18143888236565) (lf 96766553096206) (lf 18143888236565) (lf 18143888236565)) (lf 1859779) (lf 1639378441399517228) (lf 16107724944)) (node (node (lf 88521223381137) (lf 127553684439066) (lf 88521223381137) (lf 88521223381137)) (lf 794703) (lf 16980549813) (lf 1135043455203901560))) (node (node (node (lf 1155085) (lf 1144046261780856928) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 8781650085962545086532) (lf 12819226767) (lf 12819226767)) (lf 69825498701911) (lf 141304224751809)) (node (node (lf 6641530511650192507012) (lf 8781370831999322030092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 172631513350203) (lf 13208337187768711561254) (lf 3490139)) (node (node (lf 88521223348365) (lf 127552879132686) (lf 88521223348365) (lf 88521223348365)) (lf 8486466157489704943750) (lf 13503584176538449985582) (lf 1008892088102420508)) (node (node (lf 15369412777) (lf 8117459193125526880288) (lf 15369412777) (lf 15369412777)) (lf 134705007206597) (lf 8389615707) (lf 1080956280014962716)))) (node (node (node (node (lf 1597587) (lf 1080989265364287516) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 120958090969136) (lf 11879653543) (lf 11879653543)) (lf 6241869907) (lf 141304224768237)) (node (node (lf 927837191354310790) (lf 84671522357256) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849681) (lf 127558247841886) (lf 132503030849681) (lf 132503030849681)) (lf 70925010329693) (lf 3211535)) (node (node (lf 31338296188949) (lf 8560181039900245147660) (lf 31338296188949) (lf 31338296188949)) (lf 12819325087) (lf 8121032745) (lf 3391859)) (node (node (lf 122606352326811) (lf 130851816718356) (lf 122606352326811) (lf 122606352326811)) (lf 1794255) (lf 132507057856689) (lf 131953073455150))) (node (node (node (lf 1006706695) (lf 1080987066475216926) (lf 1006706695) (lf 1006706695)) (node (lf 12483674284) (lf 1622086) (lf 12483674284) (lf 12483674284)) (lf 16846119067) (lf 141304358985951)) (node (node (lf 1204243) (lf 8781541966586139164680) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 8781695136252470034526) (lf 516153) (lf 516153)) (lf 1153045214564941984) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 8781713105571002810380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 869299194036617376) (lf 15906726115) (lf 3441021)) (node (node (lf 53330676293657) (lf 107762474844186) (lf 53330676293657) (lf 53330676293657)) (lf 647183) (lf 8121131109) (lf 1144031962760986710))) (node (node (node (lf 92919001325703) (lf 8486457139288823463994) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218125) (lf 8191246189211708604484) (lf 15906218125) (lf 15906218125)) (lf 123709890928845) (lf 70927023808609)) (node (node (lf 83418980840616371656237060) (lf 8781289767206029213708) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 12953526453) (lf 130307766132933) (lf 3342661)) (node (node (lf 51129237069845) (lf 1163278) (lf 51129237069845) (lf 51129237069845)) (lf 1026937276964839618) (lf 132507057627309) (lf 131952938606636)) (node (node (lf 123705863938193) (lf 8117360113933724549152) (lf 123705863938193) (lf 123705863938193)) (lf 14698586323) (lf 1693423836756607080) (lf 1135039057694261272))) (node (node (node (lf 9887652997285959254020) (lf 1080990369707769956) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 120959567364166) (lf 131404458745999) (lf 131404458745999)) (lf 69825364418591) (lf 141303956119745)) (node (node (lf 7822230220957885309060) (lf 8560081960708442816524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16845889723) (lf 128108608413863) (lf 3162463)) (node (node (lf 720662262378037388) (lf 8560280120191559106574) (lf 720662262378037388) (lf 720662262378037388)) (lf 860231) (lf 132507192058031) (lf 1134992877669023772)) (node (node (lf 15369412741) (lf 129753110380576) (lf 15369412741) (lf 15369412741)) (lf 990909030104334484) (lf 17114833147) (lf 8412553052910864777244)))) (node (node (node (node (lf 4630618117) (lf 9150620974244193681436) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 130853695766576) (lf 128104447402121) (lf 128104447402121)) (lf 6376087579) (lf 141304224719069)) (node (node (lf 88520417992841) (lf 107761266884616) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751733905) (lf 130857453863016) (lf 106114751733905) (lf 106114751733905)) (lf 70925010329633) (lf 3195157)) (node (node (lf 88520954929289) (lf 122055186694156) (lf 88520954929289) (lf 88520954929289)) (lf 17114325151) (lf 136904835915945) (lf 3252619)) (node (node (lf 122606352326799) (lf 8560181044298291658772) (lf 122606352326799) (lf 122606352326799)) (lf 1925339) (lf 1153054011731804336) (lf 1116994971833925690))) (node (node (node (lf 9597689991) (lf 7822257249148155150376) (lf 9597689991) (lf 9597689991)) (node (lf 15704998062) (lf 1802332) (lf 15704998062) (lf 15704998062)) (lf 68725987057749) (lf 140204578824383)) (node (node (lf 10403094675) (lf 129751499767816) (lf 10403094675) (lf 10403094675)) (lf 1515671) (lf 15772459235) (lf 3522869)) (node (node (lf 120407194820755) (lf 7231817309306648477710) (lf 120407194820755) (lf 120407194820755)) (lf 1153027619828400288) (lf 16846282987) (lf 3408255)) (node (node (lf 88521357631633) (lf 127553684439066) (lf 88521357631633) (lf 88521357631633)) (lf 6375989263) (lf 8389566517) (lf 1135030261064368224))) (node (node (node (lf 684626317392527492) (lf 9298167925027583557696) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026184060943) (lf 120959433146436) (lf 61026184060943) (lf 61026184060943)) (lf 9298167940976811344076) (lf 70926889590849)) (node (node (lf 117108525670547) (lf 6493947545257412608012) (lf 117108525670547) (lf 117108525670547)) (lf 12953526441) (lf 15638241477) (lf 3195211)) (node (node (lf 51129505521677) (lf 107761669537806) (lf 51129505521677) (lf 51129505521677)) (lf 8412670172895966150788) (lf 9298240007368016167084) (lf 131956428505155)) (node (node (lf 123708011454609) (lf 1310752) (lf 123708011454609) (lf 123708011454609)) (lf 14698569875) (lf 141303956283625) (lf 8264852999531353325596))) (node (node (node (lf 918828892453732493) (lf 1135043461646352504) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 35737416622125) (lf 130855172161606) (lf 35737416622125) (lf 35737416622125)) (lf 105785658228184424395685918) (lf 9482770506746634698944)) (node (node (lf 10268893331) (lf 1146892) (lf 10268893331) (lf 10268893331)) (lf 1564735) (lf 1071984270166999206) (lf 3514795)) (node (node (lf 1302559) (lf 8707908115977032499214) (lf 1302559) (lf 1302559)) (lf 7046995977) (lf 140203773485231) (lf 954849992085504030)) (node (node (lf 125356406538372) (lf 8707854082677108604960) (lf 125356406538372) (lf 125356406538372)) (lf 1540282755446358038) (lf 17114816747) (lf 8265096193911231774748))))))
set_option maxRecDepth 524288 in
private def p18661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd661a4835886db0d2c1b6436986960da2260c34f09810d5e1a4835686bf0d241af435d86920d72603c349180d01261e680489627093458c45258a4a2c4a562c34915890256051826503260254608c3990471303e1228238981b09140fe4c0b83f2174c0d74c09844a07f2603c03307460fbc273835e980b0f141d04be988562fa2601c02500311c461c6839708c11be637c871089b709140fd44cb8996136c2d84c0187460d6e1a4835a97ff0914132823704720e642a28bd501292ff6318856e97f714cc12c856c97f30cbc5ba4bf78bfa08f25bac04116e92fd6012822303f92fc60528bf096eb010c16340a981520eac5ba4bf38a6615ba5f8c3ab02e62fbe010807a97db059c3164beb84b208e2033c22f00cb0194008806684eb08a41634049809209d40494be9885216c2118c231058d2eae33f8bab0d011aae39786aa97cf092c5c24be58a8608fa2efc5df0d052f8e4d888e511c2054c48049b1936205440af89bc936327840ac89b08d171cbc3454be1869a0e825efc34900660d6a5eec32514912f6e2c48acb047d1806300864897b309bc1634bd7807e008c02e46bb8df2096435d828697ab0c5c17e4bd384e62b225e8c31b062e2dea5e7c5450b612f361d88a369797092c57c4bc9849608f25e3c3d50b611c5e38b85a2978b09640bf8b88969b0d245a64bc3977a16c25e0c10116912efe37986e496f3068c5bc47078e0e1cbc3724b998cfe2e642c4471f87461c7a34fc72f0d3d1c7e1a4871f08bd2c060808b008e3f0fbc1f48bb28d431c7c35046fb8e4a1bea5dec34f0a860e825dcc54517712eee1a780189773150c2d84bb7807e02640494b9184e62e425dac03f0042026403046b18d9a1ac25d9c3a1176314fc29e85b095132d9c16385e10d0506e614381b904b205fc04b46eb876a0ecc54446a78d4e1baa5d7c4310a7e0e825d6c433028d2db62578b6c8c87190c2464bab8b8618aa586c3a316192ea62e685b0972700ac5c94ba7869e16c25d2c259174715045d0c24b04712e760b28b9d00f52e7e1708336973b0e440a24b9b8242017a5ccc25906460a1a5cbc39f047d2e360158b8c8d271b343494b9584e62dea5c9c24b01011c3e2c986350b111abe38786ae8de71cbc3794b918a8216225c7c54107412e3612581f89717109c2464b89812a025c01f80b4970f109c31c84ab09192e16139854104712e0e01f809901212e061a483a7005a137c1ad4b7f817e18b25bec03f013e02425bdc541047d2de605f843302892dde1d5809b16eb05cc03d4b73870e2d925b8c22700c52dbe15581fe8d5b1c3c35649e9894627a25b6c63909192dae013806296d301141b54b6596ca01ca5b3c32d06660b1a5b2cacf0a9d2d8e17b860896c32a3425189f296bf049402f4b5d89ea0daa5adc113036e018c109828896b309cc0494b578df21aea5aac37115012d4e1d6808096a30d2c566836b06da0f0c00c83dd08152d3e118812300c52d3601883a307e20d62571c3a915c52d2e034801d02b601c25a4c06100be0b940944b478332067416347098df21c225a2c3a70101123e019835c8917123c1cb848a968704242054b4181c62cfe16d82b496531a4c36686e88e772ca439d4b3d8d2e2cee3978706967304c4178473d8e7a1cea173c2e70bc92cde20f818d02652cd60ea833c96671b5c0394b318d521a22591c3d508191b5e34986cd0dad1b4636886d30e711b1e39e86c68ddb0dc450842af85ce2c8a08cc119055d1afe18e858687ff16e41ff85dd16521bb2342c6850d7d2cbe2fb8644965b0b5c595c5cf05692ca639e87208d9f1b3c392c7270e492c9e2e58626835f0b5c15a41ab83560b0c0d74983930605644ca4b258b9e189a58ec5cf0bee189a38ac4bd09d11c0e38a87028d7b172416e85e482331af408c46a78e6a1a9a352cb1d0d491af635e86a68d8312f428046bd8e6a1af2343c6870d820ae2591c5c30bc92c8630185b0963f17c41774b1d8e7a1bb258dc5f70c8d2c6629d823883cf05c40f346a38e1e1a8a316c42d028918a631685a50c512c5e0828b1587aa102a589c5c515dd0cfe2e6862a867b0cfc15d833c96230b9c2e385e8961f218c43f865511012c360b883f108c12c2e0cb8b09817e0512583c02d00f52c162e884e896070b941194b0185c20714096433186620cac1634aff84ae0eb4015807c8dab1c7c36a42df85be08cc57ec2c106712bee1d5802902ea01ea2f5c2e30bd52b160168ac486d70d2c1b54af9805a0e9c03e4af185ce17aa2b9caf10586192a1fdc57307420f6c241860108160b0c32443f787ee16a41fd4af78b4a16b41fa4af584a201f2579c10715992bc620585ad0c892bbe17385e885d30ba42f44aed841e2bae25e84fe95d317142f146b9850a1a2c39786b895cf0244049806100be043418d82e515992b9634786f58e1e1bd21ebc3d70b612b8e29d83a095c314d41d04adf84be021a56ec433074101ce0348072810f01ac0434adb845e018236cc72d0db12b66111806095af00f40434ad584560182569c6890d2b1cb434a4ad1823e0b1a354c72d0d512b3e38486f90d211bf637f86fc87ff0f4c1ff4acd84160b1a565c3190c060bf2564c3cd012d2b1e0f88018958b0e9c1ad4ac385ca04142068abd02560f0c022836a95830b840ec812c957f082c27f4abd820a102a0f5c1eb0031) (ReplayFast.packedGroup 6 0x1cfa684c3b70111341e1bd837707022292682ca431a070dec5174d01826226ea342c6850e7133fe286881c99fb1b1c3984cfb805e03ba67cc379117933de1bb8381116133d61bd837714a5210e42188470a2a21e2421c5170a22210a679cb7500c533c629983b50d8915362a684c306b911fe0bf83fd08fd33be121854e99db058466f8ae595ca1122234c41507660e2a231c463072211a264fc25f193d3386345869519c201c2085c10b0202017a675c01f199932960108ca499d310cc0cb848899cf009c2bc4ce58a7608f2671cb2907a13386000808499bf00740b0807099bb007c0384ca5875a32922b3c3cd176d157e2af83930acd336e10784fe8bf717e42fd83a08dbf011436f4cd986920e8c1d04b118a4a2c441ae46818d0219fc2e18aee981f150460746cf861a0bf2193c04b078e024a180c65506060c9a168c3010cbe0b442ed86cf064d331e29a85628c9317dc3244c098066137c6044bff8066331a04ac09517fd335e122839f085a10ac11c823d04c60bf266ac63110dd2bd60158af48f731ee45844cd3873e11820bac02902ea0202613c3f3184d33460b48b08999f006c666c15f00e1052621681489617058c5854ccb8796067c0484cc98d3a1ba2663c4e5180133161e584889987106c1c54cc1803a01ca35bc6950d6d32fe1a584bd00320db41b583c316852dc60918b70997b12ac2324caf869632ba65dc4f7058d32e61e1836a996f00540314b6f89862dba619c0a7186532d60fa80f2983714d42c446dd98361b72659c5fd05f931561d68c54834f069c0484cb1872608e2650c43119410eee01e83bb010932be1e28bb2995b097c0444579878e01141b5857906d1325e0108c9695bf0f0456f4cab88ca11842e685f90b6132a630183190c8d1ee618b814886c71ecc1b187b8994f0f2c0d18b82994b029c12a807c99470f541fc4c9d805a0e9c64e44cf899e13842d84ca18a8a0e8264fc181078202242b686f90d352f065e0805e993b027457a4c9b874e2e4a64cc02d074e325e0538af4992b0ea42b042318a66153210fc21f04612b8e2138ae297b309ac5ec4c4b87ba103224cc4991895168e36585a2830b061420f813299270f1c1a58ae28d33106c0c08699026532460918b7498bf0d2c62f4c8f804a017c03182230161323608e82c69917013c1634c87877e321a644c0b901a1321e0c4808495a702145698070990b14d456e4c8385b604b2640c239047a082418a8278892f125c2234c7f8042029403d4c21875a095c01580808daf1b5c61046a38d461a3a63ec25f031931862e48c6098f70e9426b8c1280cf02ac0334c43804a310a63cc24103f906361df818d011131de05f801898eb03bc2ea80f098e70f641fc4b7d833e0f2c5be4049813e0f340248b4716f931c604f803f16b30f345ac4c6f817e1c9a636c5390a6e16c2633c3a918cd31ae0fc81fd09c60ad2634c5110fe1319e2b085650c42167a632c4ff0b5e102a631c2490ac103de1d280f68b0f14d41e2858d0b0d318616e85e698bf14d460240f789ca2f7a079c0f7002603ca62ec24d03f9316e29d8249047131660c9809697c310d42d8462384e62c4a30dc6230c362fa45f085b098af064c6144c3f82aa30fa62ac24f00f930b60138c2c98a718742d84c51874a13946094ba985b20ad22aec34b074a135c1d0836b06d20d5c2ae84f307aa17ec5d44c4f806613941af4c4d8d061a042fb864c8e070c64301864c85731c0c15c4c4b882a1122568c12515a1312618a82fc988f0e9427085650b9a0d7a622c5cd0c4d30ce0158c32988708ac02e4c2d808a017a38dc5930e3618e46164c41858e1ab6083810b00311a663568699010930fe05c8132987b183c2a84add87922b7261dc60f0a9d30e658b8368986f00ac61ac24b00f130ce1238078960f0e9c5834c31848e2be2617c6330d9a1d02616c39f0b0930ae0ac80749853058c5844c2787da16c203bc161003a01da573c16315cd309626984e70b61308e219871a98430f941aa4c1f8c7219fa60ec11f0439306e37c856c9833009c60bc04500c1300e354841b180604ca60ac6a9083604d4601c00f0d892fe6012822300b92e461948bf8970f0e8c01883f106bd2db61e2858789ea161a5aec3c506d12d3e26684f109811b463688614966f0f1c025809695cf02fc0784429885210ac26985b0958701cc00080868e6b097c56b4719831a1c64005c00b01091cce299825f0add08b602586de843b087411682c68e5f0f1c02580908e5b0e8c6094727808a0d2c6014579807e2b9a1fdc57907f51c3e1ea8ac2812b091404a453f8a7e1c3a38ec023169d1c6e1e48b6c8c870f24321471980da2cda1aac34106a90d961a18364826f01b409b413580da04d2099c06d026502260358088810b01ac042407180d201c203ac06900e901de03480768dff0f345c846eb87621baa36fc3c516b91b4e1e48b868d971b4c36546b58da61ad2366c7270dbd1b0e39386c28d3b1b3434e438b8e5e0e2a212c6ff08491b6e37f86da8e2f1cd438b46f78e6a1cca364c7350d911b1639686c48ddf1cb437b45a38e3a168a370c71b0b451b7e38c85a2884b1bbc212438b8dbe0e2a36ec6e107151b1636e838a85731b1415c46c38d860ae256bc3bb00d62b5a609c02706b52d0e1ee8b42891f0d24247436f86960dba1f0c34d07c1)) (q (ReplayFast.packedGroup 6 0x37ae1c98ba09bcb01b46f24cbd884e32f26f4c4f506dd379e299854e9b8b00ac12581fc8a7f14fc2d8439580da3712091c1230729379620d8cf08187030c00c4de3864a129c0dd4de18946288a67dc03f17a530be1138219058d2f6612e8c2e8d671a1c3598214872b0ac467d41ad803202f45ec4111823a02f4088409381260e541cc83cb003208fc0478107820e06b265dc49d16c11c7638e8cbb06d5375601282271ba935ce1b4836b16e2101c6b94ddf835209de13b8b369bbb2d0c00c4dcd883637326edc3711225376612081f89baf18e42c986fe9b9b054c2244d75875635d2564c27703522b2213ac06d083635c467886e28437086c13a4d779ae2300c371456f8a661b943868d570ade18bc6bb431786e20df46e688b1062e375c1158bb49baf0dc46e689129bab0ac40fc4dd3875605b45c9449982ba0f9424c4dd182da10b62168146829710cc0a54dcd9b9a0df44504dcf99560e826e6c317078e2e0c49183c7170608b46e68925076a2e26299804b078e0da4201840717060dac27b84eb004a08ac39380631b9e2e2412c8bd90ada0b6c38681ff03f22cec26182410461373e0d181a9018e2dc41634dcd80960f1c1b48dcb96861c9a18bc317078e2eda5e0c099004234b25dbc37b06e229ea18bc37d06f622f45c18920835b0c5c09e81ac970700fc04c802117062f045db4dc983ee0062525c1fb165a0aa20d3c01303f9011e02381a6938327040ac8a4e93c305340ad89b114962de44ca498593c205844c24aad876a0ecc5564dc7876a0ec445b4bd782422f5a631c53b18c5282624a84a114111f461c687d09b8b0ecc20f86c49b87165c6a84aaf893a129c5574dc1974e00626dfc22700b92f8621b8be09b7b00fc6ddc09f1735312611e8c490471356e24e8d5a9b730e441cf85649b6f1b946ae4d8399c601c26bec3cb012d052e05f814a97fb0ef45fe40438156010a316c1630c591a660a98698982b01b460a4c0380da300a561c3b715850b462da82d08e370f2438d4d69895e35f2051c37719f1025605180949a9300946b4407b813601ea284c3071b0513be28484ee981309146044c23832e308a0bac3ab02e9345629d8d14969f00b46a4435f874e0d7a2a1c54309812c8e2e78b408fa70414591453d8a7a2d3a3e8c3990ac51eae3e887ab0cbe1f4a6d0c24d1b4136d6216816708c936ce19282869b630c3c13c4daf8a76158a6d6c22b00c911ee20a847a9b5714cc2b64beb84822faa6d4c68b1b4f1b946b84da5861a078a573c02302422b9a35fc6bf0b0931de011834b18ed307625e851b157d2dfe25684608daf007c36b8cde968b12841e8421d805a2d120b5c16b16fd033e35180ce8087010c02f8c1d00c1010e021804115a208740324da3882a33b25cdc02317352b660128ad89b4300941158d9f89b207f2594cd71165235e256dc02715b536761e183a09b3705141cb80909b33036400c4c958a7632525d3c34d174d365e1d5824b02e9365612b8564991305a45bc414f829e32226c9c5c70bc52ece5d28ad688a30d241f4845117652c2e2198b0a989f0e946274d91804e0d626c7c0bf0285303e1a5804f0031160e08281288aff15fc2c183a084cf099c60746158be218526c6c5d501d62cfa6c5c5b70a26176616985d882ef038c0bb4d89863a192a6c3c5ed0c6530a61e08c28831b33240c64d838bea18ca693c5911a4d1b0e2e48d82807700e401d86c281ab02e406a4d8585ba0ad26c1c2dd0bd12e761a5834d1a711d263a4801880f7064c0b28b9d00f600541c6809097830c6c02f806102162f040918209058d36062e382e89aff083c13c4d7d8c7a06842464d7b8586102a6bcc15f00e9159e13985669aef124c24642cf85ea2eb2142c285059e0a1a6bac16d010135ce27e82c68d6f1adc1424d7189460f426b6c6190b612dc60128b709ac3012c3738d610df20e242b54c299ada021a608c2f5046d2efe5df844a848f091c608462d817e30a421a862d18ea0fd40784d6f802207f26b6c69b0df215ba6b5c025181906460618191028935a610c81f89acf088c05582a89acb138c26885b09ac7338c66f4d61878e1b9c37186f90dde11f423c817f07fa025c1b7825909d615c26afc0970396024a6aec4951ab70ecc1e84a6f876a0ecc5374d59804e0d72277c207097712ec2774d57876a0f42658c7410c65304604e8265196201f40088c11012532c61328cb08267106c0a981329aab090c0394b7384862dca6a9c10d0815354626c855e9a9f04145a44d4d8866100c06283e09a97026c0cf872e95cb2b9403a4c8b809a322a6a4c3a706b1351e02d82e5024d351632185029a870eac5c9435f805a0d7a6a0c02f040134ee69d8a649a7f1504602c34b180933760a88cdc9a7b012c1e383689a770df445f433b85c20cea69cc105081934de16182bb025934d61b483c3097134ce00881fe9a630e8c1af4d2f85360cf2696c24b00f934ae2dc85da99730c7c32540e9881a32e420540db81d2036c00c4d298736009402180189a4f094c6634d2594fa187e1b88a648bbf187c2ef4d2386f20df45294103820603fc00c4d2196ea006268fc01f00e534762c9852e9a3709b413882c69a330dec49047198d521a541df87189a2f163c6634d15849a08f2689c3b7010d34461bd896e9a1f042400c4d0d804a07fa685c6150dee) (ReplayFast.packedGroup 6 0xb6c6f84bd98346025a5e7c033180102861b880a0978b10cc0d18cc497230de444540a181260de405080a284cb128c6b140a18126302445340958c1e10b2049c095004a00fc050826501252e26583802300be03945a74b7f8d161b946ad4b77894e0f42207c105081d2bbe3838230808f0f2c0234ad582fa051248bc37106f6245a36ec4130db923ae251849511d524ce1da83b3126505560aa89bc932b056c0af899493c3057c4f04aaf89462aba566cce300e50fae1f2899c81e30fac06080f09573088c0128c0b0975292e1f28a9093db088410b82c68267098c608400b8302002c09949e387c61c4206ac2ab01a926a612989a8939f006410682c69353165c11284d91496370a4bec3a909b2318a461cbf7189122ee2538a80916f2924253849b13c505c6213817116fd22d61cf846691670ed44be44478242111a44ac0bf02c603ba30bc6170b610d3e1228223004a12ec0fc8dd50ba613a41a785ab097e312411c80bf04c6348238ec02300c232440324717848a098c15347018626162230cc6190cfd1b560178c0c8c9b31343408aef0b4a19320ccc19918c91ae61b88a7e86ff0dc453c437586e20d4469188b086e70dd41bf837311610dfe45e837586fe0dd453d46b3877e1b1231ec60f1bcd17be55088c30dbe2a02295c37b0a5515f602284c48a9f174c59f452b86e20df452188a1146e089405584c7804a305a1b6c04506d913160558ad88977088c6b5449f8c1e28fa236cc8b080e0dba223cb9117f110b6299854a88470e2422344218242019a1e7c37112cd079e09081e684b7091415241b780960da20cfc23f17ca2f3a0a8c15500e101260248a0c827b2b2c5ca40d189d614aa05dc22b004a1c9c06c80628093034428280bb0092007c1a8834106fa0dc409e81510486067c1a988c1036e22ec1da804b078e0dac275825a86a700fc04f8192833f007c6aa868b0d1201a41a083cb16fa067c46081b7166e0ed46788259082615ba0a8cd25019234ea09ec50518e2366a097c2431489034605d837d06f60dc445e8a7b0193027c01285788177012400f834101922914121837d06e202ec4f6889b00960f1c116836b13f213ac1da825b171227ca05dc04901922914068801f1aaa1a2c3728d5b06fa04bc02583c706d202ec5a18727117502ee02480c9148a034400f8d550d161b9405d8d57148d02ee02480c9148a0344097837d079e128c05d8a93171222e205dc4a7079e124c02480c9148a034409783c700960da4203836b09d6007c6aa837d0d221be40378427017604f408a8259064e2e2405a413d878e012c55388c113521c740d4863d091902ee251804901922914068801f1aaa1a2c3728d5b06fa1a3436a86890d221c24121850500d20d0409e8355098e131452380bb19e104f61a98231148d04be00f8d550d161b946ad837106fa1a44384868904861414034834114fe22c41da85331aae33c4118803f045600946b88cef0926130c26384c506a6018c6868a770c1602ec4ce80eb01c6118a068c50506e20df46cd803f003e355434586e51ab608b453c83cd0d1e1abc3488b57048601bc115802500c6044c55c8dd715010326024801f00de0d4421282431aaa1a44346868b0e122d5c37c86a10dca0dec1be8371117a27d453d803f1ab60f1c1b58a9709d604bc4e78151027a2a7c06480d1134904f600f8d550d161b946ad86910df21c24344824300d20d041da85331aae08c467881150ad6129c26384c50842108c5ec40d1878e00fc6ef8d7281930f1c01f83690806101c06480d106a604f2097c4eb0696068c59b8259022a36cc54f8aa10afa1b4c1d78adc81a3032401283c7007e0da4201840706d604bc05c80c701a2303c5dd811309fe018c6ef8227159904f61188a9f04e61c9c5bd8b37027a031a212c37b153910760b3842c851305c4231425d864a06f20ddc49f064a06ea0c2c1510309096e299806900e61a44344868b0df233c4372856b08da0f420dbc01f1aaa1a2c37286910df21c24344824300d20d046e388b707a214cc67882310926153c2f784c7098a10f445981b7116a11b420e8bf30ad61c5c12d8701097506de20985330796067c2b7848d04b2096c31785810ad6005425d8bed0e0222542108716822f1ae46aa4115876a36aa05dc5331aaa1a443848cef0bde1a343508b570486056c05d80d1036e045c08a82870512097412d86b2817702ec05c842495730c946f18bc5050d15162a28238938f0b5c16348c78a3a166a44bc3b31571064e0128ad480f7064c03d46f1895a109c32145818796067c04b43178af616042934049862e37d4015837d06e2352c024809b06a20d0403d8b771bf21bc44588897118e230445d804b078e0c9c1b5806d083e14cc12c84eb0db91bc601f8dbb0af20d0453c8a7714fe271c4ce84951bca1bc46fb4df99a7615e4692404986e20dec1be8d9b004201226cdc8bd045a22c2024c09b007e017c09280489a972df46a588b088f70ff40bf847a83270044009809b032605946cd4df788360f940ab8448918f0ed41d98dc71a96231a6fac31706fa0dec1b8888b1242244c6f9c03f013e0f1c1b5872f09ee06740cc821f15a201925f6c19317d937c66c682b50b9e118a1a6c34d07b200625afc02516bd0ee629983b9071537be33c833c8dc30c4c3254425884a1b826f6c4a3142d))) (q (q (ReplayFast.packedGroup 6 0xcd4630820f06520364073871705160a344e3820d03fa2eec4058dc88e2f005c6624217842e303c153837303ea0d72107c2250a5e14b40fa820f054d11de3e087b308ee1e0a195c4d90a5d0a66195829886cf0d9c3c8433b93ca26fc0a98a4c85330a6419d830f002e1f7438b429986760c3c00b829886570b6c195822302590cae16d832b056a005c64187ed0e390a7e28286c3053d143e3a987ef0e8a143c40e480b869213a2404c0e70a0a3634421850b097a13a41a483590e8a0e341c983130b1213fa14fc017053e1fb614987dd853608da285c8090a16145c42247c789fa14d41e283130b110a7e00b87c7053e0a7411b47c38a16145c3f6479187c218242d843138626271a14fc7c7053e0a9c3c881f50f85140606c8bbb1b320d2c28047c78fba0a7c14a820f0f1e14343e3420f861e083c4e347dd8fba0a543e4480990fa143c42347dd802e1f7411b47f18fe2143c40f47dd8f2207d414e8878854307440718126853f07bc14f82a10f861e4600b8791051a0a6614c82368a0f141c3ee47fd85b604a23c8c4c310860a8c28a85110f211fd615a85a9018d1fa63288a488fbf21dc28588788fbb144443e47b58fea1fec32b87fc8e930e7411f47458422366221ac44508861eb200bc2db061a005c19b8245086a0b1c13085448e871fbc67f8820886b0b6c1868017066e09145fa82b30e8610d45d38d9916ea2c023a1c2db1682038c2e986cf8976049a21ac74305b60c3400b8337048a09845fa8545086a1b3a3a1c30d138d150e1448a40886b0acc584839b0c0e10d43a18d990b6207d410885428e870e6c1cf8d99041a08e2144c2890e86202423b88148e8711cc238880a85131f7c3ee846f0fd1005e0ee81c5002e36341448a3f0e9236340ee81c5002e0a2415981d103b20c344e38743041a1d140a2843f08861daa3a4cd8d03ba071400b8289056607440ec830d138e1d0c106876f0f5a11140a287458bfa2c4c315428982d60a242fe86ce8e8703640738d8d1b321d243a28743088228fa1ffc1450ede10fc3b541458eee1ec422087be802f0b6c18681d9002e07cc0f4812b16ea018207ec7af0f1e1e143da87c901fa0b4c1ff4017861a0b6c15a85a50d9e174c0a280171b3604aa0a2c1c503a20b6c15a830d138e169436781451a5204aa5fac2db056a049c2e98bf49b33039c6cc4ce78132339a6b0c415092a334a651cca31ac1369e1db8da69beb14ec1268d150ac2158c27184d1118617f45d385b1086a0e82632c3b70302021434a86e318c937c60c48b149bc71b7c676c371146d33861258ce099a70f9467646178b2a185a636c20904f12b861e68ae0917b22f403a461d8726334a30bc61718da187426a855e8c2f15842b184d50992185a6d1c6071891169e2d785a707e90dce1b98a628337066c0d08c2e99fb0e946c844cf8062133c1ad44d78062135a608ccf118212bbe5778d5696ff2dfc5a54c3f99fa0bc2587c305163d127e24f8a4490cb21945878c3f10cd35860228027185a018458b8c1d06d90cc62cc840708060cc2666cc09145d321e6438cc91ab532ee04c8bee8b03012c19385810169312e0138bd7808a018a432c62f10c9217e32c885e941306c465d47b989462822399c3c10e65130626884c0860f02fc3dc42ef860e0bba378c1a10de1044602081108903027c5eb410d821a120222bc1091895114622b845096a3322c5a84cab877a3582626c39f19552b962e883f895b702ac56d46998762313439a43bf877e01ac34a86c5001a321a0d2c159078206046018689199a000400286988297069417a814a8a9b2b9434883e30e121532623c27303462c1a58cc53b1632009401f83491b4613946278c470032089c63383d9035a0fe261cc0450456137c5b58c131ab20e3461c4ddf81322f2a6eec0450325375e04c8afe80171b9400586e2898313e42604dc7875605ce0b98b929b8702740244b3d84622cf439a4dc18b0a1afc3004dbb829a113a677c53319dd32b62d785a707f12c561e08cac8903120458a4db38c1e29226d5c013002a0182432cb0f10ca30fe32c8c3e90cb19444324c3f8cbe220a42fc6510cae217a36dc6db0e511ade35b808696632fa466c4151803a30fc598815098ff059463f4da9809202ba6bec43306963672005c6ab0d2a002a651c3c318eb01141b58c1d00c1307e2578c1e960f00fc6be4a9b82de02945834a8d8b8e328a290c52115d104761fb80bf02462bdc0128b75151a03ac08e8c2f03fe00642e88ba6951b0fdc05f8af718ea37020abc90111b2055c47047a98936125454a45f58ca21ea229bca9b09422a32260c53709810bbe2fa82ee9b47139401981fc9b3700940fe82d9185e2dd406144a582b201c212ec4a504b935de1ee8109018d35ce02583c706d535ae049804889af0e9426b835a9a9712546d14d3b8dca1b8c34586951585348602c80570031338603e8393179133560598bca999f1b9467086e2998b091411b4c918756325a632c3b71ae1313634a86e31ae130463718d5697e70ea462f4acf80aa04b245ecacf046118de1c08a8e8c33186445e88a68c330df45f941b780960f1c1a58ddd036d12ae0a98d76801300240068cf086630cc425585df0b6218dc30c4c0b9b52333a600c4b919a92f3e26f8bce97ef0c7c59b48bd86f622f25f9c38114c52fb61b8889e97cb) (ReplayFast.packedGroup 6 0x39c2828b0300ae140410b40b99b1a0cd4008823b00fa020402a85cf165a01dc421809781ce141418981ef0e861b0425e84ff0f8e1c541e2858907260d6203bc20d165a0154282823b00fa02040088671067a01dc2a985a080ef141416d81210466141a02ac23b00fa020400889c706220cd4189820d05b601dc2e78157017201540968b670ce220846c68177024e0b6c2dc87db100e11cc04b41778ffe16e4408412d85b6083403b85cf0172015411d807d010200446c6833d03b2049e3b585b90ee902e633785e680ab083403b815705b608ec03e8081054200444e38311066a0c4c00b80b903162d9c3388177042a0a240968055173a049a10ac2db012f04b46c68055101e02c458380970e222d82047c03f011d062e106807702ae02e411d807d010200444e383110626005c19e81d902ef1dbc067c39d019e1da20abc1dd0ce60cf205cc011047601f404088110022271c188823b00fa02041898017066a01dc3fd82370fca20a4239828b03b234bc338882080ef363400b8313138e0c44008823b00fa02040ab81f50316085403b87f70fc2206c4008819101a11cc071817680ef08540c5823b00fa020400889c706220c4c00b8d8d053601dc3da80b908e20a74408429b8b6e170440242998ed20e74145c775019f05dc3bc4077802e0c4c19a89c70476062c1508299051601da05cc0b9105501de11d807d010236340c5846302ae090400889c705b6044c1558129065a01da05cc6db102605dc413407793a2249c4d58a95017200740678076853308ec03e80811b1a118c00889c705b604b4560832d07fe2a52145cd8d0ea601141598d8d051608fc0cf839f07c10a2e1888d39081e0f6c38b848c842b062c16d815703ea08ec03e8081054200444e38311062636342e481e90bce2d9c33a86c3025a085414c840f05120a2a14cc311091634e42d783db1a8a14a2145c48f06fe298210ac34b008a049a0c5c157047601f40408011138e0c4419a8313041a005c0ee846f067a193c33b87f303ea205c17f88230b7620843fc87e3104a062c0f487ee831717c40c541778cae0a620abc3350515038e2dc85bd104d02060e8817680fb02041d5815703a22d04071829b0ba6009403e420585a6081410a41578102055c0ee81d915f62f920abc081041a363419e81570ce211bc231415785b60204008823b05420eac106833d0ffa2bec0ab8d8d101e19cc096846700aa0e6c09341578102363416d849317ca055c57d81d9159e3662179c2d31a5502060088d8d05e62c8c61086290ce2200c17985cf1646308431585ad0c5219c43378673138e2d9c3278b2d00220c4419a8313041a005c21f87f9010214242a188210b7211da2a1c46b157a0a22284c335101111de2eb87210e7a142441240818b9e2c8c610862b0b5a00ac0f4805b01021b3c0598b370822150a21fcb230ee50bce0088313041a0bcc19e81d103b236343b5833d03a207640ee877718c21dbc21f8a9508e31974329882885e708ec5b3847108ee039c39d8c348317081416985d90e421b1c39e868705e6062c6c3473b84761cec00b83350542016c02a87491b9237123b1c1e9046d1cee5b38c828db7204c3f38473105519e63e187f08a6f1dc43ba85130ec9141e283851518d1141e40c85170fd511de5b387fc88e3038c0bc423b938e0c4400b82db04760e7c0a381d101c604a203ecdc503d2351c03e446f83ba37ba1c1c6db07050e763b7876308e61de219dc49d13d50a662eb873b0a1108ee19a8017047d00464e38311066a005c0a685370021085e28387de80230a6410681dd067a19cc0a68335002e3634150821704760e741c9833b01020044093423b802e0cd411d833b9b1a005c10683350532077419e8673042e271c23781f5041a0a640ee833d0cf219dc0f4833a88df0b6c6c6814d0756119c69b812907362fbc02a8d98842f05345f18217047d0a660a689c706220cd400b8d8d08de11dc6c7829908e22f8a3bfca0913e10a660a6801708ee0cd412580e7053202023a9c2b301b2039c6cc8bbb07360e745ce87908677210c297833a88ef1ff4237c14d138e0c4419a801703b211bc23b8537972e051a23bc14d17ca055421ac02b19c105160a68435028911be00b8313066a271c18881d9065a14dc630814d1b1e363423b848b173a1b3c3a9846f0efe1e0459285ad0bf60f0c2064781829a1e840a2813113991dfe2218a49137a1974098879e8ea731843de87c10e2e12342188b250fd21efa38bc399047d1b3e1c68391091911de0a68d8f1482118455e85a90b5a189c23b879b0f5a1e0c3df8131088a26f223bc46f08e634043d1446f8efe1e1c3c584410cae2a52230c47708c21e2c23787808c3b292424d8a408a6f05346c684718c3a08fa230c47108e61eda19ac30f138d049e16d8d990032009409342a185b603643fa429f8f5214da14ec65110290a6e16d82a085330e4c11d4295829a2f940aa4157871e0e6c230415582ae260c0b08154841b083414a829d0517005c11b4217872622d2107c38d06d5083614585d305660a6416d86cf065227b41068dab0255083616d8d8d053e0a2c2e485d305660a6410786cf0652271c4f6820d04c22b6415381f3042d083616d80170516174c15986cf0652271c1068cc485330b6c0ec829b1572049a145c0171a2a0b6c14c81d9056a)) (q (ReplayFast.packedGroup 6 0x1a543498adf000235520f7c0851142020c0378181148607bc10682118526316a0f7c211148e083465288ff18f628bc2cb822f00ca0b841b88a37008a305c011899304920a9c187826115a20b1c4ef810516fe07bc1b4421198f6378c517420d845e165c2b48ca518f628bc124853b05520a94055826306e2277c51b834b041a28fc1d48c630ac61354264862116362fa452483a1094e0f0c6008a40841b23fc51789df19d61a2c6d34205892a358a0d2c47d04b218bc2c4418183020ddc51b41819a060214450818118a229120c0c085114223fc0c08a470afa277c013804512ae088c64781a5147e2d343968c071326130c59f815b1bb222f20d2c533076e021445081a504ca26ec6378992830302144508045030213144ef4181810a22841e28b6909f201141b48957030228fc1d1872d1b2217441ea8bb11661060604288a111fe0edc0af8d7104ca333c4c9818118de26ea0fbc027194502160fb808511fe0df45c08a2e8407137c5ef4085810a07de1c08a42810b02141be8bcf145d07be1e18a40810b0e04521837d145e30241c08a43147e006c1be8a2f141a021452083b3092a35746b186e513261a2c26b8d55148902161bc8a37141a0e045218a3f003607bc4ab83b7006e302c4ef81f70d121a2c34a86e515be02141e88a4702fe128427a871b149107de2528cdf13762c2c4c941ef86f228dc1e1837d145e0e045218a3f003601bc029804b1ae608b42c084eb148e09640f78071094a337c0a689bb16f2264a0f7c3b50d221a2c37c86e50ada04540738531148a29242ca855c83bb230c2b141d18a760eb41d0411181fa04420e2c40306dd06d65d48200809f013c27e836a83170f340c541ad887a33ba0c7c1030251062e22d845508ba1c7a0bbc3ef08a105c603586b282af00bc0d641458cc619220a1c2e30bc904c60da84430da20c02096c31b1881049e2df82ac823717246c2410f8b6e177207ec10f1a1d0046081801081f703ec08d40cd81f60f4c06684010d4a046a074c3d501d1039e1da8b44813b027457a40e3845e305a06cc3b7076a235a067c639175502e62da82050ca21ad439585d88077097c1e086b680130ed434a825f0e662b7c0448287050a17b4181800908ea00ec65840b58e0e0f4204bc9d9092a275a048c01f16660d52040c5b90b6a21a203ecd0706e501de05a8d6b0161005e00e801680b30c44187808e80ab088c02a4057922e243202ac0251ade018200bc16119be1a8c06b4011802e004402a82090ec5015616d820d0022363402a85cf165a039c06c82c1066e04840e283390ce219bc33381d903ba1d3c00c8c8b0422015c02c848b0d9e10340b885ad0c56313c195850b06e50166207850b01f9015e235840f08c1015602a82db041a0044160833703a207140ec81dd0672005c6c6846300ae172433a82b51b1e05143ce89bd02621e1202bc2db041a0044160833703b2005c02b80590f420b6c106801105820cdc0ec80170f3e015416d820d00220b0419b81d9002e1e3416d820d00220b0419b81d903ba005c3cd8017041a0b6c00882c106720cdc0d881d9038a11143be864f05e61ca437e84a908e60b6c106801105820ce419b81d9002e1e8c335879c80b3015c16d820d00220b0419b80550672193c0e281d900b211142de85f10c2a1cdc39887250d8e01f403b820d05b600441608337038a07643c3407d860a2ce203bc2f31a560adc17881310ef5016616d820d00220b0419b81d903ba1efc16d820d00220b0419b81c503b21e2402a805705b6083400882c1066e07641828793002e083416d801105820cdc0ec81c503a207746c6846300b2363c3c04059802e083416d801105820cdc0ec81c503a207746c6846303620ce410182b50b66174c02c8c3705290166220864f0286051c00a839701221f143e785131b1601f416987210d0e063c4ac405785b6083400882c1066e07646c687b105b6083400882c1066e07440ee8d8d08c607643d6805505b6083400882c10672193c19b81d1038a005c6c6844300ae20d442c8305026217c417889bd0d96363c39c82b50b66185202bc05508860b6c106801105820ce43278337038a005c6c685b500ae0b4c02c85130a1a01dc30a87370e4a176a03bcd8d05b61d6442a88570ba61d1415a405983b2193c22185b50bb21c8c37b86150f31015e416883f060a04c42f88c3f0c29015616d820d00220b0419b81d103b236343b582db041a0044160833703a2077402c805700aa0ce40e281d9002e01dc335877280fb175c37d84a880ef1dbc3ba860b01c6033a02cc05700aa0834008801705b60b0419b81d9038a0ce40e881dd1b1a1ddc333876f024e0a6202bc2db041a00441608339066e07440ec86750ee5015628286c300aa0b6c106801105820cdc0e881d90a6d015628282db041a00441608339066e074400b8d8d0ba60ad4361850f0cd619c43a982110cf1004602a85050d86015411d807d01020a840088313041a005c6c6807700ae025c1c783910726141428386790ba6372436084bd06cd015e2828b0300b2015c0f780b90a221d5400c40b98ea2006204bc055047601f404080110a0e174c0fb81f5041a01dc02a8505047601f404080111b1a0d6433c871515d6345c19e81d90eea145c3b240779b1a0cd4008823b00fa020402a85cf165a083403b80970172) (q (ReplayFast.packedGroup 6 0x95c610861707da0f5426b404786f213f426f804704ca22fa27ec45b14c913ee278808b81162bfa26ac08309aa0122265c4cb111513c6050804888c72f745064363896a1d1a105ca41194e254a023cb4f074e304c0108099007e2ed402f8b890416118c1b184b5008e2d221ebc3c908e211b41eb44d7978a05e226ac0a112f1133e0098cb68997242463d89208993168c58744c580da330a25fcc131ab214a41c683ed07e613c429f44ad879211b2117c22f004e137c2548d588297052c38e44a99b1a07fa1a4c4a11b0507ce1a481f281870d2406142cf86920b3a095c349025512961a486ac892f0d244e740118692004207ec34901f9063e1a4818e82070d24081449186923662247c34915c1122e1a48c84890b0d246cd41578692055a23bc3491b9111d61a4857e81b70d2406d447386922b8a238c349171d11be1a485fa88db0d24650446786922b721fdc34907f5118e1a4870e88bf0d2456343a186920e820f5c34903d500661a4801888bb0d24013822b00c6137c06d8d5887cf0d2401384df0456064c6d68d591a6603ac16d818e879b18fc30440e78c7a1c1c073429998f609341f3426d8f72280a0e8cdeb192d04b63718695176504461a48b131baa09b468d812d022102366d1823c81170d240158b131a2a0994046808b03a20064303818b87be35920bbc349180e0e8c1e6835b06b2134c0c581770531077629d81dc84ab00ac12a82251b3d116e26c826488af16a421c445589b22bfc13280b280630d2405f80310031114604f808e8417082c28d86c0810b02144504281906620bc1408830886f10dc65744478ba22f1a222c3e31ab1035e32a86590f9d034e06b800501a5110e6648df08883142c5768842887f0e8c1e582f2835b01a40d68cf0838f109c0e3434b876a1a2c2b7434986960d2221eca4b134d0a8e1518b34824f16fc09386850c250d2e1a58cec88570dc453b4429893a27d21c5c43d0715108e18a8d14881f08246d8440d9a460dd44534401836227821ffc3ad1b29043e288810e854303fc150422d87b608b2027c3c5009d0f9e5c28b1887c302ac22343d3857e11b21dcc39318990e761da8b768177011405d439b86860ee2186c04901650b5e18682d6861f0c3c3804349869228ba087c2d5021d0e3e2fe8b2485930af457e41278592049a1bfc57b16250c660ac89b68017128c00542ff99ea2edc53a42cf87962eba14ac023014e05a403c41f383e600620e9c04506d1071e0138391085e304c57283588217048408584ad03a6071c1c7839b07260e441c682cf1aee0bfc248410b8242047c013810b071a0f0c60983590736115c1ec80c7032e107424586031849042e090811f004e0d240858c1306b20e6c1f783d9084e336406384bf02ce0a52085c3930216068436782ff86320c72085c3a5072200540908125004e2b44021810b06fe073c0e181d90912115c6bb83dd06d6013c27b8bad09f6166c3018b210c8e0bfc1ae8d810b9a1a0a17fc2ff0b961a0a1bfc015023e009c1bf410b8722049436784870386042c22b439b804e304c1ac85d118e50e3e08f8027002a076c1bfcc2f00c10c7618e823e85e7109c1a483ef07d20bca0f3c4ad03cd0dce17d8d1486cf117c076846486ab1364490433586d20f1457540c5818a3592198c2bd056a3522196c42f1ac90cae2188d64822f009427284d90c3100ee121803b04be000408b42ff8b8a132c2f442cb96761bcc250860f084630ea08cc119132a0bfc4804119930a2392061c041018503ee1e980fb0d4e0f9a065c2cb019616fc08c431383022832095c2e5020634840954305884e1192181cc8b06dd0b5e16b833886030e94272856085ff057446c42f399422f0a085c04500c2042c5a842f1874a133a005c3b700160f4215bc60f09420ada171c5350b1a16120ddc113037502d625080b5187906360c68d5c85c32e1c5868c0708510b6600f8d5485a70edc56642b796e60a72156c86b10da197c42d4009801233ba155c3a31b220fa41f78c13008a009c2158cbf0b610aa65748d931a610a766718d5485371a5429986c5001a2b7a14cc3e9052b2fa46e7428b90e621d432f8860836b092c0da8dc485131054307849684cb093c1d6853b0aca00ac6108b131a2a37141378cb3040205a416c8b2a84770b0415d8232845b12146a942178c622ff42b8838909d611e41fe836c83030214450818111fe015601080a71866094402a41ef9ad22b4202ac22300aa01940fc85d31681060604288a1012601bc0c08a43199a0214450809300de0604521895706e228dc36f8a47042e07bc5224217810a2284049806f0302290c4ab8371146e011400f822f076e14ac4ef821714922ddc372868b00e62d2c1208993004a02ec0fc4217810a22841b88a37042e2da41b683c31b95085e11680851142024c4ab806f0302290c1b88a370dbe291c29589df008a007c27584f309ee085c1cc836904761b943458b4b19ba264c63b89ba84770214450809300de06045218957076e356c6b88a41066228fa10bc34b076e085c6ad8d71148228fc2138d9c845b0214450809312ae01bc0c08a4306e228dc36f8a470a56277c2a38045003e0d441db838d07260ebc5b4836909d613cc27b821716ee356c52483311481085e37286e70d161be40398beb022908562198ad4841b090c11887050e16) (ReplayFast.packedGroup 6 0x194028837906e2222c484822f00cd01961eb836513be01945e7836280cb01441b8890900a223cc028891d07ce0de412380650456137c019853307620d0c12a806b0e6a1a5c34a8b3b0dc60f441c58c791bcd0f9e028837906a6222a1f0c4af09110f5e02883d586ee24821cdc01303fd0d961b8805101ee242204ec53901390d8e02880ac83cf02ac0f343338c6a19ec33f83330bd10d5e028890883cf0f840f342f785ee067a09ec13d0dfd0d562348db6859719045b141318a66090c03483b1007a1cd412f8b3d0d2e1a6c6148d3b0d162cec1cd8b5707a201d46f385f3050e0a1432985bb02610a662658922852f09bc0ce845084cb10a454b40a398f60ec44b5896d12e22d141e4829d12ea2ca424985930c72277c611854112822e640ac841b0c16028c226425d9aba25aa12ac05111a5091e0288922842b129c169415d892a0ec46b140d181a20d92051c0a30aa102a625083d10dca02d416580a389861112032c88b00a30d8410a83ab00ca091c0158af50152029c03e826700a1019610a83770146091c0ae83710756019412a8dd31782096c4b1425584aa0dc41bb815d048e08540518a33010601940b6825b8496008411581fd171a137415a8331057609e42a282fd046d09566a18214848f0ddc12a415d8146159c10a837701462fc412a837112a608544ef83ab007a321c123824b02ba290212acb811485028e1bc80a317d9091e6e98215842a08961b88a2e842b01bc1b080a30296011e1bb804681472e0405141d1882a12545df8d5c837b0c3469640cf895a033a0b7c09b15fd05761e484710a8202320a5c0a5179504b61d6812c80cb365c032412d849e0772032c06f06c201941b88377008e028c54d8a62811705bc045406580de0d84282804702de022c032412796fa257a032c06506f22fb204ec4310741022e0528c3680cb01bc1b08505008e05bc64d405787962f62028c0570756027401582511aea05d457a8225181a2e3426e84cd02360ad415f82bd057601442818019018e16b417e8cc5052e14b202bc02b0756115402b80b31a59015e0248379114d011e023805700ca022c490826707ce02c4069c4df1ab208ac012803f04c9028601284df024d022e0238057015901960238b9100af015c4ef8065025a128c1d883d080cb01945c08be712b501961b88be712a5015e4ef8057007a02841d38b81158a2d3c26984e7190e0f5c554405780ae2e045f3897680af0dc41bc89610ace22a2023c9df008e015c04580ad11a600f403284a318ca249434c8c871aae1b8c34a83bb02fe034c0a58c091205052e05888f711ea237c0c9822b0296005410a40d38d3223cc6048379111d019605680331256137c1bc835d111a08ac60480b109520192056c37111f5022e4ef808b015a0e9c4ad8a8f14a21a6467c8c97141902b605680d30946057434c8d570dc61a5456b8259037a074437641bd86e20de445540ad86e2258a045c9df1702022c035803d0142128c63280ad0d32355c37286e316760e6c34a841315ae0eec12c817f06e206f412381d11419091e12382251b8a2e3426184dd012a06bc524859904b5091e1bc889c837b33444db40ad86e2299a050c37114bd022e1b8895e80af011c0458057014203dc49a40a193be03dc49b892d11aa1a6460488f880af011c04580ad0142015a056c371121d0286023808b13be24744698da106aa02b40de86990142089436a89a881430de4442408b93be022c0508b8101ee2aec4bf8699145630c40538379119102860458b81151d022e050808b048e0dc4538424793be057403e8ca506e2258c34c8a1082bb0dc4539408b8116187a050c0a101a70dc453540a19522022e6d08aff04aa02ca023c04701a6022c12e83790832240a045c04701a6022c1bc80a102ba24d414c888e82bb00cc26f824702ba2242132c4a916d5091e63d888a8117011c069824706f2022c1b8890c81170dc4045424789e2243a069c34313be034c2518265048e32741bc83570a66355c3728a4108d22e042a388a30b3602643a5435793be034c132824717022942123c54709460d0c1bc82470a66355c27886e5148211a444f809906c5091e1238547009228d2132c265074e0de45c080f717822322132c37906ae13ec132435788b613c453240d381a60de41d38b8107a9034e1ab80d315622bfc04c83791189034e5c0845b09aa29b2023c0471206034c023825d06f2106626f803302ba221a12ec54709e223ea0dec3711221057601f812784563564254806281a7011c48e84d706f2034c49a888f01420a62069c03313be128c26f80f7126e2244050803f045623e46ac806308ba355c1f1811311ba1b94374815d0de61a7c358825d037a112422780d30832049a26bc04706f20dc4487890d01173684444404793be011c04583a706f2135c12383b10a8e01241a18a6704ea227c65389b689af022c1d3804706af02842a3804914bd022e02389df01160de41ab83d5978223121abc08b06ae0f54451435799120ec41a18a5104ea26fa045cb810a8e022c1bc8a5f06ae227c1eaccbb194e05e21abc54701160ec41a18c89146a09d44db408b8092370c57a404789f6011c045426594e2375c455408b811603dc54e408b811629c2023c9df008e128c13283ad074e29b2132c9df008e129c251849314be137c1ab8a91152a))))) (q (q (q (ReplayFast.packedGroup 6 0xb340664119802203fc02d81050256046209cc2e9008a149402e412b8272047c0128045028e2d7409583dd03d2031a0a3c4e3008a2d7c15a8025028d04e60228b5f004a0f1427184c10a6a017410c81e102f606940618be108be156416380c502720f320f0c02503c20a642528c2e8233016c08281188317011401280190316317a02dc10501fe004402d804509c60ad415f81f50a6a11dc0f281e986e603120f2c0c70b5a312202dc0ff00b604461e2828a80b703fc012811100b6051e12681f8822303fc0888105008a009400884e30982051c0bd81bf03ae06941c8855b03f2117c5ae813f0c862d0a0a3c3c5008a14d412681e5044e117c5b48b5d027e0f741968b431aee359421982f9028d079601281f8827f0114012806316ba03f46174131804a0cdc5cf8dbe8223099c31180b0820b044407fc01109ca186206bc01303f100460988045004a0414183820904ce0c6c172801101ae05ec00c81391a29035e022831f056a169429a8c49008a0c7c5958db9023612141bf80d705ae0c440a34011808a0c7c01285350aae07a40f98c5f00ba004415080ff027e0d8423381e502510c9602283c50aea0fec1b7431b82620114183820905ca0c7c595831a863f009411382db00b90b9618f813083d71e943e486590f99035e06b8a4882fb1f2c3e4865f0f490416104817d0262011419282e504322d74082858316ce04c40be8209004a0c94172804516ba160c1b1858f0abe307c5a181ea864b0c94098417d860e08241a18131004a01141b2805c826304c430c4119823205f43b943438b1e0c6a196c29915e50c1e196834304120c1c0128365844e0d8e595820086c314d42ab81f3027630121a4cd7700310d0e18d83c5060e0a2e1458b68865b0c1c192c02518b90c7e0128200863709342af4277878a0a6413b430784ce188c057424f849e091a145c5771625035e3d580d70bea1e9a136c2331491079625981e48413044410442338516217c438865510b9082613682b104ce0c1c119820916250c1e0178c5c85ef1a0c31a8c52859f240c4df815914990a6618f831b0b1109b60178201849a0802134c86f10d6196442d425d8b2209a460d863b1639093e1c0837b115d091e465837d14e90896557826c8153163c05441b996c212543bf416995f208740b280b2805300a40b48b52834b2f8462f41a18946239a0cac3fd08f1058e1db86950dde069468440eb894603aa0b0c6df1435057667a8bb714b1053e1bd8a1a825b09640bf8d08823b00940908ae702c618b40ca811c80ff0eb4127812d02ca01fa099c1a10c8504c61d2853509ca313c68a824d0ac215942fe858f188903ae0af8d790d221a3c5ab86af064a06e206ac6bd03f1034e06080bf087103463328648815311bc22b862681470f9446d4051891e0b3c196403d86f200f2023c1ad1aad00f601e88a08083090c506403d830200f2018c13316ea00c201eca0d007a091c01280470486035411580510242028c0988225179e137c0318c131ab23434020839107da0fcc15880ed16ea0c1c0548075138214f468d82f7184d02a61d886890d161a543728ad707760f4412c817f092636940cf40a381aa08ac01e80510902255a028c0d5045600f401280510146020c058822509be36b46ac80eb03fd028e06a83b1008e091c12189df165208945e780d312d500f6506803d044a011c06a8bcf0146058451f40a3844a03545e780a313460ec402382470262137c1158243015234344cb8a4902363472051c22501aa00f45e7814f00a2046201ec225008e0ec4051825d179e08ac26f8c131ab20e341c88361007a0a641a1801d00e21a2436c80d1142e011c00e83b1007a2b4c0bf815d069228641f08a2086c30974051829906a6253a14cc25d044a137c1158bcf0146009402383b113be0a6434586e51bda0f421a1c0a3131d097605183771435028e1128247008e0ec412180750d121a2c34a86d90dca0f4424980a3007a04c41dd817f01aa2f3c11584df182635641c6839101a2122412e8a93053e164c686811b0a5d09760238247048601d434586e51aba290206ac3771485028e0238247048601d434586e50d1e1bd43488b570e121a24112836301aa0d4c0a7801d179e091c1d883d1008e090c1a1896b04ba028c0d6897281a30ff454680d0829f0d4c49d40d58762011c123822506c6137c6ac83e304562f3c12180750d161b941e8868d0d421a445ab802506c2277c2518365003a0dc406a8b5b029e273206ac03f1a6603544a1437193be128c26f8d5904562f3c249896b141200fc5e287d316d50d965e780d312790d8e12383b1008e090c1bb89a506c60d94396896f098631c445e8a9e86cb011c4b7803f013e332c547815d152d0d8e12180750d161b941e889df1ab60d8c01283a306b225bc21f8a9686c7128c5474357803a266a14ccc7900e9091e12380f7148909560af8a4e848f0dc45328da106e20ddc53140ad804a02fc00c4047808e02b41b14065806605da023c06503620d840234107807e009467d8019020e2e52032c37106ae0194056c051179e0f52032c05100ca02b2117c37d111501961bc822f07ae019426f803300a20ec448e888b045607fc0fe80a10482010405489270b2614bc2f0811b1a3612fa117c3d70a0a0d44028829882230094126811080cb014449289df07ae) (ReplayFast.packedGroup 6 0x1a2c34e8ac282fb097c08a416f896a06e43dd416b804202642bc416798261b7c0a1c1f71b2104c625a81b9035d00e6121853304be0f04106803b15be1ccc39a8b15050a15b410384ef00720c2c15c412b874a304c0fb8cfc8053193c436812b005219442f5886a8257193c43786e1165e04aa014c64f005204ae0be82ac822f193c25b80d481f31b9c37186f90dde080206ac33d08c6216a065c3c7009618c41d9849b0dc6032c65586ef04b213ac59b847f06dd03164c0871913a900be520802f0c9e004406280d50c963624047819d166e0dd206ac0c501aa126c318802f10de03e408b837481f3126c02583c71abe09646ab80cb878e012c24d83bd0c621b9c3718cab0df21bbc2758bfd06de0e240ca40c5805e193c008812b018a0354017849b0c6221bc0d8803d0f9a077c0e581db03ae20f43ec882501f2032c2298c931459032e318864f1106219463080cb10a50316017864f00220314095c64b1b12067459b8119807a28b2062c0c501a9023e04f808e822f027c3e6408f8c9636240ce808e81ab00bc00880d51469016602c833881ab126c1d980d502de249206ac01f007a360c51e83c71bea0e441d489c1149e315c6b18996805f193c01740c58c9e126c31884b310dd014613480510cc2196c440405184d2219c32b8862805f035400880511a2a093458985fd062a31b413c82c5057a00bc64a8225022e031424b402f9a2a17f408c8b27005d046668a85fd049a2c9c59581fa805f00bc0e240d581aa25f408c40d584a6046464a805102322ffc09583a904a6004408b8b1304c2098c66b81dd01aa059c0c88131065e0b1a098c16719ae06441318d67048e27b410d412b80a204641d4825300222cbc5898c9503ba045c06a812b065e0a4c1048c6b046607340b5412b84a6359c30c40d5855e035208cca4904a600440288b2f1a2a2c4c2fe811904122c9459381fa823334542fe8b13164a189c59385c309b60a3c0f54051823201441d4807d8a7609342b1405180fa014416480111b622c4a028c01100fa1b8402882530abe138c0a1812b04a6157c27282ff096608ca095c0ab025501f6126807c81fb108c636407d802201f43818ce480fb014403e8865149101f62af84e500fa00442af84e30bca0aec15e81f080fb359c03e405180a20eb412b8dae80a309340288025002204c43e8855f18ea02ac1648aeb16d10146126855f09a21f44098801100a20b7c19480fc80a3004409881a5059202bc6d88051141906962af84d10fa20044098832f0652322c1b58cdb04220a9a098c24d026105f63258645057616942f2413180221f442af84d109c608840be8045034a2afc173836f0ae604c20d2c5e3053e12cc15681a482fb157c11080af09c6093c2f1817c849f157c272824e8443157c271822105ce292430e84b305590886008855f054a36246b384e309ca178c432824e828f051c68a41f184f22c4a07ec221157e27b40f880fd060508ce3dd82298f92195c3e64227872e37020eec24d03b908961d481dc8437141422040d184aa279a009c01301a10176574805c80b7193c02d4217873e368a046c39f01190826146840e84030ef410b41e980d60a6a0f2c3a305e507861da827482f305e463341b5805606d2008c0f702f236840084193845600946798b7515a202c40c94011802210320bcc0f702f1071668a838f040106be05887ba834b0334510415991fa26e40ac8a38812f025c1d0418b82360b740908cf282f3004409d414785ae07e20a2c60707be16c209dc03d02b903461ee80d0827335844cf413189660a7c136412b81ee01f2068c0fd08210046008812b078a13d417185f70b1a14d435f84d9098203441e986390436149c63085c31a6607142d840d18b1a0f1429a84f50d7e0b8c26c85870982192406881450cce0c5c17b822904361014181412b8022163408cc24d1aa104460ea81df08c90416530837b152d0046082824d002214d41d484c1078a186c2b2410589c600442608be917e6004207fc05b0449018e022804f15a2018a066c85b109a0a0c42040a995420dec5344097885e0caa02ec6bd15e207ea02dc4a70f72126c4fd40518f1e1e5413e8796809b025c24e8de0805321bc436865510b500462608011075a2bfc610825718be01340528029091610bc25681791aca16c41598d408053004457f804d014a30841d68c5f005205e409d872680532bfc04c80a5075a317c12b8c21078a14d40148da30356014402d8cc71a2e0c9415183c5008a2da40278b710aee0c84646813e80b70f14237818a80a3095c1d6853507fe02a42b0404d8a6a004412b83ad18be308402681651b462f22026c05b00220eb462f8c2115fe0134059805100ba163c2a982a3019a12dc2908a49116e08ca066c57b17ee180202ec3ad18be095c1e285350ac611bc6b283db1a79013602d84e3002230841d684c1078a349c23781a50b622c9c0bc80c1009a0ac423b825d1915013627183ad078a349c23784c10b62317c1ed8369078a1644015825715fe01340fc89ed051e18ec60d405b80220eb40158257078a14d41ff856108de163c5928200802303fc08883c50022138c07f802500b604e4082804504ce14d408c830f0262017408f8c2f098d0176022802509c606bc272803d00ba30bc061817b02aa0fdc02980fd0ece1dd43b0876b0eda)) (q (ReplayFast.packedGroup 6 0x305c4894087806e290468c80818486007c169849d13bd00de01b808480f7045455340378006292425888ff004a00f4121837b146e290c00e8ddd0242073c00d401d84562f5a00dc02504562f5c5f2872703fe2d0c26181d313c60242001c003148900362218d56800700040408a5f010200040018a41001a006c6ae86e3015e02cc5f3801d1469006e00d8099015d006e01e8a2d12a635743718415092a0ecc03d8541078a058c0c489dc801b290404080010006048c6ae86e3082a12541d9801b01363574371824b0d2a125409e800d0e9a1d7c3ab81df0eb609fc689895e80371a5401e88a5003600dc0f48087174a296a04dc09b0e5e1eec0e08c36827b257c1258d5d0dc61a5420a81710a6208e412c8d13006e227a091c0a5015f1d34091401d882a125400e407b83d228d200dc03d12ba01ec04d801b13861d346f28a5a811305ac36f8964810329040018049015e04f4040802b068200f40a1822b0112252c4b48d5b008a1b7c5eb86e312f614cc1ca894302d337145c680ad0a9d0226115802b1b8a2e3426e808917ae02ec59f4089807a0ecc4f78d5b03121b8c34a8df101122e94542414382860dec4bb414386f60ecc4fe8d5b03121b8c34a8df101122e94559413d815e000c09e837d117105061bd8a8e827b00f451c819102630dec52141238e960d541258c370f2a05342a481d0815f290405780030092048c6ae86e3082a0d04098837d112504c634a803d00560ecc0b881e90a622e8412c8d13006a00dc00c88b111822d0c1e28de88247000430c40af9482000c0248001015e0014682822b0dbe048c05d8b8c8247357437186950dca1bcc1d981230932265c6f88938824710544f381e9128d02be00281911a090206186816e803701ec09e40038006000400d8118809700f4483401b9482000c08d83b3003e00f4040829c800723fc001801b14820ecc121837b003e347c14e86910d1212545ab86f90d2a0124025896b00722a4a025c6df151d000e00088fb0036290400083af14be090c03483b3092a10546ae8b29053a001c0018c110a62012c51a83c512a634ec12c85890e4e08fc23881411595012e06489dc803700041d78a41003601246d4804b015e0df444640af8262357437186ef0e960d041aa8531092a0ecc0d8861904121eec20a83c509ea30142c282270c5e19b4332866908fa1e943e582d10f91012e1d9801f06fa081c14e401b8002290402580af0e961d3400d890b119e222424a84151aba0d5401b8c110dc614c448886951a2609645b686188037297c1d98495053a006c44f404b8002242452083b300020ebc02581230676086c454412384860ecc24a8b29053a006c44c404b94be01a41d98495082a0a74003801b1822012c45640f5807a29f206fc04501be03940d740f1843a32d41af40bf892a12744ff400180022912016cba3147900060008005807a28da000c005000200b45e783a71b222d3460985d1008a1c9c1258b4306620cd41b6402d8002001401683a71b2207ec60985d10e4e2e4c06f83f8800b00045c08004811b00f453b4081892a29da002c0050401000e001800706a90016000800519aa00041d38173000200141d38203148202041258b9301ea2be40b481d5109a023442d80cd04fe08ec52488510c9a11d43404081892a18dc1034005838a000600080050235007625a875d0ebe33c2002c08500020204002801d016204c40ce8142803b009c0bb891c800b10ec0d28130800300f4040808514820ecc07889df093a0a740008c8712aa277c6ad86e504861aac1d9849d053a00140c2801d165200f4013803f1472041c00c80bf15de130c5c38990817f268405f89ca81e3090c0408085008a048c0588c8f1832062c3ca81ed162e03c46094123810a020408381428103290404282250102046e01e891281f731d40ca40f1871a0da2040c225007a08c40408bcf06a6048c4b4811502362a12040c3b304620f44372829d003a090c3458075029a2cec013805306a2067c1198121170e0fc407884c301e610242a886c303ea182c424884f0faa212c04082d501f5067e118803d14ee048e12183b307a21b943458075029a0a74003801d0466048401e8069004e10546088159147a2b9c05f8895018602b42ea83ed0246346c5ba82f5033d08ce01e8990846300f41218027092612545408a770746301c5e782e1133a330434887090e5a0d6426183e90aa208c4612860b066629fa112cc390395088624e889a8437006c14e42119a7a11ec59b420f99de182c5444209923a24942998354840f125445c4201807a33dc53d41fb808a0d320f8c38d1b2103d61d3824b1726075c57c40ef968603bc07a418b804e0d7460c81ed0f2903be58b80ee81ff03fc3dd411b89be08ac29780271a1a318408d818b04e212fa02fc03f013e017a0eec0450a4a147c1078c1282ef05dc0a1404b878e012c2a086ff03ba11c413b860083bb1bfc1398bd3172a18d462c8bd4839b15045ed41cb808a009c3938b4316ba0db41b4838d07320d6c1ac84bd09ce30745768aeb07b216c4625823f058a0bec09080c6838b00b40db41b9808a2c5c6bb81af88be312a0a1c1a5016204c41d181430e59069601381b6833b009c0228c2d169a353c5ae4195962e35620c8c0a51bb9045601d821304be090c10684c30a5213ac08a870d0e26) (ReplayFast.packedGroup 6 0x8a411f823d04b2090408d803d07a234ec4b340a1807a00ec03f8071004e193c5e782a9180e0e8c00282ab169a304c6c884d307d2033431284590bfa17dc02882c9039232bc237841d09fe0f0c0dc836c811f31c40474071941a00ec24f803b0c9e18a43e5803b0c9e18a403f8071007a011405080cd808a0d44029872703960f0c08583690fae312c2038403019a30bc43f810510f6139c6128bb908620b2a038c03d0c9e18a407d8bcd10da01c41e884b30dca1a2c47e8159010e2c2c4c841058a220e0c08740fb89420232066c02701f501fe01d807f17e2193c0528629093e1f2a03fca0d00fe299403f89231ad6009401d801f12e21094115810505a6090407a801d182e076c0ec80cc820b08ac6b5803d004a193c24984a109362a4453e8a99003a1b7c60b83c3024a073c0e18b6903a62e2c27984f7080632a40c983b9063903e612f80f880ff01fc51740a389360f4203fc1311ad623fc4ab803d022a291c03dc6df146d01e600f82b680e3208c0eb886c807700ec0a5803b00e2029403f8bf1014a2a543148aa51b661f2a038c071007601ec1e1808b095e029403c824b086a1c9c56582171aee121a03dc03b17e2022c05283f7007a1ebc53b83eb14a500ee01d80f700f600ec008807107862df45b48b13084635fa03dc03b1b4204ea01dc03b020a01c451080990786028c04c83c3141e0dec50d80250e4e074c00e8b691aee13dc21981ee80770414038807b007603d455283c3014701141b48407038e35a40138019185e042c267403b91fe01c4082807b00762df44ab403b9492009c00283c316d213ac096803b010e1a4437c80a302fa04f20a7c4f7043e2b44625413d878604f4549403b8786009c051814f041a00ec08a84c30a2a1cb44d6414f827a26ba096c3c316d213ac4c98cdf0d221be4051812782fa291a051c04501030f0c1b48c231aee1c9a004c243007a002451e407b80e2028c03d8a65154a03d4257804507862a44213837b1ad22a740e9836b080e100c0b1407b80e22df4040803d029e249c4ba80a90dbe01ea040c07101460204484891d084e046c1e18d69019f046c02283c306f624840e9836b080e13dc10f8ad1004a2f5a040c03d00e2028c08280cf14be294c09383c316fa266c043868901021a5461186d3025a0732067c24316fa0dec68f86910e12033c2138161078635a40a883c3008a12bc5be896f03a61b7c1b5840712e613dc1074151884e0f0c6b480450486347c34486950d221be45ab837b095e0da41b58407080605440b1c4f709e62d9c54485df1ad9054601c8151153d05861218d1f0d121a5401e815d079e045453f81558792054631c86d30a8204b42c440cf8282023436f896b022a2a4a051ca45149201c4257843b020a0fdc1d780050786033c48480a31a3210cc0cb8d7d1a9a33a46b4848d0bfe101c5b4821f09ee13cc5b38ad1058e2a242d885e10b9e0baa051c43b02f605540518802819f12bc21d8b7d0486033c040804784860d0468f86910d121a2c38486e5008e291a067c3c91846055403a80cf0d22073419186ba820b0414506414f96aa2972082ca49148a23fc038814f02420014625821316fa04144ab803b148d053e0908023007a28dc00e8d0482870d241b44079814a00840b28c7f032e2eb403c8393046a2e82099c2c115d504162578105009e048456881c7026504f61d181e506b1041636f8639008a12bc6258b5d009e1a042038b6681f707745884063804a018a038c09b00e2029403f40c5807a29fa038c09b18a201c203ec3a5004e364460984e103f60fe2038c14300e2242468c807180e20d4c04d807d00e2031408280fb14c1041601e80c914b903ee01e83a9013e36f425886211b6a294c4e2899b0e5e107c0bf8150818b026c008807100fa0ea409e407d80e2026c0088dbd00fa29bc06480fa80fb03245db40718136368404d807102620ea403e8a6881730edc459407180e202e450c8a0f142e105424a809919a6263c0118121003902e605c8071813601c46d0810480e3026c03880c5029b0ecc4cd820514bd0316008895f14be299c12f818d023a2712038c09b1b42026c008807102820ecc24a8d63132501c608e801f018a0dec03841439b42026a09ec09f176e35cc69e83c7064e1cbc66d822d177901f6310807c82470c645184071876a0b3c0388d830d12125434a89d318fa25da062c01f138201c434480c506f62ada062c37b018903ee01e8a5714aa08144cc40b9829e283a059c03d11e102be6168045004e1b7c0b3838d01f60da204dc0011419026601e8a128007058450f400180060004517409196ae1be434a8038810f090c6604063985e018a040c95f14ce083401d81150a2a298a01bc6df14a5000e0018a44801b12740064003800600dc1d580810056371c0de4081810200dc0108049007a34441158967008a007436f8087171a02ec12d4087845605a2040c03700062fc452080870972020424e80d4810f29040018049006e2fc40298081093a06246ad800d0dc61a541bd8d0904b2021c1158dd3035620dc41782810cee19b43398839107a02e441d40879ab61b8c1d58dd317262e8c0a680c481032fc44ef4037948200dc040822f0766007c14e837d0441020602480371482020446983b3003e0a7424e89488103290401b808100ee009401e80870456))) (q (q (ReplayFast.packedGroup 6 0x2940568989005e2f8a056c3d10dca1a2c007807508d61002052ccc1010a2ca461589b3005e015c5fd898c801f0214036891d010a0f0c1e886e70df21b943558b3b16d213ac2358045014a23bc29980e71bce15ac2b6860d061218cc12c873f160e015c364817f13660bbc262841b001e04da052c08507860f4437386f90dca1bcc0228b6909d624942998aef0ada130c12c8d5900ae0f8c6e688e281470ed41c3838513f2028604280271af2057c2a6409f965227e2036c04507860da42018b69074e2b145a784bd0ba211b42d8404782a60ed4299806d008e060c6014097876a2492047cd7302862bb402b40398072246a015c02b0496023c00c4091876a032c051408f82ea35d46bb408b8b260552040c3ab08e101fe25189f880f7018c04d4079849a05e200acb4f074e05b46e88305197a052408680151a6901ce1da889680d714cc45e8b650b761834264406381960e7202fc05f01ba0a8407080f080bf07cc23b821d01da0d7a01dc59b0136193c01d4033849214ec01984e516260c041488c0c80bb03dc07a4053802225c2023c53308360ed46ab8c110dca1b8c1a383450de630542258b1f0c2218342d1403f882a0efa01dc05d096e03fa01cc593013500be01f80ac80270024002801318a20024013802f0b36167400d8c4b023e00dc28c814f18260d741c6839103a635a458b4037808a2da41b680e903e1004e0048005005e1b7c1e2805d16d215d400986df039601140908b6b16ba013c257819b080e1b3c5b38c131b22037c0f14023878611b200dc51d0a462da41c68c128027072c0228b5d078a101c0e38d6900c50026506802306a6008c5be801b013e032401e8a57007e009400c8013052e2d645af8009005e0174030859b096208646178d15168e030c5658460804700bc00480231b42006c01b859d096208ac012803b023100de00d803d006e008e004802f004a011c011401b8036027c01f802500c2086402f811f013e00fc5af8297058d006e00d8009007208ac012802f00d6377400e807f023e076c0e78be500a61464686406b97e2046a01cc009005e00940358039004501ae00d800917e2245a01dc7271bba007403f811f039e2f9402985190735006e00d8049013e2df46d0803a80b30ecc05c4053808a2da41b680e90e21006e0048053005e00940118da10b3a0164258822b025e006c1e74059896236841158025025e016400dcddd003a01fc0e78be51a1a1464047801a80b3007c09780730d72016407a4053807a01ec023c009027600e6393804516ba042403186f11685008e02e859b09620ea429d824d162618840bc8c81084609e427184d103f20af45f4836718d5002600480a5004231540048005014a377400480a5005e166c0458090801300240118039007a032452a403980120324011800916fa36f4484803d14ae26641d9820480470024064808d00122df404f80231be600ea011cddb00120324017803d001201240088b7d0dd6008c6de8595133a00f41f28d631a9612845454023801236f45be837b007a04e45434017876e357420a81e90dc5002600489090012257c00b8009005e00e40118119008e0f0c29d8b13049a1c9c07e81a70aaa025a023c14d14c1008e01c80170242008c589824d01fa108c6ea8cf28073005c004802f14ca166c0238357048601cc348868916ae1be434a803914cd011e0118121003a046200bc009002e1b7c08c4017805e002402e8017023201140a6808114c1005e017805d001200441d7803d02ba01141e2811d02422994121872708e2048c05b80bd01820334209807501421a24079804f16ba2da45b88b9b138a1aa40df81d5058e102c2418577026a0bb41904009801224740238da1002d011e023800912d6007c54880791525011e00b803d00121b7c53b40178282002600480171b42346200bc009005e005c06c859d0236248c46989250a660d04035825f0412247c1e180cf16d235a427586dc802f002408d86df1a3100260988da10262007c1a08009002e1b7c4b88973048601cc1da86910d120a7438481ac802f01c4004c13101f6009411580090dbe00740898047134e10f436b8b6f002d0026098802f00a61674327800880f3090c02c8072801300f40698d1f0d221a243848b570df200245224053807a014c28286df0b2617bc03c80f481f704c40908023003a0012069ca45048623f2066c0bd078a150415982b11a362dec565814509f2162a050c0c1017a008c57b85a701c20fd419f80d3160a07fc2e384af0c7208645b3867c812310d45d18c3704e2059417e85a50b5613a40da408f87862da203fc02302422f5a02ec5a10022167a02cc69101221a2201dc04900222edc1938d3d1ae61cbc1358198805f00bc6288058805f001402c803b005e0f0c239803b00b200bc5be8011004a193c5898d15049a368407e8ca903f201740a3838f10c901c601e896680b3291403f814b00fe01c41d1805901f6001202cc0590c1601fc03880270076193c5e782a9180e0e8c00282ab1826364408884d307d2219465785b10bfe33641e1864b0ae60b0427f836c80b3028404f803f16be00ec3278b7d011e01fc0388027179e0aa402c81ea814301fc03883a30142033407dc2ab1826364469f81f6819b028401d807f00e2009c3278bcf0552301c3e5864f179a18942fc85fd0bee) (ReplayFast.packedGroup 6 0x214014800f000201145ae804f1592100c2038027858e2dc43938c47018d003e04280290002002c0098011004e02c40ce802f006200cc00789588067021400580130022251a018c08500520004013801111a500be04280290002002c00980270162067400888cd128a00cc4a84029810a00c4005801313be00bc007803d14ee0004032802880630214000811b0ace00a601e89670023000401480111489009e1e28b6909f201145ae8027074e2b145a7844703f612b458b8d7b027d00a604180850016004c0008029006201bc0588005033a00dc0078a3e806f02140058013010600c403780b1000a00a404280010016004c0ce8a17001600ce0078a0c806300040028085078a2da427c804516ba009c47f83a7158a2d3c27381fb088e12b421b81b900be037c077402f807a002c5094029810a002c00dc01313bd005604980708017099c0004007807a001a000c03d001600540428c7b0002139429d80788033127453c40158066002e0c08a37010a004c00083a3004e01145a682ab1b22304c1f783e903ee2f3c612859b001602c400a809b0c9e0cf42f184b900a215cc325813306d900561d183c308de050c1d086050029002e1e3808f036d001e0428bf11225000601e800114ee00f4003800a801f090c02b4007807a03dc0008085000e024c1da801313be003c47e8b2901a6010450a400f800e377c04240078002001c046400b800229fa003c0f7000e277c04281810025001e000803d147a00f40008a7d007a001c000800b12aa128c6ab86e5167614cc1da86e70df21b8c34a803d007e2e0456284c3012a152c3068611141a28ec0be81e90e662c542768417030e1b343a08d868017001c1da8001023601045944007800e00040624007800e32640424007800200f44aa83b5094600f4042800b0236358c5948241004e088c0fc89b913220ac4018400181ee000400780370032001c55a8aab13fe006c017807a8037003c00c80370002001c55a803b144a27fc5558979016237c400d869501361b8c1ce4001803200dc0078085004e00040378029025606dc058402980520004037800f006e00640038085008a28140398a0b017e358c6ab803b13161b8c0588b710dde055c108402981ee128c000806f001e00dc00c803b016200bc0144001808603dc00780370032001c0428a0511da276c50580bf19ce006c6ab800101f22532021c0f70946003c01b8019000e01340218936809b006401b800f000e02140268ce7005e01ec498404d8032003c2518037007602c4021c01b0053045c04d4019801e001c0148a910052003c00389f70052003c0038aa30086057c0148085008a0f0c1b48407004e003c01b806d076a013403480191652090461780d700b62daa026c085008a0f0c1b48407004e2da40588c2d183231d45a488c71ab203943b94043808600a6042804507860da420180288087003c042806d000e248a01bc00f010a024c0314029874a01f404e82f0801f0214022802700262b6c05580431736306416182c1006e2bac55f8cad1ab1001e014800f00b2001c2a38075009a0f4437286f3167600ec058801b013601ac3278a27144625444eb84b70c62062441b8cb910dd01ae2a3801b01362d3c1f1806b051228a201dc03b010901ae2a38ac50036130c04a809a80c70114031806a80eb02140318029008a01ae64782450446011401381f90206016e16d805a80c7029c56281f7169d015e6bc868b0dca128c1e88385070e0282007c02900ae021403680b1001d015e1228085008a0f0c1b4840716d201b40138223191e015c25e84df09fe07e415e805b892204a202bc02703f900a60428093141a001e2a3808504f6001c02b806b04f6015c031800700b2151c562801b0986026c327805b096e0f443728b3b085a182c5c0802880c7015c003827b0a8e0214031806b816200ee057803a80c7001c02b805904f6151c5628b4f09860f8c00d809b0c9e016c25b806301aa2802031c0b50c1e2d1412086e5043a1bcc6dd401b810a2d3c56280450b36006c28c8b6b162e0db202bc00704f6151c0428045078e339c017809b00ae0ed41d98933155a281c12180ea80af001c2a3827b005e026c02d83d10dca1a2c02b824300ea03440488a4080af001c2a3827b005e026c0428ce700ae24bc4748063125100be0428d731a7a01142cd88c7005d015e0428d7309d6339c47583d10dce1b8c37c86ef120a14cc2b6825904222902017c519032a2daa003c27b010a01b400780b1000e0ed40178243120900be042802704f601b400780b1000e0ed40178057027901a60d4826f166d015e1da807f014500be042806d04f6003c0588097000d003e0428027078601141b48407185a31d45a480db1ab1001e042806d000e090c4728901010a0f0c0368007048602941e886e70df22da42758045124a14cc2b68259160e015c0bf84ab11c1001e04283c300da011400780a5000e27c404280450786009c036800f014a001c5b484eb08d604f4034815b136200bc4d140698a66129c03a88bd0d221c2437c8de70ad615b42dd83090bda342c6c34007810a2ca404f8007005e10cc0d18057130e09641a58086800f14cc03489b3136230ac20d868919e2300c60a8007068e0d1403540a583422472007c085078601b45b484eb008a0f4437286e70d161be40078cc100ea)) (q (ReplayFast.packedGroup 5 0x3a001c0850066001c0028013002e000c042803b1ad601c2001c085006600140098003000e002c008800d13be290400b81891ab61b8c34a8d0904b200f4016400d801a005200bc021003a08ac5c680bb05b6063a00ac0850026005400b89f0802b021400989f28023020c0018005010a001c019801b148206246ad86e30d2a342412c824b174605d4021400d801a2902005ca0d000b00cc0038005010a029c01080e30029001600380330006004400289df093a062404280a7192e0eac04984b50f06002c0d54011800600cc0038085192e0eac053802101c600144ef803d1506002c4e48c65006a2b62005c08504a20a540144007806602140058d6b0302004c03b803d000e37744684007810a0604009800b007a01dc0018033000e377405989df1ab6321c0c4800d0dd200d448c86b1188606ec01c4007807a02146ee8914800b021401984210021000e01180070066009c0248341010a00ac001802f00620084002804507861b7c1b584eb0456007401b897303c205a44a04037876e35c437386f9024d00c601180070066009c042801300ee377408d402f8056000c01180070066009c0248085005e0084046804507861b7c1b584eb045600744b58085008a2a4c2998c9f02d22732017c0071239000e0158023000e00cc0138a17005e0264042804500420d04282822b003a000c0f08169136900be01188f28057008c00dc01b0109009e0428013005e009c1e58b830015009e0428013005611ac000803f004e277c01d804507861b7c1b584eb006202246ab86e3000202141058047127d00c600083b707a21b9c37c817d1469009e04280130162377401340238062008a014c085014e00a2018c055010900be0008a5e805700044f44023810a009400580311bb6003e00e8037001d001e2138023079202040034023805e001c04280410092008c0208049007a0214000824b02ea010c0ae4023849600846ba8175078601141d584270046096c0158bbd06de336c27f823705820bf2021c021049635d412d4041810a00ec1e180450056074a01fc001141d00ee01e800114a500ce0008d04800f00bc0038001010a046c0188ddd00ee2422018cd19001500be0428c91010a00c4019802f006f088c0128245017607e2019c031010a002c0128d19001e0072018c0851922046a017c08500020d3a014c00f1b59001e00080850012001c02280ab17f2079c00740278002012a008c067001f088c01284bb048a153c0fc400b9212000600080850016004c0078107010a00040148045009e2d742018407001e2b24013400f8002003c008805280530174007c085001e00040058013020e) (q (ReplayFast.packedGroup 3 0x9ec009803d002e29f2005c003084a001a002c00301e900060018a1d000e02141bd8003000234940028a9c8013000c49140078006000453240038006002c00480851ad6001c037800d079e377400280b0801b002c0428d6b000e3442004c001010a14ac004400b800228ba003c003076e0c4c121800d003e0dec16c829d0d221a245ab8695003e0214012808300de09ec00980b1076e00044ef8b29042a002c00380451bba323c0308265153e050405486d302022f446174007807a000445d8019000e0572006c00306260214041806f04f6004c058803b1bba00ca005c25f162a06cc14340078856022c35c4005804a) (ReplayFast.packedGroup 1 0x33000236840424001810a002c000827b0026001c001806f00ee377400240038016002400080850006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18661 : (runProg 6 (evenMask 217) (s18661,get4 s18661 0) p18661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h38 h44 h56 h82 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5159,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 (R Z934 u81 81) 82),Z7477,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,(R (R Z2194 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),(R Z5870 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1206,(R (R Z7781 u44 44) u108 108),Z1206,Z1206⟩,Z2415,Z3315⟩,⟨⟨(R u91 Z544 91),(R (R Z6986 u30 30) u94 94),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1559 27),(R Z2644 u123 123),Z3786⟩,⟨⟨Z726,Z7168,Z726,Z726⟩,(R u40 (R u36 Z1837 36) 40),Z2850,(R Z4776 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5187 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1026 82),(R (R Z7672 u44 44) u108 108),(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u37 Z2294 37),Z3198⟩,⟨⟨Z385,(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),Z385,Z385⟩,⟨Z1245,(R (R Z7829 u44 44) u108 108),Z1245,Z1245⟩,(R u40 Z2449 40),Z3415⟩,⟨⟨Z602,(R (R Z7018 u44 44) u108 108),Z602,Z602⟩,Z1603,Z2684,Z3858⟩,⟨⟨Z760,Z7263,Z760,Z760⟩,(R u101 (R Z1904 u69 69) 101),(R Z2911 u104 104),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5399 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),Z1095,Z1095⟩,Z2342,Z3253⟩,⟨⟨(R u65 Z441 65),(R (R Z6867 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1387 91),(R Z2537 u81 81),Z3572⟩,⟨⟨Z663,(R (R Z7061 u44 44) u108 108),Z663,Z663⟩,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨⟨Z807,(R (R Z7351 u30 30) u94 94),Z807,Z807⟩,(R u37 Z1974 37),(R u57 Z2954 57),(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5737,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1175 85),(R (R Z7749 u44 44) u108 108),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2377,Z3283⟩,⟨⟨Z495,(R (R Z6921 u30 30) u94 94),Z495,Z495⟩,(R u91 Z1426 91),Z2584,Z3668⟩,⟨⟨Z689,Z7131,Z689,Z689⟩,Z1765,Z2802,(R Z4733 u8 8)⟩,⟨⟨Z824,(R (R Z7438 u30 30) u94 94),Z824,Z824⟩,Z2112,Z3096,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5165,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),Z7482,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2217 u108 108) u123 123),Z3155⟩,⟨⟨(R Z324 u8 8),Z6721,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7789,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2430,Z3372⟩,⟨⟨(R u91 Z554 91),(R (R Z6994 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u27 Z1571 27),Z2651,Z3816⟩,⟨⟨Z733,Z7196,Z733,Z733⟩,(R u37 Z1885 37),Z2856,(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5191,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1030 82),Z7680,(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R u101 Z2307 101),(R Z3208 u94 94)⟩,⟨⟨Z393,Z6842,Z393,Z393⟩,⟨Z1253,Z7833,Z1253,Z1253⟩,(R Z2458 u44 44),Z3441⟩,⟨⟨(R Z614 u108 108),Z7022,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1640,(R Z2696 u100 100),Z3863⟩,⟨⟨Z770,(R (R Z7276 u44 44) u108 108),Z770,Z770⟩,(R u101 Z1939 101),(R u121 Z2933 121),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5477 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1125 85),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2351 u38 38),(R Z3260 u123 123)⟩,⟨⟨Z459,Z6878,Z459,Z459⟩,(R u27 Z1395 27),Z2568,Z3591⟩,⟨⟨(R Z669 u69 69),(R (R Z7075 u44 44) u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2762,(R Z4024 u8 8)⟩,⟨⟨Z811,Z7365,Z811,Z811⟩,(R u101 Z1998 101),(R u121 Z2976 121),(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5812 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,(R (R Z7753 u44 44) u108 108),Z1183,Z1183⟩,Z2381,Z3296⟩,⟨⟨Z500,Z6940,Z500,Z500⟩,(R u91 Z1430 91),Z2588,Z3696⟩,⟨⟨Z702,Z7139,Z702,Z702⟩,(R Z1813 u100 100),Z2806,(R Z4756 u8 8)⟩,⟨⟨(R u82 Z920 82),(R (R Z7446 u44 44) u108 108),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2148,(R (R Z3102 u108 108) u123 123),Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5175,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z7648,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2222 u123 123),Z3175⟩,⟨⟨(R Z348 u69 69),Z6728,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1234,(R (R Z7820 u44 44) u108 108),Z1234,Z1234⟩,Z2434,Z3378⟩,⟨⟨Z560,Z6999,Z560,Z560⟩,(R u91 Z1585 91),(R u36 Z2661 36),Z3824⟩,⟨⟨Z751,(R (R Z7239 u30 30) u94 94),Z751,Z751⟩,(R u101 Z1891 101),Z2889,(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5231 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,(R (R Z7691 u30 30) u94 94),Z1035,Z1035⟩,(R u101 Z2316 101),Z3219⟩,⟨⟨(R Z403 u104 104),(R (R Z6849 u44 44) u108 108),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u82 Z1347 82),Z7837,(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2477,Z3475⟩,⟨⟨Z621,Z7028,Z621,Z621⟩,Z1650,Z2700,Z3873⟩,⟨⟨Z777,(R (R Z7296 u30 30) u94 94),Z777,Z777⟩,(R u40 (R u37 Z1959 37) 40),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4874 u8 8)⟩⟩,⟨⟨⟨Z139,(R Z5568 u56 56),Z139,Z139⟩,⟨(R u82 Z1133 82),(R (R Z7728 u30 30) u94 94),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2356,Z3265⟩,⟨⟨Z481,Z6892,Z481,Z481⟩,(R u27 Z1401 27),(R u82 Z2574 82),Z3619⟩,⟨⟨Z673,Z7112,Z673,Z673⟩,Z1712,(R (R Z2779 u38 38) u56 56),Z4168⟩,⟨⟨Z815,(R (R Z7382 u44 44) u108 108),Z815,Z815⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u121 Z2980 121),(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5850,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1189 85),Z7763,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2389,Z3305⟩,⟨⟨Z507,Z6973,Z507,Z507⟩,(R (R Z1470 u25 25) u30 30),Z2621,Z3742⟩,⟨⟨Z710,(R (R Z7155 u44 44) u108 108),Z710,Z710⟩,(R u40 (R u36 Z1819 36) 40),(R Z2831 u56 56),(R Z4762 u8 8)⟩,⟨⟨(R u82 Z925 82),(R (R Z7468 u44 44) u108 108),(R u82 Z925 82),(R u82 Z925 82)⟩,Z2161,(R u57 Z3112 57),Z5085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z5180,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z1018 82),(R (R Z7668 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u37 Z2284 37),Z3187⟩,⟨⟨Z380,Z6783,Z380,Z380⟩,⟨Z1238,(R (R Z7824 u44 44) u108 108),Z1238,Z1238⟩,Z2439,Z3386⟩,⟨⟨(R Z588 u44 44),Z7007,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u91 Z1592 91),Z2674,Z3837⟩,⟨⟨Z755,Z7248,Z755,Z755⟩,(R u101 Z1896 101),Z2903,(R Z4840 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5307 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z7699 u30 30) u94 94),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2325,Z3245⟩,⟨⟨(R u1 Z411 1),(R (R Z6863 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7846,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R (R Z2486 u104 104) u108 108),Z3546⟩,⟨⟨Z650,(R (R Z7042 u30 30) u94 94),Z650,Z650⟩,(R Z1654 u94 94),(R u101 Z2734 101),Z3879⟩,⟨⟨(R Z801 u8 8),(R (R Z7344 u30 30) u94 94),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1970 37),(R u57 Z2949 57),(R Z4884 u8 8)⟩⟩,⟨⟨⟨Z181,Z5677,Z181,Z181⟩,⟨Z1148,Z7737,Z1148,Z1148⟩,Z2367,Z3271⟩,⟨⟨Z488,(R (R Z6906 u30 30) u94 94),Z488,Z488⟩,(R u91 Z1422 91),(R u82 Z2580 82),Z3642⟩,⟨⟨Z680,(R (R Z7122 u30 30) u94 94),Z680,Z680⟩,(R Z1760 u100 100),Z2796,Z4480⟩,⟨⟨Z820,Z7429,Z820,Z820⟩,(R u121 Z2100 121),(R Z3074 u59 59),(R Z5053 u56 56)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5857 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1199,(R (R Z7777 u44 44) u108 108),Z1199,Z1199⟩,Z2403,Z3310⟩,⟨⟨(R u27 Z518 27),Z6979,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1489,Z2632,Z3756⟩,⟨⟨(R Z720 u94 94),Z7160,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u40 (R u36 Z1825 36) 40),Z2840,(R Z4767 u8 8)⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R (R Z7472 u44 44) u108 108),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,(R Z2166 u108 108),(R u121 Z3136 121),(R Z5134 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5161 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,Z7478,Z936,Z936⟩,Z2207,(R u121 Z3144 121)⟩,⟨⟨Z300,(R Z5871 u56 56),Z300,Z300⟩,⟨Z1212,Z7782,Z1212,Z1212⟩,Z2420,Z3316⟩,⟨⟨(R u91 Z546 91),(R (R Z6988 u30 30) u94 94),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1560 27),(R Z2646 u123 123),Z3789⟩,⟨⟨Z727,(R (R Z7177 u30 30) u94 94),Z727,Z727⟩,(R (R u36 Z1842 36) u44 44),Z2852,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5188 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1027 82),Z7673,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u37 Z2296 37),Z3201⟩,⟨⟨Z387,(R (R Z6835 u30 30) u94 94),Z387,Z387⟩,⟨Z1247,(R (R Z7830 u44 44) u108 108),Z1247,Z1247⟩,(R u40 Z2450 40),Z3417⟩,⟨⟨Z605,(R (R Z7019 u44 44) u108 108),Z605,Z605⟩,Z1606,Z2686,Z3859⟩,⟨⟨Z765,(R (R Z7272 u44 44) u108 108),Z765,Z765⟩,(R u101 Z1936 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4848 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5404 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),Z1111,Z1111⟩,Z2345,Z3257⟩,⟨⟨(R u65 Z443 65),(R (R Z6868 u44 44) u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1388 91),Z2541,Z3575⟩,⟨⟨(R Z665 u69 69),Z7062,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z3980 u8 8)⟩,⟨⟨Z808,Z7353,Z808,Z808⟩,(R u101 Z1995 101),(R u121 Z2973 121),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5747 u56 56),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1176 85),(R (R Z7750 u44 44) u108 108),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2378,Z3291⟩,⟨⟨Z497,(R (R Z6925 u44 44) u108 108),Z497,Z497⟩,(R u91 Z1427 91),(R u82 Z2585 82),Z3689⟩,⟨⟨Z698,Z7133,Z698,Z698⟩,(R u36 Z1773 36),Z2803,(R Z4751 u8 8)⟩,⟨⟨Z826,(R (R Z7439 u30 30) u94 94),Z826,Z826⟩,Z2117,(R (R Z3099 u108 108) u123 123),(R Z5069 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5171,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z7486,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2219 u108 108) u123 123),Z3158⟩,⟨⟨Z332,(R (R Z6724 u44 44) u108 108),Z332,Z332⟩,⟨Z1229,Z7790,Z1229,Z1229⟩,Z2431,Z3373⟩,⟨⟨(R u91 Z555 91),Z6995,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1572 27),(R u36 Z2655 36),Z3817⟩,⟨⟨Z737,Z7199,Z737,Z737⟩,(R (R u37 Z1888 37) u38 38),Z2858,(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5192,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1031 82),Z7682,(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u101 Z2310 101),(R Z3209 u94 94)⟩,⟨⟨Z396,Z6844,Z396,Z396⟩,⟨Z1307,Z7834,Z1307,Z1307⟩,Z2464,Z3443⟩,⟨⟨(R Z615 u108 108),Z7023,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1641,(R Z2697 u100 100),Z3864⟩,⟨⟨Z772,(R (R Z7277 u44 44) u108 108),Z772,Z772⟩,(R u101 Z1940 101),(R u121 Z2939 121),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5484 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z7718 u30 30) u94 94),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,(R Z2353 u38 38),(R Z3262 u123 123)⟩,⟨⟨Z471,Z6880,Z471,Z471⟩,(R u27 Z1397 27),Z2570,Z3596⟩,⟨⟨(R Z670 u69 69),Z7076,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2774 u38 38) u56 56),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z812,Z7368,Z812,Z812⟩,(R u101 Z1999 101),(R u121 Z2977 121),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5847 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),Z7755,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2382,Z3299⟩,⟨⟨Z501,Z6941,Z501,Z501⟩,Z1446,Z2594,Z3708⟩,⟨⟨Z704,(R (R Z7152 u44 44) u108 108),Z704,Z704⟩,(R Z1814 u100 100),(R Z2827 u56 56),(R Z4759 u8 8)⟩,⟨⟨(R u82 Z921 82),Z7447,(R u82 Z921 82),(R u82 Z921 82)⟩,Z2150,(R (R Z3103 u108 108) u123 123),Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5176,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R (R Z7653 u44 44) u108 108),Z989,Z989⟩,Z2276,(R Z3180 u30 30)⟩,⟨⟨(R Z349 u69 69),(R (R Z6741 u44 44) u108 108),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1235,(R (R Z7821 u44 44) u108 108),Z1235,Z1235⟩,Z2435,Z3380⟩,⟨⟨Z565,(R (R Z7002 u44 44) u108 108),Z565,Z565⟩,(R u91 Z1586 91),Z2662,Z3825⟩,⟨⟨Z752,(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),Z752,Z752⟩,(R u101 Z1892 101),Z2890,(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5264 u56 56),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1040,(R (R Z7693 u30 30) u94 94),Z1040,Z1040⟩,(R u101 Z2317 101),(R Z3234 u59 59)⟩,⟨⟨(R Z404 u104 104),Z6850,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u82 Z1353 82),Z7838,(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R (R Z2482 u104 104) u108 108),Z3508⟩,⟨⟨Z640,Z7029,Z640,Z640⟩,Z1651,(R u37 Z2703 37),Z3874⟩,⟨⟨Z787,(R (R Z7300 u44 44) u108 108),Z787,Z787⟩,(R u40 (R u37 Z1960 37) 40),Z2946,(R Z4876 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5649 u56 56),Z141,Z141⟩,⟨(R u82 Z1134 82),(R (R Z7734 u44 44) u108 108),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2358,Z3267⟩,⟨⟨Z482,(R (R Z6894 u44 44) u108 108),Z482,Z482⟩,(R u27 Z1403 27),(R u82 Z2577 82),Z3620⟩,⟨⟨Z675,(R (R Z7118 u30 30) u94 94),Z675,Z675⟩,(R u36 Z1726 36),Z2790,(R Z4176 u56 56)⟩,⟨⟨Z816,Z7384,Z816,Z816⟩,(R u57 Z2067 57),(R u121 Z2981 121),(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5851,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),Z7764,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2392,Z3306⟩,⟨⟨Z508,(R (R Z6975 u44 44) u108 108),Z508,Z508⟩,(R (R Z1473 u21 21) u25 25),Z2623,Z3743⟩,⟨⟨Z712,(R (R Z7156 u44 44) u108 108),Z712,Z712⟩,(R u36 Z1821 36),Z2834,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨(R u82 Z926 82),(R (R Z7469 u44 44) u108 108),(R u82 Z926 82),(R u82 Z926 82)⟩,Z2163,(R u57 Z3117 57),(R Z5111 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5182,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1019 82),(R (R Z7669 u44 44) u108 108),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u37 Z2285 37),Z3192⟩,⟨⟨Z381,(R (R Z6786 u44 44) u108 108),Z381,Z381⟩,⟨Z1241,(R (R Z7826 u44 44) u108 108),Z1241,Z1241⟩,(R u40 Z2443 40),Z3388⟩,⟨⟨(R Z589 u44 44),Z7008,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u91 Z1596 91),Z2677,Z3840⟩,⟨⟨Z757,(R (R Z7250 u44 44) u108 108),Z757,Z757⟩,(R u101 Z1898 101),(R Z2908 u104 104),(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5308 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z7701 u30 30) u94 94),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2329,Z3246⟩,⟨⟨(R u1 Z415 1),(R (R Z6864 u44 44) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1379 91),Z7849,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2490 57),Z3550⟩,⟨⟨Z651,(R (R Z7046 u44 44) u108 108),Z651,Z651⟩,(R Z1655 u94 94),(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨⟨(R Z802 u8 8),(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u37 Z1971 37),(R u57 Z2951 57),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨Z184,(R Z5734 u56 56),Z184,Z184⟩,⟨Z1155,Z7739,Z1155,Z1155⟩,Z2368,Z3274⟩,⟨⟨Z489,(R (R Z6910 u44 44) u108 108),Z489,Z489⟩,(R u91 Z1423 91),Z2581,Z3658⟩,⟨⟨Z682,(R (R Z7124 u30 30) u94 94),Z682,Z682⟩,(R Z1761 u100 100),Z2798,(R Z4539 u56 56)⟩,⟨⟨Z821,Z7431,Z821,Z821⟩,(R u121 Z2102 121),(R (R Z3075 u44 44) u59 59),Z5064⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5858 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1201,(R (R Z7778 u44 44) u108 108),Z1201,Z1201⟩,Z2404,Z3311⟩,⟨⟨(R u27 Z522 27),(R (R Z6982 u30 30) u94 94),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u85 Z1493 85),Z2636,Z3760⟩,⟨⟨(R Z722 u94 94),Z7161,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u40 (R u36 Z1830 36) 40),Z2841,(R Z4768 u8 8)⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z7474,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,(R Z2169 u108 108),(R u121 Z3137 121),Z5135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5162,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z7480,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2211,(R u121 Z3149 121)⟩,⟨⟨(R Z322 u8 8),Z6719,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7785,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2421,Z3339⟩,⟨⟨(R u91 Z548 91),(R (R Z6990 u30 30) u94 94),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1565 27),Z2647,Z3810⟩,⟨⟨Z728,(R (R Z7191 u30 30) u94 94),Z728,Z728⟩,(R u37 Z1879 37),Z2853,(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5189 u56 56),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1028 82),Z7675,(R u82 Z1028 82),(R u82 Z1028 82)⟩,Z2299,(R Z3206 u94 94)⟩,⟨⟨Z390,Z6839,Z390,Z390⟩,⟨Z1249,(R (R Z7831 u44 44) u108 108),Z1249,Z1249⟩,Z2451,Z3432⟩,⟨⟨Z608,(R (R Z7020 u44 44) u108 108),Z608,Z608⟩,Z1626,Z2688,Z3860⟩,⟨⟨Z766,(R (R Z7274 u44 44) u108 108),Z766,Z766⟩,(R u101 Z1937 101),(R u121 Z2931 121),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5408 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,Z2348,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z450 65),Z6870,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1390 91),Z2547,Z3577⟩,⟨⟨(R Z666 u69 69),Z7070,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),(R Z4016 u8 8)⟩,⟨⟨Z809,(R (R Z7355 u44 44) u108 108),Z809,Z809⟩,(R u101 Z1996 101),(R u121 Z2974 121),(R Z4892 u8 8)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5748 u56 56),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 Z1177 85),(R (R Z7751 u44 44) u108 108),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2379,Z3293⟩,⟨⟨Z498,(R (R Z6935 u30 30) u94 94),Z498,Z498⟩,(R u91 Z1428 91),(R u82 Z2586 82),Z3690⟩,⟨⟨Z699,Z7135,Z699,Z699⟩,Z1791,Z2804,(R Z4752 u8 8)⟩,⟨⟨Z827,(R (R Z7440 u30 30) u94 94),Z827,Z827⟩,Z2135,(R Z3100 u123 123),Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5172,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),(R (R (R (R Z7636 u30 30) u44 44) u94 94) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R Z2220 u108 108) u123 123),Z3166⟩,⟨⟨Z336,Z6725,Z336,Z336⟩,⟨Z1232,(R (R Z7818 u44 44) u108 108),Z1232,Z1232⟩,Z2432,Z3375⟩,⟨⟨(R u91 Z557 91),Z6997,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1580 91),Z2656,Z3820⟩,⟨⟨Z739,Z7200,Z739,Z739⟩,(R u101 Z1889 101),Z2886,(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5199,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R (R Z7688 u30 30) u94 94),Z1032,Z1032⟩,(R u101 Z2311 101),(R Z3210 u94 94)⟩,⟨⟨(R Z401 u104 104),Z6846,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R Z1329 u18 18) u25 25) u30 30),Z7835,(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R (R Z1329 u18 18) u25 25) u30 30)⟩,Z2465,Z3446⟩,⟨⟨(R Z616 u108 108),Z7024,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1642,(R Z2698 u100 100),Z3866⟩,⟨⟨Z773,Z7279,Z773,Z773⟩,(R u101 Z1941 101),(R u121 Z2940 121),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5490 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R (R Z7719 u30 30) u94 94),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,(R Z2354 u38 38),(R Z3263 u123 123)⟩,⟨⟨Z475,Z6889,Z475,Z475⟩,(R u27 Z1398 27),(R u82 Z2571 82),Z3613⟩,⟨⟨Z671,Z7079,Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2776 u38 38) u56 56),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z813,(R (R Z7377 u44 44) u108 108),Z813,Z813⟩,(R u101 Z2000 101),(R u121 Z2978 121),(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5848 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1187 85),Z7756,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2385,Z3300⟩,⟨⟨Z504,Z6943,Z504,Z504⟩,Z1447,Z2595,Z3716⟩,⟨⟨Z706,(R (R Z7153 u44 44) u108 108),Z706,Z706⟩,(R Z1815 u100 100),(R Z2829 u56 56),(R Z4760 u8 8)⟩,⟨⟨(R u82 Z922 82),(R (R Z7454 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,Z2152,(R u57 Z3106 57),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5177,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1013 u18 18),Z7657,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u37 Z2278 37),(R Z3181 u30 30)⟩,⟨⟨(R Z350 u69 69),Z6770,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1236,(R (R Z7822 u44 44) u108 108),Z1236,Z1236⟩,(R u40 Z2437 40),Z3382⟩,⟨⟨Z566,Z7004,Z566,Z566⟩,(R u91 Z1590 91),(R u36 Z2663 36),Z3830⟩,⟨⟨Z753,(R (R Z7242 u30 30) u94 94),Z753,Z753⟩,(R u101 Z1894 101),Z2896,(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨Z88,Z5282,Z88,Z88⟩,⟨(R u85 Z1070 85),(R (R Z7695 u30 30) u94 94),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z2320 101),Z3239⟩,⟨⟨(R Z405 u104 104),Z6851,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1356 u89 89) u94 94),Z7840,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R (R Z2483 u104 104) u108 108),Z3515⟩,⟨⟨Z643,Z7031,Z643,Z643⟩,Z1652,(R u101 Z2729 101),Z3875⟩,⟨⟨Z793,(R (R Z7336 u44 44) u108 108),Z793,Z793⟩,(R u40 (R u37 Z1961 37) 40),(R u57 Z2947 57),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨Z172,Z5674,Z172,Z172⟩,⟨Z1137,Z7735,Z1137,Z1137⟩,Z2362,Z3268⟩,⟨⟨Z484,Z6898,Z484,Z484⟩,(R u27 Z1404 27),Z2578,Z3635⟩,⟨⟨Z676,(R (R Z7119 u30 30) u94 94),Z676,Z676⟩,(R Z1737 u38 38),Z2791,Z4180⟩,⟨⟨Z817,Z7393,Z817,Z817⟩,(R u121 Z2093 121),(R u121 Z2982 121),(R Z4962 u56 56)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5852,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1193,Z7765,Z1193,Z1193⟩,Z2398,Z3308⟩,⟨⟨Z510,Z6977,Z510,Z510⟩,(R u85 Z1487 85),Z2626,Z3746⟩,⟨⟨Z715,(R (R Z7157 u44 44) u108 108),Z715,Z715⟩,(R u36 Z1822 36),Z2837,(R Z4765 u8 8)⟩,⟨⟨(R u82 Z927 82),(R (R Z7470 u44 44) u108 108),(R u82 Z927 82),(R u82 Z927 82)⟩,(R Z2164 u108 108),(R u57 Z3118 57),Z5131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5183 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,(R (R Z7670 u44 44) u108 108),Z1021,Z1021⟩,(R u37 Z2287 37),Z3195⟩,⟨⟨Z382,Z6819,Z382,Z382⟩,⟨Z1242,(R (R Z7827 u44 44) u108 108),Z1242,Z1242⟩,(R u40 Z2444 40),Z3390⟩,⟨⟨Z593,(R (R Z7016 u44 44) u108 108),Z593,Z593⟩,(R u91 Z1597 91),Z2680,Z3841⟩,⟨⟨Z758,(R (R Z7258 u44 44) u108 108),Z758,Z758⟩,(R u101 Z1899 101),(R Z2909 u104 104),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5309 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R Z7703 u30 30) u94 94),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2332,Z3247⟩,⟨⟨(R u65 Z434 65),(R (R Z6865 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1380 91),(R u121 Z2516 121),Z3564⟩,⟨⟨Z656,Z7047,Z656,Z656⟩,(R Z1656 u94 94),(R u101 Z2738 101),Z3881⟩,⟨⟨(R Z803 u8 8),(R (R Z7347 u30 30) u94 94),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1972 37),(R u57 Z2952 57),(R Z4886 u8 8)⟩⟩,⟨⟨⟨Z188,Z5735,Z188,Z188⟩,⟨Z1157,Z7740,Z1157,Z1157⟩,Z2374,Z3276⟩,⟨⟨Z491,Z6914,Z491,Z491⟩,(R u91 Z1424 91),(R u82 Z2582 82),Z3661⟩,⟨⟨Z684,Z7128,Z684,Z684⟩,(R Z1762 u100 100),Z2800,(R Z4657 u56 56)⟩,⟨⟨Z822,(R (R Z7434 u30 30) u94 94),Z822,Z822⟩,(R u121 Z2106 121),(R (R Z3076 u44 44) u59 59),Z5065⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5863 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1202,(R (R Z7779 u44 44) u108 108),Z1202,Z1202⟩,Z2406,Z3313⟩,⟨⟨(R u27 Z531 27),(R (R Z6983 u30 30) u94 94),(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1496 u89 89) u94 94),Z2639,Z3762⟩,⟨⟨(R Z723 u94 94),Z7165,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u40 (R u36 Z1831 36) 40),Z2845,(R Z4772 u8 8)⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z7475,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,Z2170,(R u121 Z3138 121),Z5137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5164,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),Z7481,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2214,(R u121 Z3150 121)⟩,⟨⟨(R Z323 u8 8),(R (R Z6720 u30 30) u94 94),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7787,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2429,Z3341⟩,⟨⟨(R u91 Z550 91),Z6992,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1566 27),(R u36 Z2650 36),Z3811⟩,⟨⟨Z732,(R (R Z7195 u44 44) u108 108),Z732,Z732⟩,(R u37 Z1880 37),Z2855,(R Z4781 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5190,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1029 82),Z7676,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u101 Z2304 101),(R Z3207 u94 94)⟩,⟨⟨Z391,(R (R Z6841 u44 44) u108 108),Z391,Z391⟩,⟨Z1250,(R (R Z7832 u44 44) u108 108),Z1250,Z1250⟩,(R u40 Z2455 40),Z3433⟩,⟨⟨Z612,(R (R Z7021 u44 44) u108 108),Z612,Z612⟩,(R Z1629 u30 30),Z2695,Z3861⟩,⟨⟨Z768,(R (R Z7275 u44 44) u108 108),Z768,Z768⟩,(R u101 Z1938 101),(R u121 Z2932 121),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5412 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1124 85),(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2350 u38 38),(R Z3259 u123 123)⟩,⟨⟨(R Z455 u89 89),Z6876,(R Z455 u89 89),(R Z455 u89 89)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2558,Z3589⟩,⟨⟨(R Z668 u69 69),(R (R Z7071 u30 30) u94 94),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2753,(R Z4021 u8 8)⟩,⟨⟨Z810,(R (R Z7363 u44 44) u108 108),Z810,Z810⟩,(R u101 Z1997 101),(R u121 Z2975 121),(R (R Z4894 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z5749 u56 56),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1178 85),(R (R Z7752 u44 44) u108 108),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2380,Z3294⟩,⟨⟨Z499,(R (R Z6939 u44 44) u108 108),Z499,Z499⟩,(R u91 Z1429 91),(R u82 Z2587 82),Z3694⟩,⟨⟨Z701,(R (R Z7138 u44 44) u108 108),Z701,Z701⟩,Z1811,Z2805,(R Z4755 u8 8)⟩,⟨⟨Z829,(R (R Z7442 u30 30) u94 94),Z829,Z829⟩,(R Z2141 u44 44),(R (R Z3101 u108 108) u123 123),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5174 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),(R (R Z7645 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R Z2221 u108 108) u123 123),Z3172⟩,⟨⟨(R Z347 u69 69),Z6727,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1233,(R (R Z7819 u44 44) u108 108),Z1233,Z1233⟩,Z2433,Z3376⟩,⟨⟨(R u91 Z558 91),Z6998,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1584 91),(R u36 Z2657 36),Z3823⟩,⟨⟨Z742,(R (R Z7231 u44 44) u108 108),Z742,Z742⟩,(R u101 Z1890 101),Z2887,(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5204 u56 56),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1034,(R (R (R (R Z7690 u30 30) u44 44) u94 94) u108 108),Z1034,Z1034⟩,(R u101 Z2313 101),Z3211⟩,⟨⟨(R Z402 u104 104),Z6847,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1330 u25 25) u30 30),Z7836,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,Z2471,Z3472⟩,⟨⟨Z618,Z7025,Z618,Z618⟩,Z1649,(R Z2699 u100 100),Z3868⟩,⟨⟨Z774,Z7281,Z774,Z774⟩,(R Z1957 u104 104),(R u121 Z2942 121),(R (R Z4872 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5503 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1131 85),(R (R Z7721 u30 30) u94 94),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2355 u38 38),Z3264⟩,⟨⟨Z480,Z6891,Z480,Z480⟩,(R u27 Z1399 27),Z2573,Z3616⟩,⟨⟨Z672,(R (R Z7111 u44 44) u108 108),Z672,Z672⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2777 u38 38) u56 56),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z814,(R (R Z7379 u44 44) u108 108),Z814,Z814⟩,(R u40 (R u36 Z2016 36) 40),(R u121 Z2979 121),(R Z4901 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z5849 u56 56),Z247,Z247⟩,⟨(R u85 Z1188 85),Z7761,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2388,Z3303⟩,⟨⟨Z506,Z6944,Z506,Z506⟩,(R (R (R Z1469 u21 21) u25 25) u30 30),(R Z2618 u59 59),Z3739⟩,⟨⟨Z708,(R (R Z7154 u44 44) u108 108),Z708,Z708⟩,Z1817,(R Z2830 u56 56),(R Z4761 u8 8)⟩,⟨⟨(R u82 Z924 82),Z7455,(R u82 Z924 82),(R u82 Z924 82)⟩,Z2160,(R u57 Z3111 57),(R Z5084 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5179 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1016 82),(R (R Z7667 u44 44) u108 108),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u37 Z2281 37),Z3186⟩,⟨⟨(R Z352 u69 69),(R (R Z6772 u44 44) u108 108),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1237,(R (R Z7823 u44 44) u108 108),Z1237,Z1237⟩,Z2438,Z3384⟩,⟨⟨Z577,Z7005,Z577,Z577⟩,(R u91 Z1591 91),(R u36 Z2667 36),Z3835⟩,⟨⟨Z754,(R (R Z7246 u30 30) u94 94),Z754,Z754⟩,(R u101 Z1895 101),Z2898,(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5294 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u101 Z2322 101),Z3240⟩,⟨⟨Z406,Z6854,Z406,Z406⟩,⟨(R u27 Z1363 27),Z7844,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2485 u104 104),Z3545⟩,⟨⟨Z644,Z7034,Z644,Z644⟩,(R Z1653 u94 94),(R u101 Z2732 101),Z3876⟩,⟨⟨Z796,(R (R Z7343 u30 30) u94 94),Z796,Z796⟩,(R u40 (R u37 Z1962 37) 40),(R u57 Z2948 57),(R Z4882 u8 8)⟩⟩,⟨⟨⟨Z175,Z5675,Z175,Z175⟩,⟨(R u82 Z1140 82),Z7736,(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2366,Z3270⟩,⟨⟨Z485,Z6899,Z485,Z485⟩,(R u91 Z1421 91),Z2579,Z3641⟩,⟨⟨Z678,(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),Z678,Z678⟩,(R Z1759 u100 100),Z2795,(R Z4355 u56 56)⟩,⟨⟨Z818,Z7428,Z818,Z818⟩,(R u121 Z2096 121),(R (R Z3073 u44 44) u59 59),(R Z5052 u56 56)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5853 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1194,(R (R Z7776 u44 44) u108 108),Z1194,Z1194⟩,Z2401,Z3309⟩,⟨⟨Z511,Z6978,Z511,Z511⟩,(R u85 Z1488 85),Z2630,Z3750⟩,⟨⟨(R Z718 u94 94),Z7159,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u40 (R u36 Z1824 36) 40),Z2839,(R Z4766 u8 8)⟩,⟨⟨(R u82 Z929 82),(R (R Z7471 u44 44) u108 108),(R u82 Z929 82),(R u82 Z929 82)⟩,(R Z2165 u108 108),(R u121 Z3132 121),Z5132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z7671 u44 44) u108 108),Z1025,Z1025⟩,(R u37 Z2291 37),Z3196⟩,⟨⟨Z384,(R (R Z6829 u30 30) u94 94),Z384,Z384⟩,⟨Z1244,(R (R Z7828 u44 44) u108 108),Z1244,Z1244⟩,Z2445,Z3413⟩,⟨⟨Z596,(R (R Z7017 u44 44) u108 108),Z596,Z596⟩,(R u91 Z1598 91),Z2682,Z3854⟩,⟨⟨Z759,Z7261,Z759,Z759⟩,(R u101 Z1901 101),(R Z2910 u104 104),(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5354,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2341,Z3252⟩,⟨⟨(R u65 Z437 65),(R (R Z6866 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1381 91),(R u121 Z2519 121),Z3570⟩,⟨⟨Z657,Z7058,Z657,Z657⟩,(R Z1658 u94 94),(R u101 Z2740 101),Z3882⟩,⟨⟨Z805,(R (R Z7349 u30 30) u94 94),Z805,Z805⟩,(R u37 Z1973 37),(R u57 Z2953 57),(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5736,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1158,(R (R Z7748 u44 44) u108 108),Z1158,Z1158⟩,Z2376,Z3277⟩,⟨⟨Z492,Z6920,Z492,Z492⟩,(R u91 Z1425 91),(R u82 Z2583 82),Z3663⟩,⟨⟨Z686,(R (R Z7130 u44 44) u108 108),Z686,Z686⟩,Z1763,Z2801,(R Z4659 u56 56)⟩,⟨⟨Z823,(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),Z823,Z823⟩,(R u121 Z2109 121),Z3089,Z5066⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5869 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1203,(R (R Z7780 u44 44) u108 108),Z1203,Z1203⟩,Z2407,Z3314⟩,⟨⟨(R u91 Z541 91),(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1553,(R Z2642 u123 123),Z3763⟩,⟨⟨Z724,Z7167,Z724,Z724⟩,(R u36 Z1834 36),Z2847,(R Z4775 u8 8)⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z7476,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,(R (R Z2193 u44 44) u59 59),(R u121 Z3142 121),Z5158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18661 ok18661)
