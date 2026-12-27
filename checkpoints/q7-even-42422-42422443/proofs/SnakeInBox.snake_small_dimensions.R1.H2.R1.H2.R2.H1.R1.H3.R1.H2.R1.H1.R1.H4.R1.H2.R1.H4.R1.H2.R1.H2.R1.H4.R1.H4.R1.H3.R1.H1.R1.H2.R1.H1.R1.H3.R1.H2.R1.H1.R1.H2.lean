import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s27961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1071978771064406110) (lf 57349)) (node (lf 31338833158153) (lf 8265105198911463276568) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028807) (lf 6272532570977943535624) (lf 7047028807) (lf 7047028807)) (node (lf 138554371768492) (lf 1062971567783002132) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 900812294652502148) (lf 878297595049787416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049810447) (lf 6862963506918730334248) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076770979996205891734) (lf 792708305234821128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974951) (lf 129757942186010) (lf 974951) (lf 974951))) (node (node (lf 48930482233365) (lf 1135033563021803622) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515687) (lf 864793390553235514) (lf 1515687) (lf 1515687)) (node (lf 1576329145255452702) (lf 6272613639069771235342) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 2105473) (lf 1153051257717391392) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516209176) (lf 109964048269376) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 972875936540852256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 108203214782563847118798886) (lf 1062971567380348942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 891809487940714544) (lf 3277083) (lf 3277083)))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 9445777922907221852254) (lf 873787397950718084)) (node (lf 101716168319113) (lf 6346436651858344083484) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 7305577260705321746440) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144045712696983726) (lf 1071944679626637338) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11678236815) (lf 107213658914856) (lf 11678236815) (lf 11678236815)) (node (lf 8781505959783715651726) (lf 8412580081105698816040) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526963769369) (lf 7969885227341442498568) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360888) (lf 936842191719186464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639541) (lf 1144030862041284692) (lf 8120639541) (lf 8120639541)) (node (lf 53332690018337) (lf 7969732108252646506510) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926621089889) (lf 1044925280483246116) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 2886000675) (lf 138555109113976) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 135803646066730) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 936836693355659284) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195179) (lf 1153035865628344368) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 1342097980676988962) (lf 7084333436405832597532) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1835217) (lf 999873890375385096) (lf 1835217) (lf 1835217)) (node (lf 2007219) (lf 1071950177184858138) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371454885892) (lf 1116999922454822970) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 6641611587432091074604) (lf 97318524526761) (lf 97318524526761)) (node (lf 136904298930329) (lf 8781650052977196253192) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846119099) (lf 114359947198496) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813397) (lf 123155906297886) (lf 10805813397) (lf 10805813397)) (node (lf 16711622809) (lf 806234502379896840) (lf 16711622809) (lf 16711622809)) (node (lf 15101272225) (lf 792711603769704462) (lf 15101272225) (lf 15101272225)) (node (lf 1157563659344150720) (lf 1062971568856743972) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 88255274414894044227608610) (lf 7822176175558769311768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744801) (lf 118759269007420) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659657) (lf 8560054943508725055508) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506487) (lf 118761215164476) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926082057) (lf 13087637548) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350181) (lf 7379481342685233922078) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443416725) (lf 9445453616455050592264) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 114362497417242) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517438318590189256710) (lf 1135023667417153620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 7379508373079091216430) (lf 1482805) (lf 1482805)) (node (lf 16980336797) (lf 1062930885449515022) (lf 16980336797) (lf 16980336797)) (node (lf 69827243663455) (lf 1044949473497514016) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 855771900802154638) (lf 98967723868206) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064504365) (lf 806234503185203220) (lf 33539064504365) (lf 33539064504365)) (node (lf 6778806309) (lf 1152999578522845198) (lf 6778806309) (lf 6778806309)) (node (lf 3211535) (lf 1062958375119667242) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113757855876) (lf 9371756720948718764056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 827477) (lf 129756869058648) (lf 827477) (lf 827477)) (node (lf 16846266603) (lf 999880487445430292) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 999913479773864006) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286727) (lf 3375461) (lf 1153049061915361384) (lf 286727)) (node (lf 89464347790445215167578120) (lf 9150593950447406153752) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729259986953) (lf 936826796945555464) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 1071986463619268628) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1409156) (lf 1008913529116033048) (lf 1409156) (lf 1409156)) (node (lf 97318524477583) (lf 8486276985408123666472) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287348821) (lf 8560081958509419560968) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 738678303845810208) (lf 2023655) (lf 2023655))) (node (node (lf 84628054252196339615170568) (lf 139651063988336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466535) (lf 1116998268758130752) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 936836692953006094) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841345) (lf 8560054952304818077732) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677910169) (lf 12885819456) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592303) (lf 1153019921635999776) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 9445804900524521013262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 129754183729200) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73733) (lf 3457393) (lf 1071986469256413288) (lf 73733)) (node (lf 128105521225897) (lf 7084306414808068325404) (lf 128105521225897) (lf 128105521225897)) (node (lf 972891882211819656) (lf 8559955857719852957704) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 70926084153393) (lf 891802890870751258) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1812111379) (lf 954870335063883822) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 8412616109902717845544) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441764553) (lf 972891877848842248) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056315) (lf 8781415878990712094752) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825541145) (lf 1035953266137808996) (lf 3825541145) (lf 3825541145)) (node (lf 15101321433) (lf 8781388847497343172622) (lf 15101321433) (lf 15101321433)) (node (lf 141304359002337) (lf 8560181053094384680996) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15235063971) (lf 7084252369413516525592) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 891811144321777712) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755017) (lf 1062937482922033172) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326251) (lf 8781623053369664536624) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 102816082665643) (lf 7084387479601361141788) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430150867) (lf 1152996279987683336) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 972874282441244698) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190661) (lf 963877535526600768) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544936) (lf 7822203208151649861676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9150593986187843240088) (lf 1153051256106778632) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 14020102025499227619388) (lf 129753109987360) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18144022454295) (lf 98967321215016) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576050203) (lf 135803645788168) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345441489) (lf 8191147080333092323342) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260675) (lf 792726996932493354) (lf 3260675) (lf 3260675))) (node (node (lf 95119098552483) (lf 9150341748868272947224) (lf 95119098552483) (lf 95119098552483)) (node (lf 869299194036617376) (lf 135803646296134) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608430249) (lf 792714902304587796) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195197) (lf 130855843250236) (lf 3195197) (lf 3195197)))) (node (node (node (lf 79791760605869319544422404) (lf 13087801408) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739125925) (lf 7084387480700872769566) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775721031) (lf 936838891573641224) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 122059750096922) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 1117010368419266646) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 9150485876150976970798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980287645) (lf 738668406630465550) (lf 16980287645) (lf 16980287645)) (node (lf 141304358985967) (lf 8191327234213792120864) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140627843072142) (lf 117659421818926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 135803645886484) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681061) (lf 8781541969884674048014) (lf 130307497681061) (lf 130307497681061)) (node (lf 3326223) (lf 129756332113962) (lf 3326223) (lf 3326223))) (node (node (lf 6912598055) (lf 7822284261949826400280) (lf 6912598055) (lf 6912598055)) (node (lf 1468229559387750471) (lf 1112519964743286878) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040943787) (lf 1062958373643272212) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 8560262136579375169606) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1062971572346404952) (lf 1204357)) (node (lf 97318121824421) (lf 6198817663272125448220) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745161) (lf 1062927586511929352) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584177088541540398) (lf 792721498568917018) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1215997190170861574) (lf 900827138327379996) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 96218744414351) (lf 7379481348182792060968) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348761) (lf 114358336585736) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 8191093047033168429088) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 119307817394325) (lf 86871619387416) (lf 119307817394325) (lf 119307817394325)) (node (lf 2023615) (lf 9372062987713613070400) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 1062937482519379982) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023743073) (lf 936845490522554404) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123708011454617) (lf 116561655005256) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 114361223118884) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 114359141613588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 8191246178216592326704) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122437) (lf 3539315) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 9150341751067296202780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874766045320) (lf 720650709317664776) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1657395039200673840) (lf 1044925280483049498) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 29139004497941) (lf 878304193998700596) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 8486529186987256873000) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441666201) (lf 1071971069651173384) (lf 119311441666201) (lf 119311441666201)) (node (lf 17114833147) (lf 936845490254118944) (lf 17114833147) (lf 17114833147))) (node (node (lf 1270046982634954770) (lf 102265050841116) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12416622761) (lf 1144040757645934694) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 7305676343195658960910) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358772929) (lf 1044949473765949476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 70922862567473) (lf 999897535378866224) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129454227497) (lf 738671706776043540) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 9445732861622180626480) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981860438178) (lf 8412670146501176623132) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1744981) (lf 720650711196762120) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 1071953475719790618) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 109964249923656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995944616) (lf 7084360466799689891884) (lf 105564995944616) (lf 105564995944616)) (node (lf 1794259) (lf 6272559595874242691086) (lf 1794259) (lf 1794259)) (node (lf 141304224719085) (lf 7969885240535582031904) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52231030448159) (lf 125355600674856) (lf 52231030448159) (lf 52231030448159)) (node (lf 1126004372998078634) (lf 129754385678344) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746397715736690848) (lf 9445525677347623534606) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3383707) (lf 8560081977201117233194) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 7084324427007554584600) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933327044768) (lf 118761215909976) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835670185) (lf 8191147083631627206676) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309887) (lf 129756868313148) (lf 3309887) (lf 3309887)))) (node (node (node (lf 110512261111943) (lf 15033983072) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906250925) (lf 8412580075608140677150) (lf 15906250925) (lf 15906250925)) (node (lf 122610110882003) (lf 6494019600652427411464) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549861) (lf 140751448047642) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429708439) (lf 1135030264486920288) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296319140) (lf 7379562419573154644020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138553096568988) (lf 114358738960398) (lf 138553096568988) (lf 138553096568988)) (node (lf 141304358887615) (lf 9445705831228323332128) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311925) (lf 98418102239258) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081079461) (lf 129756331884558) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277077) (lf 1062968270724464682) (lf 3277077) (lf 3277077))) (node (node (lf 15503532199) (lf 8412616101106624823320) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044231) (lf 1071984266676387944) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639781) (lf 129756331933716) (lf 139104127639781) (lf 139104127639781)) (node (lf 3293523) (lf 9445804931310846591046) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1071986468182671448) (lf 1335431)) (node (lf 128104447402121) (lf 7379409283991684235292) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 6051198663690790535176) (lf 128107668906183) (lf 128107668906183)) (node (lf 139654017663206) (lf 972865486348091418) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1215997190170861574) (lf 878300893987373086) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131404458745999) (lf 7084387486198430908456) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769429) (lf 129751499374600) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 9445471644047699640352) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119307817394313) (lf 98966247473176) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361316282518) (lf 1117002666804641864) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 6493992582353198022670) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590849) (lf 9445525689442251440164) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880453062808) (lf 15301738596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 129754385907748) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 6272613642368306118676) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 999913478297468976) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 6862963500321660567580) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15705260226) (lf 74770817433608) (lf 15705260226) (lf 15705260226)) (node (lf 111830139851395718072385586) (lf 114360618139674) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 1135014320561684532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126824) (lf 9150620980841263448104) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311307448473) (lf 1062968268442763272) (lf 119311307448473) (lf 119311307448473)) (node (lf 17114816747) (lf 1062946279820492832) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477275) (lf 94568603549726) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 806225706286743560) (lf 12953526425) (lf 12953526425)) (node (lf 123710025113761) (lf 8560054940210190172174) (lf 123710025113761) (lf 123710025113761)) (node (lf 141303956119745) (lf 8560262117887677497380) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 55528357437477) (lf 6346436649659320827928) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 13959135283) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66528037642281) (lf 1062939681945321492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 1153051258791133232) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 6641602572536254922782) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 8191075019440519381000) (lf 14564368595) (lf 14564368595)) (node (lf 8121131109) (lf 122052099407898) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957885309060) (lf 1008922877850550356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 9297996777246626889772) (lf 1482931) (lf 1482931)) (node (lf 16980386011) (lf 936830095883141134) (lf 16980386011) (lf 16980386011)) (node (lf 1153060609606975724) (lf 8781541979780278698016) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 122606352326799) (lf 98967589650476) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026805) (lf 972875935332892686) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 999877188910546958) (lf 15772475619) (lf 15772475619)) (node (lf 3260681) (lf 129753781076010) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113757855906) (lf 6862999526919656341528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 15839396019) (lf 1859779) (lf 1859779)) (node (lf 1117020816129196200) (lf 9445525680646158417940) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522881) (lf 129757942186044) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900803497552822404) (lf 16644595832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189349391) (lf 9298185920734395400222) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609976631495) (lf 8560054936911655288840) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 1071975465952673818) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143619768341) (lf 1135032463510175844) (lf 18143619768341) (lf 18143619768341)) (node (lf 516135) (lf 9371810779537410097204) (lf 516135) (lf 516135)) (node (lf 69825498701855) (lf 129751901749262) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106302) (lf 9445732852826087604256) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625612834976808796184) (lf 105565599039546) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810925) (lf 118759269007386) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008066820260004) (lf 8560262105793049591822) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522841) (lf 9445732858323645743146) (lf 3522841) (lf 3522841))) (node (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 5460875831733246869512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138554371817700) (lf 8560262109091584475156) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211615) (lf 1071975472529522776) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 1153043564357222494) (lf 155653)) (node (lf 57727112224777) (lf 963853890657894424) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528713) (lf 6493893499862860808200) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 8781650059574266019860) (lf 1957999) (lf 1957999))) (node (node (lf 11611119749) (lf 878300893584719896) (lf 11611119749) (lf 11611119749)) (node (lf 105015240155307) (lf 7084324435803647606824) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076798002144061472918) (lf 936845488643506184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974935) (lf 130857722298394) (lf 974935) (lf 974935))) (node (node (lf 48929945329673) (lf 1144040762276560998) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515671) (lf 9298023806540972556346) (lf 1515671) (lf 1515671)) (node (lf 12913288357932668993566) (lf 6493974567954688507918) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023841401) (lf 6494019616045590200356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357631641) (lf 116561118134336) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 1112507865954451488) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 131407277777123) (lf 9445732842930482954254) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293467) (lf 114361020940336) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3309935) (lf 1071986468585324638) (lf 1089541)) (node (lf 128105521160357) (lf 6420223628153316507676) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 936830095480487944) (lf 128107132035209) (lf 128107132035209)) (node (lf 70926084202601) (lf 1153009474127265818) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 95668115988614) (lf 1116999921246863400) (lf 95668115988614) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 9150449844055423057960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103971162662587912732344344) (lf 8560181037701221892104) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445854497302812229816) (lf 7969759139746015428640) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822190145161576596) (lf 117657945423896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362543145) (lf 9150593984532266614870) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 8191093037137563779086) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926621089857) (lf 129753378422820) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6644129827) (lf 139654620758136) (lf 6644129827) (lf 6644129827)) (node (lf 17114325179) (lf 972875937211940906) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 7969714097152671875092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 1342104577880981547) (lf 6862999529118679597084) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15034097864) (lf 1044909887320178696) (lf 15034097864) (lf 15034097864)) (node (lf 2056439) (lf 96761050169370) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 1135014320964337722) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 6862972516317008347180) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903761928345) (lf 9445732839631948070920) (lf 136903761928345) (lf 136903761928345)) (node (lf 9372081034554964132026) (lf 972865486348320800) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319069) (lf 10604118046) (lf 1319069) (lf 1319069)) (node (lf 1531963) (lf 806237800914829320) (lf 1531963) (lf 1531963)) (node (lf 17248821457) (lf 7305703364793423233038) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 9445732855025110859812) (lf 3162371) (lf 3162371))) (node (node (lf 88255274378863047984037892) (lf 8412471985918548705304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288670369) (lf 140749501890620) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608659625) (lf 1062942980480253972) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522871) (lf 122059750096956) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061028098481635332) (lf 13087653934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686315) (lf 7084360459103108497438) (lf 11879686315) (lf 11879686315)) (node (lf 1098997070630109332) (lf 6272631650169745866760) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566517) (lf 1044943972181000218) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 1144030866671910996) (lf 10268893331) (lf 10268893331)) (node (lf 31339638464533) (lf 864786793483468846) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980386005) (lf 8781316789903305113614) (lf 16980386005) (lf 16980386005)) (node (lf 115457138711704186634747966) (lf 129756332032032) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999887088878010510) (lf 102266258800686) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 33539064504349) (lf 806237801720135700) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 936857583674245134) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 972891880130543658) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 7822257240352062128152) (lf 1368103) (lf 1368103)) (node (lf 1459221260487163908) (lf 135805525491800) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15906726059) (lf 129752304680980) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 1044949476047650886) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 130857723101294) (lf 286739)) (node (lf 89464347826474012186542088) (lf 9371954879332323426328) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7047159881) (lf 7969633025762309292040) (lf 7047159881) (lf 7047159881)) (node (lf 69826438291503) (lf 1153051256912085012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1409180) (lf 107212585173016) (lf 1409180) (lf 1409180)) (node (lf 131403519221927) (lf 774711502401011752) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526426882133) (lf 1062946278209880072) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 7305649331493499338784) (lf 2023639) (lf 2023639))) (node (node (lf 88520954929289) (lf 1135043458626453624) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 1135012667536048192) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 7969714093854136991758) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808625) (lf 1062942981553995812) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 123705863954585) (lf 136352327729216) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592287) (lf 1153057305031344160) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526599) (lf 720657306387431444) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244321) (lf 1071953475719888944) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 1153051262549229672) (lf 2483200005)) (node (lf 128104984289417) (lf 7379454319987958022172) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249747592) (lf 1062930885046861832) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657395039200723048) (lf 114360215437338) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 945853788350218387) (lf 963877534318641198) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 62125695688745) (lf 900812291967615016) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622509769) (lf 999913475613114376) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523849851) (lf 9445498665645463912480) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404224882845128286226) (lf 138548666662936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639529) (lf 9150621013826612281444) (lf 8120639529) (lf 8120639529)) (node (lf 15101321425) (lf 9445471634152094990350) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002305) (lf 1062958374717014052) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11476983971) (lf 6198817661073102192664) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 114361223217200) (lf 1581121) (lf 1581121)) (node (lf 66527500754985) (lf 8781370836397368541204) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178801) (lf 9445705840024416354352) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 129204361732267) (lf 7822284264148849655836) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698602707) (lf 6051252706886319079432) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 999895880608120858) (lf 2056371) (lf 2056371))) (node (node (lf 117110136316053) (lf 107215269527616) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409704) (lf 8264925065921484406828) (lf 97318457409704) (lf 97318457409704)) (node (lf 9150593986187843141784) (lf 666610811921399822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141304224768237) (lf 1071944679626866720) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18144022454287) (lf 102265856147496) (lf 18144022454287) (lf 18144022454287)) (node (lf 67623924883483) (lf 972875934930239496) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709622460577) (lf 8560081961807954444302) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293443) (lf 7305703380186586021930) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499043) (lf 6420241640352802766872) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231119024) (lf 1112516664597741638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835899593) (lf 7305703368091958116372) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244349) (lf 140751448047676) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9740205152083657170950) (lf 13423370312) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906218155) (lf 8412553054010376405022) (lf 15906218155) (lf 15906218155)) (node (lf 52232641372183) (lf 7969732104954111623176) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 127557308317722) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 1135024766928781398) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 1144009971320356910) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138553499271380) (lf 765690004797341710) (lf 138553499271380) (lf 138553499271380)) (node (lf 141304358985951) (lf 8560262115688654241824) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 999903581552427150) (lf 11677859886) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860061) (lf 972875935735545876) (lf 68723570860061) (lf 68723570860061)) (node (lf 134706081112293) (lf 972891878251495438) (lf 134706081112293) (lf 134706081112293)) (node (lf 3178773) (lf 1071971071932874794) (lf 3178773) (lf 3178773))) (node (node (lf 11342766243) (lf 9371810764144247308312) (lf 11342766243) (lf 11342766243)) (node (lf 1468220762355195910) (lf 1153043562411065438) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15772442795) (lf 972891878654148628) (lf 15772442795) (lf 15772442795)) (node (lf 3260743) (lf 1062968272603512902) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 8781650096957661364312) (lf 1335429)) (node (lf 92919941079177) (lf 6641539521041959993372) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013063) (lf 8781289765007005958152) (lf 119311039013063) (lf 119311039013063)) (node (lf 140203773485287) (lf 87964957016090) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 148436083138566) (lf 107212853608476) (lf 148436083138566) (lf 148436083138566)) (node (lf 105015105904783) (lf 8412499016312405999656) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526426882121) (lf 972852292208787464) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 8560027928508030550048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1368215) (lf 8486529204579442917448) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 8781370833098833657870) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023743041) (lf 7969786163542802956324) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1008894837821505688) (lf 126457259802696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341871) (lf 114360216117284) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 972858889278275604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 1062958375522320432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 9297915703657241051164) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1794243) (lf 738665108095582216) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 129753378226202) (lf 1007733) (lf 1007733))) (node (node (lf 46731190542357) (lf 878307492533633076) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446953) (lf 1026913081534218280) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043033) (lf 1153035862943989768) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599019) (lf 7969786161343779700768) (lf 16980599019) (lf 16980599019))) (node (node (lf 1270046982769172498) (lf 105563585773596) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12416622745) (lf 1135043453861691504) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490649) (lf 936842190511226894) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304224751841) (lf 129756332064804) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 29139809902627) (lf 7379409281792660979736) (lf 29139809902627) (lf 29139809902627)) (node (lf 70922862567457) (lf 1044933531652653104) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500738633) (lf 936838892378947604) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 1062977067220271152) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 1053944579064430763) (lf 1144000075715706908) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5704933397) (lf 7305631303900850290696) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056518695862450) (lf 1153018270220419098) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309074) (lf 1135017070347386952) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 9297969755648862617644) (lf 434227) (lf 434227)) (node (lf 2056411) (lf 6493920524759159963662) (lf 2056411) (lf 2056411)) (node (lf 17249050869) (lf 8191246169420499304480) (lf 17249050869) (lf 17249050869))) (node (node (lf 52228882915343) (lf 11275206696) (lf 52228882915343) (lf 52228882915343)) (node (lf 137451705688242) (lf 806225706689396750) (lf 137451705688242) (lf 137451705688242)) (node (lf 6913040483) (lf 891790796243042318) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 1062946280491581482) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 7822194189957278826520) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027619828400288) (lf 135804183248984) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117020816129425608) (lf 8560081965106489327636) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 1071975465952673852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218149) (lf 9298059819944828796958) (lf 15906218149) (lf 15906218149)) (node (lf 119311441748167) (lf 936842190108573704) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549845) (lf 999917870841004058) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642887) (lf 1035953271707844708) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319124) (lf 7822284277342989189172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553499222172) (lf 972855590743392270) (lf 138553499222172) (lf 138553499222172)) (node (lf 141304358756543) (lf 8560289137286418513952) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53328528793625) (lf 125356405981236) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221912093) (lf 135801497583642) (lf 35738221912093) (lf 35738221912093)) (node (lf 1099008067021611234) (lf 1071971070053826574) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3293461) (lf 8781623050071129653290) (lf 3293461) (lf 3293461))) (node (node (lf 11745419427) (lf 900803495874592792) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789314) (lf 1112519965414375528) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307900350637) (lf 1071971070456479764) (lf 130307900350637) (lf 130307900350637)) (node (lf 3359063) (lf 999917878491463768) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1153051261475487832) (lf 1597575)) (node (lf 101716705222821) (lf 8412426952121298173980) (lf 101716705222821) (lf 101716705222821)) (node (lf 119310502125705) (lf 6272559592575707807752) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407344877742) (lf 999887084514967578) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 878304192522305566) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 7379535391378320605224) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287332377) (lf 1071931485487333384) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 6494019613846566944800) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119309428072601) (lf 102264782405656) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362543157) (lf 8265105231896812109908) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915530088606) (lf 738668408241160206) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889525345) (lf 891802890870947876) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1335331) (lf 16643981424) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 806241101731463210) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 6493974571253223391252) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408169) (lf 1044949474571255856) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 15034097864) (lf 891787497707880456) (lf 15034097864) (lf 15034097864)) (node (lf 2056437) (lf 999892582073188378) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 1144021519816441908) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678124) (lf 1116985074618597416) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136903762026649) (lf 8781623031379431981064) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114816731) (lf 8781442900588476366880) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025429) (lf 95668115193886) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 98415417704456) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 1062942980077600782) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124410592) (lf 1062968270321811492) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 55528894308389) (lf 6641584554839210524696) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 13960110140) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807456308923179341512744) (lf 8781388850795878055956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522869) (lf 114362497417276) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 6862963501421172195358) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 8560009900915381501960) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 15838183450) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 1026937276360065108) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 864785693971841068) (lf 1532083) (lf 1532083)) (node (lf 15101288605) (lf 7969660050658608447502) (lf 15101288605) (lf 15101288605)) (node (lf 2089087) (lf 9445624766435030515744) (lf 2089087) (lf 2089087))) (node (node (lf 122608365609119) (lf 102266124582956) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026797) (lf 129754385727502) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 1044913185855340558) (lf 15504007331) (lf 15504007331)) (node (lf 3293449) (lf 1071950177185005610) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 7084360455804573614104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 696393) (lf 16577822928) (lf 696393) (lf 696393)) (node (lf 1117020815994978472) (lf 891794094777925652) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3547567) (lf 1153049056546455612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060971) (lf 9372080983420424912926) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609976533143) (lf 1062942979674947592) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 129757271015450) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346057) (lf 1144039662764933220) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123072213014) (lf 9371954894725486215220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 1071934784021938190) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 1062977066146529312) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756950164884652056) (lf 12483166266) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810909) (lf 806241101060374560) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611172) (lf 1062968268845416462) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162395) (lf 1062977066817617962) (lf 3162395) (lf 3162395))) (node (node (lf 22542605918217) (lf 8412670144302153367576) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 639585915622244360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307833233580) (lf 1062968269248069652) (lf 130307833233580) (lf 130307833233580)) (node (lf 3244383) (lf 1153040265822339160) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 129757943038056) (lf 286725)) (node (lf 57727649128457) (lf 9150548914451132366872) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745223) (lf 639585917903945736) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574823) (lf 9445732846229017837588) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11544002692) (lf 954870333587488792) (lf 11544002692) (lf 11544002692)) (node (lf 97318524510351) (lf 7379472340983537303592) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798001593970114710) (lf 7969786148149640167432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 140753327095834) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233353) (lf 136352529055856) (lf 48930482233353) (lf 48930482233353)) (node (lf 2023609) (lf 9150593972437638709312) (lf 2023609) (lf 2023609)) (node (lf 1576329145188270110) (lf 720654009731645454) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 70927023841393) (lf 7305676355290286866468) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 106113677910173) (lf 117660629778496) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 129754385874976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108608643271) (lf 1062977064938569742) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326235) (lf 972874282441343024) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1153051261878141022) (lf 1409359877)) (node (lf 128104447385737) (lf 6641584557038233780252) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 7969660047360073564168) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856913457) (lf 792723697592205338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 9298023796645367906344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103972048137830297584074776) (lf 1062958372837965832) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9187586568371679461560) (lf 8191120068630932701216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 1144031961552912470) (lf 4362543129) (lf 4362543129)) (node (lf 70925010280481) (lf 8560027918612425900046) (lf 70925010280481) (lf 70925010280481)) (node (lf 70926084087873) (lf 936857585150640164) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 11208532131) (lf 139654889193596) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 129754385956906) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243913) (lf 8191075026037589147668) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260715) (lf 8560262124484747264048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 1342104577746755618) (lf 7084360458003596869660) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5839167571) (lf 129751499096072) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 891809487940616218) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 1144021520219095098) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 7084333445201925619756) (lf 106114751783081) (lf 106114751783081)) (node (lf 9150593986187843240136) (lf 1062977064535916552) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2072701) (lf 999887084515196960) (lf 2072701) (lf 2072701))) (node (node (lf 1286293) (lf 94569274638376) (lf 1286293) (lf 1286293)) (node (lf 33539064422427) (lf 806241099449761800) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101206689) (lf 936845489046159374) (lf 15101206689) (lf 15101206689)) (node (lf 3195139) (lf 1062977066414964772) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 8486258962213521129496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 140754065293372) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915977) (lf 8781415872393642328084) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 127557308317756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143286557491204) (lf 13087703092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 8412526032412612132894) (lf 130304007577771) (lf 130304007577771)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 129755660206106) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671562903) (lf 1008923977362178134) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 7822320302841473335342) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101239453) (lf 9445399576558056931342) (lf 15101239453) (lf 15101239453)) (node (lf 115457138711704186634616894) (lf 1071971071261786144) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609750) (lf 105564793733166) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 68723570860085) (lf 98416223289364) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604255219359170596) (lf 7969885230639977381902) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260687) (lf 999913477894815786) (lf 3260687) (lf 3260687))) (node (node (lf 3154452519) (lf 837753101091291160) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 1153040263876182104) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 1153002877057728532) (lf 16040943843) (lf 16040943843)) (node (lf 3162439) (lf 129756332343366) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1161947396767268868) (lf 3457381) (lf 140753327751296) (lf 1161947396767268868)) (node (lf 89464347826477860678582280) (lf 9150611964845915668504) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5973286921) (lf 8190993954647226564616) (lf 5973286921) (lf 5973286921)) (node (lf 1648379043718676526) (lf 738678302235164698) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 11544002692) (lf 1116999920173121560) (lf 11544002692) (lf 11544002692)) (node (lf 105015240155279) (lf 9297933724652820332584) (lf 105015240155279) (lf 105015240155279)) (node (lf 48934106603545) (lf 9445525674049088651272) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 936838893184253984) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394327) (lf 1144052856904466556) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564839) (lf 1144019866925006912) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8191075022739054264334) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 9445498667844487168036) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 806241101328810020) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 792714901499101204) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 936857585955946544) (lf 3277089) (lf 3277089)))) (node (node (node (lf 172037) (lf 3359091) (lf 1153052362329292910) (lf 172037)) (node (lf 128105521160329) (lf 7822176177757792567324) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296258696) (lf 8781316786604770230280) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13577380161132323209264) (lf 972867685371379738) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1220629) (lf 1026927929101942830) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 9298059825442386935848) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930391) (lf 1044949471886901256) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615675) (lf 792721499374354464) (lf 8389615675) (lf 8389615675))) (node (node (lf 1270031589472165906) (lf 139648178307096) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120639513) (lf 1117018059967430756) (lf 8120639513) (lf 8120639513)) (node (lf 17248821471) (lf 6494019603950962294798) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969569) (lf 972891879727890468) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15235113123) (lf 6346391613663047041048) (lf 15235113123) (lf 15235113123)) (node (lf 35738356162593) (lf 135803646115888) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642341) (lf 9445453623052120358932) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 8560289146082511536176) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431523) (lf 8265006121918684200988) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134419) (lf 6272613635771236352008) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1044931877552914458) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 1116999922857476160) (lf 117110136348821) (lf 117110136348821)) (node (lf 105564995961004) (lf 8412499018511429255212) (lf 105564995961004) (lf 105564995961004)) (node (lf 9150593986187708924056) (lf 5903624714399380570126) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17249050875) (lf 1153009474127495200) (lf 17249050875) (lf 17249050875))) (node (node (lf 52229017165851) (lf 105564391079976) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 1044933528968298504) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345441441) (lf 1062946278612533262) (lf 141302345441441) (lf 141302345441441)) (node (lf 3318163) (lf 936845490925207594) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231119008) (lf 129755661099078) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899561) (lf 936845489448812564) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277117) (lf 999917870841004092) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205152083657170948) (lf 14228676692) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 9371783745845017919518) (lf 11879686309) (lf 11879686309)) (node (lf 103367511432038939215151126) (lf 8560027915313891016712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 15839395866) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429642899) (lf 123158389456992) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 7084387492795500675124) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159933780124) (lf 792711602964217870) (lf 123159933780124) (lf 123159933780124)) (node (lf 141304358985919) (lf 1062968270053376032) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 999897533499818004) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132901) (lf 999913476015767566) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 1153035865225691178) (lf 3195157) (lf 3195157))) (node (node (lf 11745435815) (lf 7822320290746845429784) (lf 11745435815) (lf 11745435815)) (node (lf 1468229558448218118) (lf 1153057309192093790) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16846250155) (lf 999913476418420756) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 1062971571138445382) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 9445732883612413182040) (lf 1597573)) (node (lf 97318121824393) (lf 6862900449926877265948) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 666607513386516488) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994799) (lf 891800691847462938) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 148437156880390) (lf 1116999920441557020) (lf 148437156880390) (lf 148437156880390)) (node (lf 131403384971407) (lf 7084360464600666636328) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882073) (lf 999873890375663624) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 1062939682750627872) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (node (lf 2023591) (lf 1026930673720262728) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 9445453619753585475598) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889590897) (lf 8191147092427720228900) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8265006124671624773784) (lf 139652339056726) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96114251527134608856825886) (lf 135803646017572) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266164902) (lf 129752304402452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 9445624775231123537968) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 9371702679952213475356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1925315) (lf 765686706262458376) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 792726996127137818) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 1026927929504596020) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 9150611973642008690728) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136904298930389) (lf 8191327221019652587528) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980599003) (lf 8191147090228696973344) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 10469900316) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1144050653250650224) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179297) (lf 7969759129850410778638) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304224751809) (lf 1071971071530221604) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528088969251) (lf 7822131139562495524888) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862469153) (lf 129754386006064) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738601) (lf 7969732111551181389844) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 8781695110963702595632) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204834) (lf 6862945487022662680606) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5973385237) (lf 936836692550352904) (lf 5973385237) (lf 5973385237)) (node (lf 2007157) (lf 13959135258) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 1144024269602144328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 9371756731943835041836) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 666610814203101198) (lf 14967070931) (lf 14967070931)) (node (lf 17249050861) (lf 8560181050895361425440) (lf 17249050861) (lf 17249050861))) (node (node (lf 88521357582479) (lf 138549740404776) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451504287914) (lf 114361222938638) (lf 137451504287914) (lf 137451504287914)) (node (lf 15504023779) (lf 114358739238926) (lf 15504023779) (lf 15504023779)) (node (lf 3211529) (lf 9445525692740786323498) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 122059750793310) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 1062946279015186452) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 1153040260453302332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 15436636262) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 8412679154799943008286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881991) (lf 7969759126551875895304) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 1044953867785797658) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 125357412712548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 864790092018352180) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 999877188910268430) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 1062971568588308512) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293663) (lf 12080513076) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311917) (lf 13960110106) (lf 68723839311917) (lf 68723839311917)) (node (lf 1062977070778040484) (lf 1153035863346642958) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227927) (lf 1062971569259397162) (lf 3227927) (lf 3227927))) (node (node (lf 15503515811) (lf 9371846792941266337816) (lf 15503515811) (lf 15503515811)) (node (lf 963880284776317062) (lf 130857722863726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127639725) (lf 1153035863749296148) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490135) (lf 1044953874765250648) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 9445804941206451241048) (lf 1597587)) (node (lf 97318121808009) (lf 711654510547943452) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 6493920521460625080328) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017663150) (lf 1044923081459761178) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10604372102) (lf 107212987826206) (lf 10604372102) (lf 10604372102)) (node (lf 8781505959783715651750) (lf 8412553059507934543912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 1152996279987961864) (lf 48933972287513) (lf 48933972287513)) (node (lf 136904835801273) (lf 765699901610082336) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639465) (lf 9150548947436481200212) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 7305649321597894688782) (lf 1843297) (lf 1843297)) (node (lf 70926889525313) (lf 114360215633956) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 2885984291) (lf 16912449648) (lf 2885984291) (lf 2885984291)) (node (lf 17114341567) (lf 114361223168042) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 720657308266528788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457321) (lf 129756332163120) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 6641611578635998052380) (lf 32438747504683) (lf 32438747504683)) (node (lf 15034097864) (lf 114358336307208) (lf 15034097864) (lf 15034097864)) (node (lf 2007267) (lf 1044928579017981978) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371656237074) (lf 878307492936286266) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333678120) (lf 1134999473396514856) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136904298930377) (lf 9445705818034183798792) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114816699) (lf 9445525687243228184608) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537319477269) (lf 105563719991326) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416524441) (lf 806232303356608520) (lf 12416524441) (lf 12416524441)) (node (lf 15101272273) (lf 8781415869095107444750) (lf 15101272273) (lf 15101272273)) (node (lf 1157564759124410560) (lf 8781623046772594769956) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 55528894341157) (lf 7084306412609045069848) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268019740704) (lf 13959618620) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108807751488355205353373736) (lf 6494019607249497178132) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359031) (lf 129755660206140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 9297933719155262193694) (lf 33538393350187) (lf 33538393350187)) (node (lf 16443449557) (lf 1062937482116726792) (lf 16443449557) (lf 16443449557)) (node (lf 8121131061) (lf 130849266171930) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 116561319690324) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 9298023798844391161900) (lf 1466531) (lf 1466531)) (node (lf 16980336853) (lf 8191020979543525720078) (lf 16980336853) (lf 16980336853)) (node (lf 70927023726687) (lf 972891879459455008) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218043535) (lf 105564659515436) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 98416223010836) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 129751902027790) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 936857585553293354) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 7822230218754297856024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 827465) (lf 130855843815534) (lf 827465) (lf 827465)) (node (lf 16040960235) (lf 114359141892116) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 130857722298428) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793297612932) (lf 17047249022) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 6420241649148895789096) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061571270) (lf 8781415865796572561416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991351) (lf 1071978764487606298) (lf 991351) (lf 991351))) (node (node (lf 18143619751945) (lf 126456924340326) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 1144013269855240244) (lf 1515699) (lf 1515699)) (node (lf 1576329145255452758) (lf 1152999578522566670) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 9445881518900173848766) (lf 9445777888822361391136) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 87046201075363972919820312) (lf 136351925076026) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570745373) (lf 114361223086112) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8781623034677966864398) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 1071986465095663658) (lf 3195163) (lf 3195163))) (node (node (lf 26940786647049) (lf 9150539907251877609496) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 5903597689503081414664) (lf 1646665) (lf 1646665)) (node (lf 138554371817644) (lf 8781623037976501747732) (lf 138554371817644) (lf 138554371817644)) (node (lf 3277151) (lf 1044957173300133982) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 1071984268622545000) (lf 155655)) (node (lf 89464347826477860678582308) (lf 9371909843336049639448) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 48933166964745) (lf 7305550239107557474312) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897071) (lf 1062977065341222932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1278084) (lf 963877532842246168) (lf 1278084) (lf 1278084)) (node (lf 131403519221931) (lf 8412490009113151242280) (lf 131403519221931) (lf 131403519221931)) (node (lf 1777753) (lf 8191147077034557440008) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 6493992592248802672672) (lf 2089207) (lf 2089207))) (node (node (lf 84628054252200188107210772) (lf 138551552344176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564851) (lf 9371954901322555981888) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 7305631307199385174030) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841377) (lf 936842191987621924) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954589) (lf 126456722931776) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 135805525032992) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 8781695092272004923406) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178785) (lf 1044931877553012784) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 9445804944504986124382) (lf 2483101701)) (node (lf 101716705222793) (lf 6862945485923151052828) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044953874766045382) (lf 8191020976244990836744) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 70926084202545) (lf 90163980304410) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1543675923) (lf 1144021519011135528) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7896107275837910876200) (lf 1450033) (lf 1450033)) (node (lf 123709622509781) (lf 8781541966586139164680) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445854497302006923448) (lf 1062942981285560352) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822190145161576584) (lf 10201464856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120705081) (lf 9372063005305799114848) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450662432) (lf 1062939681542668302) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304359002361) (lf 7969885242734605287460) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11476967587) (lf 6641530511643681980440) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 98418102337584) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243881) (lf 8560009907512451268628) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309867) (lf 1062968271127117872) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 96218878664867) (lf 8264952078723155656732) (lf 96218878664867) (lf 96218878664867)) (node (lf 1522263958689046546) (lf 1071931485487054856) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2056419) (lf 114361020842010) (lf 2056419) (lf 2056419))) (node (node (lf 99516339658901) (lf 900827140743299136) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 7379481350381815316524) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265118743802991411352) (lf 1071986462813962248) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 14020102025499227619388) (lf 1044923081459990560) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1302559) (lf 95668786282536) (lf 1302559) (lf 1302559)) (node (lf 67624059232283) (lf 114361222889480) (lf 67624059232283) (lf 67624059232283)) (node (lf 17248821409) (lf 7969786151448175050766) (lf 17248821409) (lf 17248821409)) (node (lf 3227907) (lf 1153051257985826852) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608580) (lf 756688307798474776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197630113) (lf 114362498310214) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835915945) (lf 9445498659048394145812) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178813) (lf 15839395900) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740205152082650513412) (lf 13087752250) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11611234469) (lf 9297969747952281223198) (lf 11611234469) (lf 11611234469)) (node (lf 52232775721043) (lf 738665109706276872) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852433461) (lf 118761215164442) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893319) (lf 117660831318102) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 900815590502498350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980385949) (lf 720654007852548110) (lf 16980385949) (lf 16980385949)) (node (lf 115457138711701987074490430) (lf 1153035864554602528) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 999903581619609742) (lf 109962840309806) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 33539064438813) (lf 114361222987796) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132963) (lf 1062958373240619022) (lf 130307766132963) (lf 130307766132963)) (node (lf 3293455) (lf 1044949474168602666) (lf 3293455) (lf 3293455))) (node (node (lf 6912548903) (lf 9371783742546483036184) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 129757271711838) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 936857584076898324) (lf 16846282987) (lf 16846282987)) (node (lf 3211591) (lf 1071971073811923014) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 1153052360450244718) (lf 1106053)) (node (lf 89464347826477860678565896) (lf 9372080980121890029592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7047028745) (lf 8559928836122088685576) (lf 7047028745) (lf 7047028745)) (node (lf 1648386740367253550) (lf 765699900402040858) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 6862972514117985091624) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769431) (lf 891787497708158984) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621024345) (lf 7969732118148251156512) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 119307280507017) (lf 85772107743256) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564823) (lf 9298276011418640646208) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 8560009904213916385294) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808577) (lf 792723698397610020) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123708011454621) (lf 139650862661696) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341791) (lf 114360215560228) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 891794094777647124) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 7969885249331675054128) (lf 3178789) (lf 3178789)))) (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 8264898035527627112476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 9445399573259522048008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380161132323209264) (lf 999889283538255898) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 29138736029715) (lf 107214061568046) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672361) (lf 8412670153098246389800) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509721) (lf 129756331835400) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523833403) (lf 7305703374689027883040) (lf 8523833403) (lf 8523833403))) (node (node (lf 1270046982769180699) (lf 92369446043676) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12953526453) (lf 1117019159479058534) (lf 12953526453) (lf 12953526453)) (node (lf 15101321377) (lf 765690006005432334) (lf 15101321377) (lf 15101321377)) (node (lf 141304358969537) (lf 999913477492162596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8338730055520019054755) (lf 6641539518842936737816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738221944865) (lf 972875937614594096) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454227529) (lf 6493992585651732906004) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244337) (lf 1062971569662050352) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 837765199746654370) (lf 864776897878818844) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8043744303020015894674) (lf 6493974564656153624584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 129754183630874) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 1135014321366990912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564995961000) (lf 6862999537914772619308) (lf 105564995961000) (lf 105564995961000)) (node (lf 1827035) (lf 6051198666989325418510) (lf 1827035) (lf 1827035)) (node (lf 16980599021) (lf 936857584882204704) (lf 16980599021) (lf 16980599021))) (node (node (lf 52229017165839) (lf 109962437656616) (lf 52229017165839) (lf 52229017165839)) (node (lf 104466155454634) (lf 1112516660436992008) (lf 104466155454634) (lf 104466155454634)) (node (lf 141302345375905) (lf 8781442890692871716878) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 7969786166841337839658) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 6862963498122637312024) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231053472) (lf 1153030368271532102) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108474212521) (lf 7969786154746709934100) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309885) (lf 1044953867785797692) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110511187370119) (lf 14362894422) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577765) (lf 8265006123018195828766) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 1062939681140015112) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114357) (lf 130855843250202) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546503) (lf 1117015865977405536) (lf 10671546503) (lf 10671546503)) (node (lf 828761849185206420) (lf 9297996781644673400884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138553499271324) (lf 78069352316942) (lf 138553499271324) (lf 138553499271324)) (node (lf 141304358887647) (lf 8781623044573571514400) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342749213) (lf 102266661453876) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221977629) (lf 129754385776660) (lf 35738221977629) (lf 35738221977629)) (node (lf 134705812644005) (lf 1044949472289554446) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 8560262121186212380714) (lf 3227925) (lf 3227925))) (node (node (lf 11342766215) (lf 7896107267041817853976) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 129757942800488) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234498218) (lf 1044949472692207636) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342663) (lf 9445732873716808532038) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1062977069904625752) (lf 1204359)) (node (lf 128104984289447) (lf 7084261378811794538524) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 5903624711100845686792) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 114359946969114) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 148437157003279) (lf 1135014318951071772) (lf 148437157003279) (lf 148437157003279)) (node (lf 131403384938639) (lf 8412526037910170271784) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287332425) (lf 1044909887320457224) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643491687329514818043960) (lf 8781388857392947822624) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715631349897) (lf 95667712540696) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 9150611991234194735176) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479582) (lf 6272631653468280750094) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889590881) (lf 1062946280088928292) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1008911880453079196) (lf 126459138850916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575611) (lf 972875936809287716) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 6051252713483388846100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 972891880533196848) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 6641602571436743295004) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925339) (lf 792708304429334536) (lf 1925339) (lf 1925339)) (node (lf 1007715) (lf 891806189405683738) (lf 1007715) (lf 1007715))) (node (node (lf 46732801187861) (lf 107214464221236) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191848) (lf 1035920280788975656) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709622493337) (lf 8560262102494514708488) (lf 123709622493337) (lf 123709622493337)) (node (lf 16980598971) (lf 8560081971703559094304) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143888236565) (lf 92369580261406) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 1144052852273938544) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490641) (lf 8191120058735328051214) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224555201) (lf 1153035864823037988) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29140078370853) (lf 8412426949922274918424) (lf 29140078370853) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 1112519961656279088) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66528037642313) (lf 8560027921910960783380) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 1071986465498316848) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 8264898036627138740254) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852433429) (lf 7969714090555602108424) (lf 7852433429) (lf 7852433429)) (node (lf 8389599349) (lf 118753161871386) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957683957892) (lf 963886881576763476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417827) (lf 7084387488397454164012) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 7305577264003856629774) (lf 16846151899) (lf 16846151899)) (node (lf 16980549869) (lf 1062958374448578592) (lf 16980549869) (lf 16980549869))) (node (node (lf 105014166282383) (lf 95669054717996) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998078634) (lf 135803645837326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15772459235) (lf 972855590743670798) (lf 15772459235) (lf 15772459235)) (node (lf 3227913) (lf 114360618287146) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 9371720692151699734552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 127557308932200) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 8781442893991406600212) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440961) (lf 1153043558988234812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 756688309476966532) (lf 1597552) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 9371954882630858309662) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 8191120055436793167880) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 129756868313114) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 1117018065000661092) (lf 1253401) (lf 1253401)) (node (lf 466983) (lf 9298023803242437673012) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 1044913185855062030) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 8781650066171335786528) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (node (lf 33538661785629) (lf 16577593370) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099005867797004452) (lf 8191327224318187470862) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375385) (lf 8781650071668893925418) (lf 3375385) (lf 3375385))) (node (node (lf 15503581351) (lf 7896161310237346398232) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 135805659873390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590573) (lf 8191327227616722354196) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277145) (lf 129756869296216) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597603) (lf 3244399) (lf 1062977070307278942) (lf 1597603)) (node (lf 128104984289445) (lf 9371657643955939688476) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668971721) (lf 666607515668217864) (lf 128107668971721) (lf 128107668971721)) (node (lf 139654017630382) (lf 129753109757978) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11678113926) (lf 1026927928699289640) (lf 11678113926) (lf 11678113926)) (node (lf 8781442908838841073806) (lf 7379562412976084877352) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426865689) (lf 936857583271591944) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812360920) (lf 7305676353091263610912) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6789122479188201341064) (lf 109961363914776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825639449) (lf 9150593983432754987092) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329689) (lf 936838891976294414) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889394241) (lf 972867685371576356) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6644080675) (lf 17046683760) (lf 6644080675) (lf 6644080675)) (node (lf 12819325103) (lf 114360618770474) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 7305631310497920057364) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162411) (lf 1071971072335527984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3506553) (lf 1543577607) (lf 1543577607)) (node (lf 10994520702001000833058) (lf 6862972507520915324956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1712328) (lf 972852292208508936) (lf 1712328) (lf 1712328)) (node (lf 2007251) (lf 129753780928538) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 107214866874426) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333661736) (lf 1144006672785473576) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709622395033) (lf 1062971566977695752) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846250171) (lf 891800691847692320) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813397) (lf 109961766567966) (lf 10805813397) (lf 10805813397)) (node (lf 16711622825) (lf 1112477078017802248) (lf 16711622825) (lf 16711622825)) (node (lf 17248821465) (lf 9445498655749859262478) (lf 17248821465) (lf 17248821465)) (node (lf 1157564758855778496) (lf 8560289139485441769508) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88253503491431971867082756) (lf 7379454317788934766616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 16577593404) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835916005) (lf 936842190913880084) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408183) (lf 1153030364848504892) (lf 3408183) (lf 3408183)))) (node (node (node (lf 22541666164743) (lf 13087604776) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538124898341) (lf 9371720695450234617886) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564368533) (lf 8781370829800298774536) (lf 14564368533) (lf 14564368533)) (node (lf 8389566565) (lf 140746078781466) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838725143) (lf 1117009268907638868) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 9150485875051465343020) (lf 1466515) (lf 1466515)) (node (lf 14698586269) (lf 8559955861018387841038) (lf 14698586269) (lf 14698586269)) (node (lf 70927023726655) (lf 999913477223727136) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 122608365592719) (lf 138550008840236) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 806232304161914900) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1071934784022216718) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 7969885246033140170794) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 810731503327019032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6778691657) (lf 135805659644014) (lf 6778691657) (lf 6778691657)) (node (lf 15906726115) (lf 972858889278554132) (lf 15906726115) (lf 15906726115)) (node (lf 3195205) (lf 972891882009591878) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900812294652502150) (lf 878294296514854936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060943) (lf 6641602578033813061672) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571222) (lf 9445498652451324379144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040503) (lf 1153043558988234778) (lf 1040503) (lf 1040503))) (node (node (lf 31338296188949) (lf 1117019164512288870) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564857) (lf 9372062981116543303732) (lf 1564857) (lf 1564857)) (node (lf 1576312652513853470) (lf 6051252710184853962766) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 9408965512754617893054) (lf 1071986464424575008) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516225564) (lf 138550948364346) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 135803645984800) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029942616135) (lf 9445705821332718682126) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244315) (lf 1153051258388480042) (lf 3244315) (lf 3244315))) (node (node (lf 57727649128485) (lf 9298113859841822457880) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286983) (lf 6051171642093026263048) (lf 5973286983) (lf 5973286983)) (node (lf 1135037413930598572) (lf 9445705824631253565460) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293535) (lf 129757271949406) (lf 3293535) (lf 3293535)))))))
set_option maxRecDepth 524288 in
private def p27961 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11023dfc043231d078617d8639105e1efa0ecc1e10026076214bc055052e027a8cdc4d10ca546662128078845b08b418c5197a0ee1e0a3e1c2fb0fb61f0a3bec8450ef944be133912ea32b0cdc1e45193840a01aa8c8c3d70871463e082840700c940fe16d903ea31b133c276518b8d761bea149c2930631462619c916f023d0d4e16d83a106a5461e0828064a30b0d144bc518385b60d4a8c0c3451d4d12063458480a2ff1e340bc477b8ef602ec421876a90770ebc15d4815907620528bec52908be13b28bdc20520c545e673883451ed945de82587c6a2eb04e409e8d90a2e7039488b517181761db63aa8757908a1db2036c8330eae01ae036800100d545be18783c8a2db0afc8b5c75710661eba87ac68b21e91dbe419876ea2d3449c28a809d089212a40298480a2cf0f642f58438a2cb05e48b1c77b10861e1a8b0c69b0e75457e026809ea20b133c882515d809a00c403d515b887245662f385e50ca5455e1d7817ea2ab02a405c51538a8a10f28a8c0f701a1023601c82670119453e21c914d87b2194a8a4c5e92291452e2f48438a293099c84f5147834e075a3e4c8450f91451619c83c88f3f0e043cf88430f8d450e2a78440a283099c846513f8072069c13381d6a27b14dc22047cd90421f3289dc019013d1e36410878ca2731e7c42187aaa26f44a489ac00f013944ce2678516a263133c377852d0a2d44be14a85e9213d44b633986d8a257013404e42578bd2095a894c143010d449e34586870a35449634586870a25448e184864f0b2144863a687e28f0320843c0511f834e076a88ec69b0e81446e16f82dd00411ec640087b0a233178c21c511780f601e419e8122a22b05540ab8318a227079c8175111886e1452887c0ed08fd42c634383a321611bee34386faa21b1aac33f87050c121b8a885c2d9018e0ccc179434f85b60d3a884c09300ca1d7e3af88430ea5441e18182ff02d5441629784ee869f0e841a75103873a0f2a880c685097a27f2865c8330ead1a9e34286a6909f432c427505f8d0a417a87fc34120bd43f61cd83c8909b0c0c17f81608fb31f643ed884d0d8d2146428884ea1f7054c09650f9861e0f4287bc18f079d1e9e40087a704851f7e42287de93fb17444fe50f581e2112424050f386260582878c04907da024c877c7e910661d8a876c093000e04b2875c7d90fb621323dbc83b0f6d0ba605a82e88f8b21443e250e9874a0a6a873c1f10b254396187811ea1c7159c32950ad8d0a0cfc85650e18d0a173435050df883e10ea86ec6272015436e210843ca1b311d428a50d788b2194a86ac3a70c35434e06584ec8fe719f432d90450d2e1eee86587f28e9f1d3c3dd42e985a60ba2868c6870d621bda867c2d9065e19d417950cd9b4a054c6c550cb90a220d2106c32b0cfa08323cec82b0f390d5e16d86bd06ad43263eb8839907620e217ac2d905e942e616d90b8841b083434b90c78f3a20ac41e50c585b20cbc17950c38f6a20da860c3a902c1059e22f80d682c7058c1878166a17f38742008e14a17b1d3c3ec50bb8a7a13b285cc397069d42de342866b21660c04350482d8d0a19bc19a86a08ea31d444168638a16b428c3bb50b38aaa164a3dac8490f6942c635e86fa8f7b1d443de82fa9023214440850af8d6e0d5a856c6690d4120a64158828a15706240b043b78faa0eda145c687074e1bec37e864b05160c62854c41f087d429e16d86870d7a194a178c2d905e1429608a807c869b1ab416a834ca14721443f942a18d621be214fc29f061a0a82850c5e3213f069c128509d8176426e3f0877190421dc284cc44908c50bbe16c82eea12f28a454a83631531280616d86b706a915ee16d834e8aeb1a1450043d38d1207d42ad8590825315d431e857a824304a41818120879f0f4c17f83cea12b0cf4093831304692cce5848b330e122cd2849c731073a1bea092c127024a04fe09f9091806e021a1dfc3c5077e0c6240dc47507e91d363a6881aa11f09cc846c0390111422e18683ca941300dc0a28086940b0cec35343f787aa0fda4fec33f0d4d27e60748126847307c42ca423384660c0411c448993f227f45028489141142261a086a694030d0435249f993ee280424589f893ef123c24c89f6a10f19ac34f5085813a027c03d807901e20e9419e9040a0c71024831508390861e7a840c32f079941fe1368088a0fb052c83dc049012541e6013820300cd41de3a687a6a0eb177421c479790021e5a839c4d50ca541c62ee85faa0df411c12047a1908a1e82836c03d012941ae024906984fe0252833c095208f411c3d05065805e07f420190638086019a830c27b0481417e33486a2a0bb004c82dc26b0111416601781ff0ac6070a82bc22b00f5415603d8079067a08c2417c849105d1f9642187e4a0a70bec3d988510f7941460248094a0870ea43589042a09f210c3af504d82160c62825c8430ef541263be9047908a1d823c9c8330f2520164038804a08b111423650438d0e143439486faa0831a240f88318a07f0e8c35e8352a07b0ce40c68122a0771a1c30b8b1983ee165a55ccb19165e16c455c4b198b36168455d459f8b36167c58c503983e2164281ac4b1206940de2cd85530ac940d6074847e842f08a410b8318a06701641fd503186360d641dc502f8aa616020e7c1c9039e0082348c67d0d21) (q (ReplayFast.packedGroup 6 0x1d74901920105c608cc78e8f83192207f4902808f106200f41a583fd0806003c00980371f7620ac6ee80d90ec21d8c3c890cb00c602bc7ab85e304d6119e128825503da111e1cf82a286973f1c0a192011f061d74648803d24063c740fe9205010a09641358f5704f206741a587610ec61e443a290cb037e029403182e101ee02bc0678ddc8697050c3ae906d19210d2613c809485c73f1c0a1920123a2481c6aa91290116003c13580bf03c23eec410809f07ee055c2c38589053907868c78c910086100c90640bf9f8e050c045826b1eae04fc6ee82592252003c8c78c91240a480c78e8bb9177a0ff490788210832027c0a3815924163f0413b8fc31caa001c01f804108aa040c37f87730f061f8c05f83e305c619942b0844702660d241a581e0888f119c22346ff9f8e050c9018f1d033a1bfa907c3fd231e32447dd8043241b44dc905cfc70286480c78e808b04d63d5c0ce813f1bba09649008f8303fa48140a38e5501521d2c3a287470f2e1d543bf81bf00d202c40965207a31e32447e3814324023e0c9018f1d03fa47449028bbb177e00f441884031f7603643b087630f22432c20680631f8215048ee9207010a00dc6ee80af1eae48262f185fa815f067412d81bf015e1d1a903cbbf17763f1c0a191d11062463c64883fd24063c742018fbb081a3f042a091dd01b21d843d0825904d63d5c8578fc90b0e175a418cfc7028648047c1918f192200f49018f1d03fa4814418520384e600e404251d1a31e32447e3814324023e0c7e282052406103c4a74831a40e019c7dd8753209e20c48e8808504d63d5a901cfc7028648047c1918f19223f1410283fd2406481c6aa80570116423c04f825904d63c7413b8f57033a41643c790830481481e8c78c91240a00f406c875f00cd48167e381430046009c04282731e3903661ea8fc7028648047c1918f192200f488980d920ea3f22901d18f08554806138808a87f316241fc51ff8ede1dfa8fec66f066a1a8a418c013009241448e8809304ee09fc7ab8fc91caa20c412b43e988d20fa28fdc153012d47e62a384ee87d315fc1f451f78bc247d62ef8652a3e719e417a51f1835a15da8f7c1d703b615c417951ed8daa17f28f5c7b1057147a623483eaa15f067485740d381a606fa8f3d19b0ca6178421c51e5a166186a8f1d11323931d7c03140d9899e3f0c8ed8e5481a70b84008c0d90022034a423c5e304ca09422f8c5f108710f0e13b827923910556423828f052e055c0aa9115042e0f0c16751e190261f3c2b251df8bf2464636b86cf2336464432951dd8ad6159c8cd84ef09da1b3c86b51db82a6024a8ecd0770ee5475e00483eca3ab1b542fc46ffa0ee090235ec3a30d7a1bfa871c56b21c5474e2aa8590a3a309e482851cf80ae4736142809ea09b02740298318822f045c82647dd8fca1f728e5c1a704a947268508f56a38f0e7c8c151c589fe470e3fe87eaa3831f943a951bf87fa10341f984751f8146f601c826d010946ee377851286a71b041a951b981d603bc01051b7a09e024a8dac7810eca024a8d9c0a9025946c63b08092a0df41bc04c51af833a09028d6c64d0af146ae2c383f2a34b014401051338ea61f941f55113807a41a2857c281048142160548130a08b15fc1f650318c1a208c3f6502f84ee09424fbc28f013d212601e8092908f0a3c0504845903610347e0484380ae028a419c15321f6001c0494831828e054c81f8fc30a5e44ca415c58707ed085610a82270631208602b809c901b01441ea91a49017013484247f389161fca403c54921bd200634091128fef12844fb47f58d0240ba2c0c6810b0111b6341846c8d2b1a0c822467d8cfa1a5234cc67d0d311a4e33e86928d2f19f434b446f8d0611ba372c67f0dc91b9e33f86e68dc719fc371459f8b3a167a173c2d305cd0bae16982ea8fb70e1c81847d385b642ba3bcc7db0ef11ea63e987a88f0b1f4c3c247698fa61da23a2c8450e891e4642287908fe3201c3fa47e9905620323e8c849108d1f3e424880a872b20041ca47c190021f3a3bac8210fed038641980e08e8f20cc3a3474990661fa23a1c8430e8518e64188638888f1fc422343958fa20e5217dc7c105f503863ba80e0801b1d2400647458e8a00323a5c74b00191d1e3a3800c8e871d0c00650ff8d0a43fa891c54b21b527f634289fca21b0e4c88650e78d12439a887c44d221d0a8634382a0a1c30cfc87050b78b7e42da859c6892165424e3439092a1131a1484450878d0a421a502c685140908e6344823887f70f541fd43f387aa0fca819c3d520651bde34386f686ab0b6c1aa46ff8d0e1bfa37cc6870df10d4616d8350889f0f5c22746a58d0a1a92350c6850d411a7e342869e8dfb1a1c37e40ab85be02aa351c6850d450bce16c82f28b271a242c94b198d122c622cbc6890b2d163e344858ea0731a2481c45918d1216422cac6890b290fe61ea83f887eb0f541fa455d87b215720d7c2dd035d40d6345903488fb1a2c23e44858d16121223fc68b08fd120e34584828c8b191489150a184d242823fec8210ff946a63ef8754a34f1b7459a519b89a6466a8d2c035034e00828d1c2890631208e4008822a3431b74307519f8eaa1d84032809301ee051c0c9519d804a040c032518f82861d76018808681031f4c3ae407f80fe003c040482f8a86) (ReplayFast.packedGroup 6 0x133c28a523d886e17ea3cdd0370f9e1e6a914c69321920ee28fac52d2375479601b81450109036601280d8a37f116422e91f68237050c900410d8236043418c51b7a36e1d4a8d8c6010bf61acc8fa519985fe1f4a8bec1590139456e36a854709de44ce21b85f89f9319342f74fc784ee02827e2c0a923613f0e36a84ea9f8306740e14fbb8bba0a3c14b91e50bf53e0e15c80971eaf413c3d54ec18a5a13ba72ac14f012d37761ea915a9aab04d484840bf8bba187201fca09017e3b0401f8ddd026e3952648c03d00524422087c679021d2efe0048066977b04548cc4bbb8d6e460a5dcc407226529ce0fc82ca9433468c0aec15d0139215e26b85ed087100fe504803e8a0b133c0a2917c83571da4418410f83aa0bc2022c105245100fe0d5803f177e2eec0268031008a0ff403d80471f7610047e2807907fe3f040878219078744ac1d2915e84fb057c89541ab9aaa01141ed8fc704fa3f0c05f8ec1029e00fc01892371f0601141fe8ddd005a3954054812d0efe1e043b78765017647ec41880f704ee09fc13c83c30076012403e8fc91eae3eec41585dd04d609440d5921304a608c426982ff230509f672a803f1bba00b405f8ec10152052c096877f0f021dbc3b286ff01263f0402491b51f7503fe13f8096808b00fc0188ddd017e3b045dd8c911f7601144108147008e106c7e088451ca9011e02883f710160fd2022c0bf1d82355401f80311f8e48dc7c18c911f7601446ee802d17722ef472a80a9029604b4422877f20961e043be8fc10ede1e1c3b287f9083646d407f8093012e0fd47e18163008e011413f827d08ca28643e18fc909fe141442b92130a461b8c27086ab14e546d602883d50836206a78ec3210d25324601f80311bba39540548c911aaa022412c912b22be051c13b812d1f8e1e0c139826b20ee3c748d78f569923377472a80bf1d82052c02480a9236906ce3b0877d025900fe01f81b28747133c23a83a3087215641fd4845815200b492243a388ea49042c883fa807f395401f800f1922100c7dd83fd002a10347e0881b1f8602fc7608ddd01fa00b405492390efe1dbc1ed80ba836739540d9803f00723c7400780bf1d82377464880fd005a02a44228fc324721e0c3bf907721961dbc032806b017200241d148459bba02a40d991bf1f7600fc01c8f1d001e02fc7608c9101fa00b4422923d0eaa01ac1019242a48b1bfc91fc76b209604b28dfc0bf1d823774648802d0086036472a87550efa377405f8ec1247246fa020c041017548ee27784ed0ce61acc329403f807e3952020c00700c900fe0d9923b00ae32446ee80bf1d8202a402088451f8648e43c1877f209641dc865876f0f0e00fc1fe840f10563f12422c4cf24263f1a0a8c4cf08ea14a41fd86130a2501066ee80a9017e3b0464880fd005a21147e192390f061dfc825907721961dbc3c380bb07b600fe6ee802d017e3b0464880fd0176115c05c81b32476015c5dc8bbd00ca01ac004803f008248fc0a883a383fa06dc7c183a3013d21166ee80a9036648ec02b83d5192248f43aa924507fa2112922c1b3247637740548057017e3b0464880fd005a01ac91f92439f8a49047e086ff0ed6412c0968147104149061ea8419103548fe10182051e3a41fc7c1523d899e02fc7608ddd01fa00b43ab86ff01763f0422884750a52144c275851507520a8436a8fc6a4773eec91d91bfa37e3f0a91dc0bf1d8232442018ddd008600b406c87550efa395491cc0a9243146fe6488043080602fc7608ddd005a03643a987e507d611943aa877d0eae395426780bf1d82377401680a90dfe3f042948515028e04b20d9cc910366003c00a8d5524763eec72a8ddd017e3b04054814b245e21241fe840d0ec23f043be881b21f63f0a0d9d239247a3eec6488d551caa103c7e2840d1f820ff401e80bf1d82377407e802d0152052c42487610ec61d943ab877d0e8a432c3c680bb017243ec0cd806302f611441708fc303f206cc28e91bf08ea3c7426285bf03b948e66488d55017e3b0491c8ddca47b32446aa923b817e3b046ee8403247348bc72a523784e2022291ac263011148ce0218025081241148e080d8a463208c3b3522f804a00f406c8753209e48128b9d17300f148b60a58848a457483404b5229807a4842913c7490efd46c6024814b0e8a46c2912c06305c207e40eb52238b06477a910c52909d508b6078848284330864116411d823a043c18c514f899e14a427684ef08ba116436791f7229d468e04e91a3013d487e19982f282e705cc05d521d88b647da90dc1a704d2076a149c2910525468e1d291a2a2671efc021846922650eb617f816482a303f405c806b063a0b9c3d987b90f7a1e740a88207075a05e290cc14d0259485e29f84ea874709dc14282411ead0d5e1d18356a36b46d40965215a08e025a8c3c40d230d484e1ea9074a423053c2908831241f05ec906c78d0ec9482e3a9904f10611bfe22a86fea14b00cc85240ff81fe05e418d80b8a40f016c18c52058296024a8e8c0a9017520c60a780928dff040405d46658066117c08a80d08b131b5c23084f08abb06b42ae45618406418a171c10503c300f403240d981fa019205fcfc702864804901875d05c608cc06c8d55225202fc0f0808b001e3eec135882b1042027c0ab834b83da0a7206cc1431f8e))) (q (q (ReplayFast.packedGroup 6 0x3efc7ea9187108a00ec9b6c14701393efe94483fd08263efc06c5239826e48e2888c3d5099e14a423a84392222144c275815102be0a829b5c5e904a54da607e91d1826e47429b3c66d0d3d3efe0218fbea6cb018c00481c2a6c71e4c3d74a7384ee29ca2f3c61b0c3e0ea42f3850d0df54d862f18250a6bf07f401e802726bb4d6c0335279880649e29adc75326b3413c1a45357889211f20c5c18b00f14d5602689f6a6a7108c21f529f84fe4a7a9a8c04d2256457c03c818301dd4b2e200840b1f7e49d47ea418983124b2a3e9c249073e1f4a861d34921863c7290fce1302a63b12363c65f0d5a1b1a065c67b0196487a9a7c1e90c0e1fd29a6c3750d8d4d2e195869282d703c40b547c58a961102083c0dd020d0d363e2834ca4530c8c2dc865d0e4648a23a5c7970e951f6632b85b90d250eee193865706be1ab43ec83baa69319741735347865e4d1633a82f0a6871cd419d905ea40f19749035341874e1bf299fc39f06a14cf61cf861ca677420c12147d1843e0b42364c6c90fa220da90ad215215d1b9635786e49ce7053c7395339882a20aa99ac66f26694cde19a82f2a66b0cd43525333866a19bc17850c5833a06fa066c67b019a4312998c39f0af535de9988d0b029a35da998c15302963ba2997c3d507ae4b22940c8710041440e393905e82270cec397910281df0e9403c807b01de4a0408981ed06314cb603d80ef04314cae0fb82a2a1df41ac02490ef20894ca62109288a64f1da4401529f82a643ec824929ea11327f48448076a64b025c991cf57057520ee130883aa6430674830531b82064c6a98fc05700414c760ce8244a63710440355319a22609fc98a5317807244a2424c13b02960ebc07e8848a62b3d5c15c484982f2483442453138072021a943c3d5250d40c62bf827b20614c46054877d02614c3e09b91b282b3056489b530d86660bba97ed2fd01294c2e23a92d0a613014403d5307868a0912982c04920894c0e095817106fd4c0621a8020a5ff0a3c92d52e384c64b8a97ec7671046183a97dc01907a60fda2b0c0270ac140c681892dc904b18343d4c7a910494be620b92f780a20fda97ac0690edb1db405c52f3a38201a2978c00f01114bbe0188088a0c7010c204906323824112976c78320ee0912915c14b245605fa3e1c33105dd15c602b882a834b084c0d281d68ad315c42b48652871f0b541c787c2a5d7053c56e52e980ae162c1fb52e7806248d28e5c26923954b962ee9251231610e2971c2850112003c04f41aba4f601240d587eea38b101c0218469238a0faa944c531087949d6210803124b249d27e3d04b210604bc11f81471f8d024e3f2904f009249e4049846525114b8629e92df882610f296ec04307d94b6e295843ca5b3069c12744a7894e11fa96bc56d0c01445e03c83f501d2445a96ac53708753f0e267852d1f854b4e26791188d2b037c34a5207864219f21fcc05b07f102de02c9206816702dc0594a3785ca098451b52d1899e144a967c14b1cf52bce021840300c91a5e10390c70d2d292e292851f1de902de1d980b693d30e6c0b28303079902de1d88eb881673b241da8f888163292c05b80b3016126a67fb840d195d02c60588af2816f02dc4d449db87aa10e24d3c0fd05ca269a05bc9db016e27a2966c05707e94b2e19c83cca59303a424052c7808647a2962c7cf106d264622a8990a587092c21c50e5867243941e652c1a10608fa95fc14b02554af617289738ac625ca95dc35b12e1292e4d48a45016a292a95cc0a921f54ade00481bea56b054c42452b38a7a10f287fc143011528ee26090fe86ef14341d486fc86e7349c2b18d8486cf0dcc1bb836715d928e651c91b7146e0d6451d51b794720d741b18ad095bb00f48db806682cf0b6416f816695af161c30d829b00ae0fec1fb841908fd28e651c8acf06de2b5a56ccde308aa3f42569d2b315ba2b4c1ac8ad8a5674acc56b836515a14ace1af8371159d3f7e2018fdea5633fac2018cb8a55f32b42068ff481c7039c07180209067412c8278832a55b07fc17281c6a5571e4c3bf52a98ace466a953c58b07f54a960758020a5471b4c33b84f2a5430e941d08256a53f012404c529d8b1640ca94dc40f0802327a78ec65d1e394a6641c8826a52f10dc94ac6890d0e1862949c03d00cd4a4602c83f6a51f4a3c202840919514a3e7ef8411193d4a36054813b163d2c8e15d8f5720a12c7e8fd8b1da09243ea244c4890fee2c6e58d8491091a2c7a58dcb1d09362c8a3fbc49f0fee125458d528b8b8242ca944c1470a294a1e02b881aa50b00c403c528380920fb2077c0ef01ca01e2940c07900f645cc0f6811ca4ff00c491b527d8dba14023d3c7a70f0549ee234927980920faa93bc5e304a949d620b843ca4e7010c1f5527181fa04dc05480bb24df1dac827922ca4db100c654509383ee164235ac6b10a12424a359c6b30d6a10e2935c59d0fe949a614c81570141499e13d8242a4cb1074028882aa4c7050c27652618a8a110292fc397230549760c783cca4b7015c04f525980a20fd42578078a4af19d488552558bba17f2929c6b10df5494626784388fdb0d4c12b474d8b761d343f6524f8d6e09528d8c2832305113e22791b0a49b14fc7e1524b89ce022a83fc03920fd4926888851307521be2923c5dd0bf149163ce87b8a487) (ReplayFast.packedGroup 6 0x10c7f241518a0a37c40a880d90eaa12c479981fd1cda44be07e813701520f7497a44b18a0a37c48978f69007e04f42588e6c82a300ec02181511fc90f6e08083daa77b1b1423953bb8a7e13ba9ccc39d0df91afe35f8354a22305342804f539c9e27e47a94bbf8b1a0fea4fcc1390e4f0d149cc4511a21e035c068833313f10e8e267805707aa11d4294911107464b4492184eb06260c04393811f0a21034e8f2814504b2034a3b6cbbf037d077e01c8267034e11ac04681df004207e409a82e1014a1db403553b5868a04ba0a8c3d502a14ebe1d78238a75b09ec5de51e184b2479288fc47123753b0622f853f275a13b225cc6d309d512c61a2931088e7133c760446b8072099c88f42bb828a13c211cc27b04ba0aea0a8c15124a1084e2a991e10b01029e5ed8f9d1dc62f6401880a7008e106c10940a79dc6029c109c2131fed08860a68844842744ac7368147108a28246f841cf908a39b2053c03117b2013405381cf042610948ae80790eba4ef42394213a0163ccc7f28129200a07fc2b186250afe2ca411c8ab2839f457c14a93b4814f3b8c053900b039e3ffc0188089007e39b413393b11ed1073e9df803117b2013413e846b22be4ebc03b8213097e12c425c81f32775029e9df803117b23b8c026915f22560a5c14a83c31ed2084c11080a701d639b4044803f079215ec0e783af068a22f29e0c30f06260a729dfc425044a45723d3c7a702554ef613e815d04314eee01884cf0eba13ac289925705421ac40ee86d30ae645342ab8438a77307343e153b78ede02e29dac03104ea0222235c27d02ba029a109c077023a03e616c82dd0c82193c2b981dc81c30c340b240a78442084c18c404b814e012c07c846b01c14ece14a809ea6cb11a427f526d81ca0c62920c0eb2765455e0a68a509fbf066c0ee4bbd84ba0bb2528c13922ad0a6614c884284472f6c5ec8223276e202a516cfdf24da327a3e5c0b90ede1f2a405cfe5080632ba2b8c0fd24721e0c3bf879721964d92239c0f7026a01345de8ee31ffe3ccc6f88e6d005e02a491c877f0ede02e41eec2e5007d05fe1da852302fd0f6e09e81808447202c9db822300ae49044d4422387fa015c1fb83f50ae226a423b8473276a088c7998e6d1f3a32bc0fe8fff1dc626a401483dd07b61dec6f8814508be00fc09c8a51207228b23bdc0fd247204dc054877aa76b3ffc771900b1f3a3da4736803f2763097409c834524ce465c9cc44ff829a13fa9d5ccb1081a3fe2176c3af068a0aec99d87aa852714fc9d5422380ae0f541338039034e4ec401082930446075c17680aaa763099c0d393b4993b208464e925a9017202c9d853b787fa4eba9dac843049e4ece1d08164a7630ff49d7929ba5363f8c2018caca75f013401880efa25603bc8af480b87fa015c1fa83f7101640142078caea75b4eac369919aa75713bc279845d23354ea61d9817ea74f013402b842c859b0a34050839b05990576029815ca74b0f54215886aa74710dc2fe51a380aa468a9d0c6890d16015c1fd4227844e01fa952c5e304ca17ea288c50d0a221322820c68907f5089e92d828d10424d54026822b044e4a9403983f707ea19140789040a54b089c115925b051a0a2441083d526aa013488d8047269a0fec34483d32549129e22484a6a73f17e421b84eaa73b308c61e923919554e6e021938ea733053409753978a9210ea9cac255238e09429c9c4370bfd4d3e02a809e85e319e417851158c76191c2bb504da22a41329a6c68b01e20c623a1c7430ea54d262f18255147647c2598c57f0c461b7459852a5809a085403992a4a55b0394091525980564ab2405c031101545a64109168a453197c9a65215856648a28dbc28124290eee38c83ba86cf0d9c8db51878836496237fc02d0dfd430e0149186908b04dc42250578846415a190c32121851f6638a87d89fbf10347ef526d87fe49b2938c02524e11fde07b87f6a4bb0cbc92e4189873606228e5c59b269d1b961909348834b00d40d2439187221b92400c5a1100128ee2f191ca8bd71ccc51d455d8bd61572887c68b221d438633590e0a723412409949a59346263c38c89a4a71f1004822538d882a10fa29cc53908814e2e20b843ea7130e641515387844a01fa5dec03317794e0637d861c90370f5440d50d5a1aa18629a8c41722a540e62aa85c32071488629784eca14b106c8524fdb8ede1e2a006c77100193f5607e80b89f971e3c84182449f7f1dac82581309d9b133c9104e5f800e1e243ab80ba9bcb148423484fe9ac314ac2204c9d874a0a725e2c11d00f92f0e08c8426927f379449f8fbf193a3f2c2108fd50eba04d472f9381108a051c0a5912b1ac105ee080817a927f3efc64e918f007e3b347ed8e5f1f7e32740188bc517861d749a88d61029624fc96d8162a597152c2214fdb807e3efc64e935325963f6a88bc03100a2105c93a9116a70b09ac04253838f261e8a7dfcfbf27033b349308fcaa6ff158c4a8537d807a467a9bdc0c500414de626c8438a6ef11d420c91aaa6eb00f4418537380ae49029b8d1670ca54dbe21c914d87ae45327dfcfbf1bcb28246f2520b807a482c8c34fbf9f7e3f2c29e84411f953efe7df80fd015a05b402e8fd502423f5e22a89209f7f03f47e5802908a2397c0549271026e358405d876b0ee2412c3ac92391fae)) (q (ReplayFast.packedGroup 6 0x10c10192f32089207e1958206903b19d417a460d8c1a207440f87a10e92475c12044ff89fe48e2281c6dd0a3e11a42814afba32e4212401c2e515f513fe27f87858f0a200a956c07706024ab208ec11d00f10fa620283e8904b20948d75173805604f417280b8851b04ec1a2819d04be4bb4842422785ca07120e7c521039d060e5048182839f11a40a684ff02721fe43fd877d0e924f7c0964183830601340e7915f22560a3401892ef0582089a0e7c1cf24fe41fc7994997a32e04aa0e7c1cf030700c402692ef0eba457c89582c1030601da0e7c031009a265c0e7927f26aa402a0e7c031009a073c4cbd2ef22be44ac160828d044f01dc22080e50a5605920e7d3ed006249fc9aa81cf22be0a2414682270b2a06c40948fe5200a15fc2b18996844f01341ea93a1044e446c08e41cfa7da00c493f917327f6051c6f88ee3039e3fda9fdc031009a20842138089058201ea8b9c04d24b6028c2139172a7db00c4026822b00ee03dc8ae842525c600bc93f80891dc63da412c819d007e39b49f6834527f5211e1428846a7f7476412241d7806a075a9fcc77d0ff214029fbc7710f294fd622a856307c5089e20d822680ff4c3403f53f38bfa18042ef8576a6df1b3c36b85f526dd2fd65fa8bf706314fc61e3854703312e1e5c28b8706314fbe285847ea7db3fdc73682bb1be11b6636c863d0bdd4fae3268576a7d3166c94150a580a242929f3c03d01b1086e26790d88423086c1088318a177117c85d53e580a2105c1fa53e38a7a436a9f0d083235d4f7e00391e8a7bb040c22a89eca7b7052c60a405f837e001c02f80b8a7af0c049eb524fa49e4e529ecc6010bf641c416882cb0bbe4d0c58c85d4a55f14ac95753d785fe0a929eac791037d4c1e0ce9306a443133c0a09220a7a70534678523d886e13c28c6c52b2319113e91e844ea7a310741fa53cf82a649f29e6c39d0c394f2e9708f2883af0b6416e81d6a79341443039282a78f080c7e053c5887e110429e842ca787107c94443858d8a0e1212bc28704ad4efe04081e0a77b1ccc8fe53b7881e32ca9b9d3831f812f0e03b8bc300f51a5e195869699474dcc651840b08023282651d373196e0ffc6515373881e10342018fe8a613161c8d592910c32435423f86490df52d3e2c2855c969b2d3c5a6831888f702dc23d83faa21300f488452cb8d0e187a918d2312341029e088814108be029c80352af899e024a921c41f259548fe1f78488a3a306640728196a36719b425d8574a2fb108c22151658ec61d2493d5163883a4c222ecc5db0bb215542bc50d788ba435a077c04d01dd455e2a1843aa2ab14849b2407d844a00d420e880d018a01f28a8c345267544be80b85631e75011e20d8046a00f150422f84f2832b04442a0814109e606549a380109fcf401c2008fe69bbb07dc2ca4843890a131234ec84f0dc517b62f6825089971a7426540418082210c4d48041108600c41fe8bd91fee011c1ff8fe4993b4abc205840f195124c602b83f70f83496c0fb8c9c808339b402087c1001e45f401b80390062008c4218f9d1fee32bc7998df11ffe07f40818931028e20847f2804325e647a2498c0a90206115401f82e5027648fc0614891868a499a421c7c1001e4db402087c11cda00dc6f880391e66008c87f85410286096401f8461815204ec172812d08c21dfc07b93b68f8344a402047bf84ea43fa393c13b236514661a2893089631a2c343851888c304ec05481930332051c1d5812d0f061dfc3e0876f070a0304362845109e5116e39582a084470e641e540a7a68a0042020c223014e01047ce4151827203f417291548083010477140d387623b9a020c151195e034c02042ed829a0bb2020cfff1fee148408280411e6607f403587590f1a00fc8ab8e6c80833fdc0208df10a4200fc0a2808d1ed239b4224c1390e4e0f6e8b19156808300a47fb852108aa00fc08283af027a0f6c3c4878b0eae432c02040d3995e054406943a38efa486211cd061227208e2069cfff07463ccc2248df1006e07f4014845f028a39b40a6803f075e04e406987550eb21df43c6812d02f202948a840d380d6019c07b8009000e034c9559218889307f401480fd00d61d543ab8791007e0984172813d037e002c05c43a3874637c422f91e5028a0964133803f1cda3da41d7814d02720d14393878320961f043c3837f02f20b8407b8010874703f401f83af027a39b41c0c14d22ca48e2176c13902f1077e08280fd1bd506061a1813082a332bc771815103be39b40148ff7020a3ccc0fe806b0eaa1d5c15d8df10eb21e343ad87b1099e47940a28259007e0ebc09c82b502f2060413b81470a3a210c051924309da014c2248480857711548e841df995e05447368ff71dc6077c6f88bdb17b23b8c8f28145007e096413383af02723da41a282bb08b611841d1900b04f60bb499d86270f8e40349de83808747133c8ac8ddd24a210a444842bb828a133c27682bb0a5a28041e78a4883bf04140148455026e02a437f876b0ee2412c3f08759007e04c41f187bf233a0d142af8fe500763da41ea81de82a332bc0148ee30a0a37c407e8151201612c479981fd00d61d543ab8e6d1dc614146f880fd026e02a489780bb008611441d18fe4896314146f8803f1cda45047b4827b068a0974176933b0c4a1d4c80280d926e6) (ReplayFast.packedGroup 6 0x211448f8921192a243c0a384df89ca137c8b442e38052436c764904d1f123f4401f803d05c61d4c827917f106241a47de8c951fba0f541a484cf22963d628bfc7e5255e49ec64a50dba4c200fa826c03f22fe3f4496f8c99081a00a401f8105232635740f0875520fe282486d87df1e462b6482683e2a327464c7e88821028e28246f188451cb54b7e01f938b23273f448c98c9903063574948c031225228247648de31cb6498e0a58844a3273ef401f91932383358464a5197804e465a8ddc0fd1a49467e2679262a3273f447948a091bc5436e86d917fa4c23b2286dd38d1f7a41fc79180271ac232545dc90a91fa141362b18fd89f9b0a5c934904c9f77412491c4f458a964b7a79fd08f14e53c8601381fd00cd08a62b382289d8b27dc02b8fba992b325401f4e59a49e17fa50cc6251431378630c90d5231535661da893e992b32549308ec48fdb4ecc2f482950032006c21c87ed014132565048e591bc23c846ac814b192a21147e64c959e4235646f08e59192a4aca79cd17f0ec932561fe8421245e3252790cde11e424c747e64f219cb204dc05486ff0ee21d647908f31828e2112790d12b013a325401d90c2966f103c8c94b338c522622253c3f32522129a0c5d12b009a062a587cd65080235e24c6cb0f16662cdc4c64b0f8e161c4c3828b0e966f1c8c3878719166d3a4e185865108fd38c698a80949b6f09e44eb834882f714840bd4c6d8806036228cc519141236da28cc5191d263cc48dd8f3f18da0ff47189239026e02a43bf876f0dfe4acc79c4c6d98da38c2692c14f221131b68dd8f3f0a323a4c7989239029a1dfc42290cb1e7214f469290db18d9349679880d900864f2a28cc13f1b6e3c8428c8d249e53101c02192c723824672790cf31027e36dc0168f451e5201248dd8f3f231e454c0a1854518da0ff48cf877d1c62054c0548f2102593d16798813f1b6e46ec79f936f07fa105c2098c6d1e7200b40818f451a4a44240a98e309e8b04fc6db85199c62050c7a285191e4304ec790536fa2a63cc28e1c61503ee07126f2d1e9238637928fcc6d523f14d7636a93baa6ab0bc42fc4f09a3ca0514784533b8112004c9ca51bb9ac23cc2283c50708813c269b784ee8a33021c045800f1e4209ac98f8f090af61462593c04d01452c461a2933b0f8f1f1c1bf4b0783ea156c2c94a49898247f2521c33b0cd61ce43514a39863e02d4175436794720d9c5248a4306b62912524c36d06c22922582cb0716222c143898b2696231c443928b10960f1c8c390870b160d039e07280e701392636381898ca263100487750f5899e46ec87a9130a63f027c1d2809c889b1b5492a40ed889a03b4055531d8a7a1102988c953129a0ab44a35303873a4bb61cb86c2a553015c1fb5277828204448dfc45f0021411e82391aea34b07f47e4513984de087c2b681d89f9300f49ae4f57801241625cfc20303fe2d1216ec2dd05be0f5498f4b938bba4942567c345159d2e3e118807694e7060c020405f8012017a50cd06104f627d689c82b888a70b6c16c845293cb03f448949d79eae0ad23ccc03d06911b861d788688ad7178c2b5463992e225e41b2898c8ad70b7416d826b04a9089e0ce802b044d0e5601883948ab3049c067425785ba0b6c12b41d784de075a238c2dd05b6099493b41d7843a075a22bc0fd020a2daa229c2e5068a25ba1cac2dd05be0f548d242298ad6479a10bc6491f91081e078847e838b15642c841a38dba275a0d0c56b2551067e12f91ae801b28240064149843e15b49ec404b84be2562006d07f009641fc31c819f007e003483f92e3029204f47838f311c564e6c1a293110fcd067e83f81491d1906260ce819e801b41fc006804b829236ca006d07f001a100c31c400d807e04f42cc907f25c6180c31c80fd08e209c4044800f002a00347838b95172238ac0258a19068a133c18082ff0452421404e8439042e15ec168904b028e06242f086f91e6e0eac3c389e713ca1c440be400d827a00340e2404b81fa010c016813d054e3c1c5c98b8f1c563cbc0548345247205343bd87830efe115c22990cb0ede012c3a38069017206840d181f9063a081c16582d10f3209dc1d587510f7a1b841ca4639830605246344217859a0574267852d224a05245c88217077e0b42238d07f02923cca1f0c6dd13e90e3e294847124910d1e29f86d5273e46fc2fc42d78daa1802100c14d27f248e20fdc469258e1b740dac7eb0ffa13f20a4d2ed00864b8c0178a09007e05246d08ea1033a097c70b819f81520d143a387a32639052601f8a0925da4b8c98182710116022409a800f038a00346df825f068a4c743d2878126da04ba006c043080600bc07e82e502a202a40da876b0ee24bd4006904b0fca1f840fd820105ae06740cf9085261e49cc1f18b9f068e05241c78457088a18e20e2c043080600bc6c88e3901fa0b940ce825f14e61d6c3b98069018607e41f082cb038a09dc9f0878ea60700fc50492ed00864b8c0178df11ed203f40ce800d015239b2979c25f260d06d607e82e501524bd40da800ca5db4b8c0c18c55195e31cc138808b011200dc6118135007e30f412f82e501520d1498e87a30f4a1dbc3c087cd260645ca3a6c4030ac615fc101874d27350036006917294e706743cb9077037e29cc8d751d7804e080c83151978812)))) (q (q (q (ReplayFast.packedGroup 6 0xc341184acd884604a2564c6790af1264e1ce86fa92c7413c3b5484f87360e645934843886600822d9c6dd14bd0e4656683df15910c5618a91a2839721dc43182ab10bd0326155896281571264386839080df02ac4c980cb109e063492b910b018e16cc1e7863f0cde4c3481e80350a7e3b3490b843300de03240e5808880df01440378842909f28244274ab9868a34b2427d31326190e46348884f0721156e04e829a81930ccc0648021261a00d408f43d38ab60f4c20c8596818b0e6c0b240ab866603140554ab180b62efa4c9c993018e41fc98645b3866616ca276c43309d9264e8de90912619228e61e834518e51a5e0f286968d2b13ec34a45db8d0a1a1c39d45b58ada176a2d9c18d0b63031c08f45a58abe16d42d840ab85e618fc055459f8b3e16cc2d28b290b6e2caa2d2c5a90b4a2cb22d9cb171626168c58a459f8b3e264c2d785b3165d16d62da85ad114116c645189050b6223da2d3cab115722cb42d38b2a9c87207c32b90c70d213726234886e9a831adc92f4c8186561fca0f7d03507ee1212064c0c926f507ae0f781ea87f300fc1fc92611d59024e049875295b3080c2b180690e9746a41f144a3833a1d2c7e041198232014420d928487f300fc25183f925663e12251c3f91f0a0ff401f84211e1e32021fcc48707f2350456c803f1f16128c7c04ad987f235045048e4315b237221fcca091c86498c6e4417b829e484472f817a83570ffc0d5415b88ea206c86c815b07f145fe20192ae9f0f00a45dc4f0f805201746b08c9522fe3e047878bb91f0e42a47c2517f9ac232540148f8b1a82053c884810525c23e127c5ca0910424b847218dc9028e21147c24f4988be4882251ca091b9232047c2810308aa47046408403005211a479887e70fd61f7c3ba83e30946157c05985210a3e3ab449f814322b53c3e64080b31f163c3c1358f489e1f3e2c1398f0f22fe09642b18ab6a2ff1e5c3ad85609f1710248c0939b22fe17747c551818fde02042b0908f1e1d45fe27a939b25ba3e2c2be844d24aa18648b4d0d524a5443e2f18269034e43ae92785fc874714841d144cb8d3e421c33485f887f30fe405b810d099543060a780fea09b0a0497e4fbda162187a41fc28726d520160e68fbc820f125408341eb83d60082304c6590b5a1a4a293c83f100a149a1c9c6090e160e4c349884f0dcd411e35c86f6a06307b41514fb9807e02cc91b8037183e09c4045800f088202740c3814718a24c7472b8845187139ce2a38d778daa13ca02cc529099e11d440d90d925a20164860476d9042027402984828d9335dc70c8e7319e5197632e86c91e39071e01387ad0f5e1e44865876c8383009c0314005838e00140e04fb18d824e527d5c63b0bdd3e863d28781025d3e564fc878320ee4c1a6f2ce7b029e33e21d1c14d080a4d946f287f9000e0e8a7aac1bb00d13c661ea842c9bb316c46ec4ab7804e4f1a55ac0b32302387a559cf191df5169e2d38ab495632ac47aa8ab30b3a2ada7aac5b50b562ca2558c5b90b4616b45584f198ac63a5242ad21f1a09171e2e390e687e3181442a40f3a21e00841f880f309053af639b844090ab1b8c317882910a9394e0fa855b035d37660dd85189aa30f9c6534c8d861a0bfc117492184f20d2412d9046921f1894818446188c228246ec46ff905a1332230c6ff191a3e84230840d08063eac9708f948fbb1f741f144619f421bfc64684611aa200f40168e53015248bc75e81430a8a021c04580391e324df43a2819d1f7209ac7aa446188c23e8226fc93f017702a409d80ba88c3137c75e802d0a8a394c0a19129226e43fc01c814704b23c64230893e89bf3e840b686ff191a03f4056931d1f56048422a840d123e24847298137108a1dec487814709be3ec237fcfa1231e43ac37f8fb11d7a394c96d84211f5621140a3814b209943ae05690c9a6a2445a37fd0c90dfe1f948258f9527c63eac23483ff21b60fac6a880072256051c0968e52a1b70ffc93d46ff8dfe432609a875c8dff394c3b580a9231e3af437f93e31f5541368958d50a00f11747664fdd82962b727ecc815104d1b1e38e835f077243ac3634fbd86624d127c4c5c123a52bb61bc836915d93c8e1dc90c91e392bbe1ad837506da2bba72bcd61192a110428e882f127e282491b8ddf1cae003c91c814d13ee1df47e987f924f926364c68b1b83fa081428c498d992e07fc63342dd8db62632023c2dd008d065622f8194830b061487e477b804a1dea1ddc38707751fde3fb8b1a9d9314bc8cf4e5b84b64c8251cc667147135760a09006993309bc96b47d986561f62599c02525e90b8e21b923a816700fc1718fbd0826107c64c80b31f12060c9e2454b8d7210e2059c03f05c602cc8548fd88167357415382e3007e152c2a4893f079e02cc5994d5d888200fa64cc2e3007e35747de83fd083e10847ec8c990052436c7648f231f12081456e814b1cb53c8e6ae82e3007e3ef42108c9921b63b24014841f1fb20ff483f8f2304064bac64a8fd18a6211027dec03f087a0b8c29e803e9e63101c9634de3880a43ba171cfd1007e0b8c206840b19324d4c7ec42e3a1b63b247e88de305c632626f1d2911412396c6ae8de315b33cc489542e385c6282456c4f5982964422171cfd121b63b24082802900ba0b8c6ae8a091cb6378c090877b026e) (ReplayFast.packedGroup 6 0x387416690ef1c2124be4e08ce71c2e1a9470e82cd1c220f545438a89125e38845498c31082e4bdc9f292fb006203ca497c9c119ce29d42f986a51c3a0b347089071152e30c41028029007a4a4c3a9904f069224ba54bd38b1c2d2a2654483d517252a264e08ce71c2e1a9470e82cd1c2238845498c31082e0b3470886a51c3a27046738e21152630c413f8625150e386470b8a7525aa388c34792f715121a9c57382ff26552a264e08ce7059a3844710827f14ea17cc3528e1d162e2b7c574856315120a7a549c625040a4c62544c2691c192a1e9708e1694eb385c3528e1d081e102c85f8c3124ea3862308c27f0dba18424fad31f02c9270670b86a51c3a0b3470889c11c1e423c70681ff005e158c7e0878f210646bc13b915f24b64f124e0c5f3126b178c135905d1cb117ce3528e1f211e44542f98e0f126709ac2f1933a8be717cc6188e1f1c2e423c706802f126a0ff42af86a51c3a2adc3cb87e314120f8c6c58455263a38622f9ce1f1c2e24d4352842125de17cc709882f126524d621f8e169267386470e82cd1c22388c1e784cb0c521a3c1d88b08925f09ac707458d80b616341fb48258afe09ec41248db84ee22b613593608c1b09ec30646a58d4a2206706908f1c3d1a9670b88811c2e4d4c6188e17115a42a470c8043059a38440fe80270d4a010c3a987e523d2358470d48ad915a100c61848ada6a6385a455c9f51cb522a613592ee91034e3470a47bb807a4a4c3af90688d4b01a40818a091b15129e21d8587094d048e0718122859b385c70f844120fe383493f8a0904e2022c29e82cd03ae384c12f8e0e859b362c6188e190242040c22a84e513a50b2e1018e9484df10c4966414984de0522108c09f00a60b2c16682108d4324bc49a82b312651a56169838b20a612ea245c65b09161a543dd867c8cc70cec3504651874a49b225dc66306e20b9a1a0c66d068212ec35146458e560f2a2fdc341165d11c6337933688af1cd41e542a58fd21ee2145c66d096a1a8a084c0dd088a02d423790b5021108f682390d10bf907ee018822b22c5075e2f1826b249617f207cc037270901ce28f81fa80e301c4930823c80e3075c145830b00e203e417e8127047a0e541838a0920fe2dac5af8b6f16c201cc238827116c635845ae8b6502ca2db40a6825f13590a2e0388a091671075e185807101f20bf4093823d072a1904184865105b202b423181d716a22d2c59e827108aa040483f89d313ba2d040db81bd138227ec11a85cf087d075e185807101f20bf409383950c821944056846303ae040c7eb41d797c211c483f827117462e5c5bc81d7178108f60388b4701f22f442068bd9072a190417e865106160b641388125211e48dc5c8803716ce118c08193dd08aa10c44e989dd037a06dc4fd85cf138105a620192dc81f305a45ec839505b203e489c8b9108e22e741389237006e2d9c5ba803f03af0b6c16c825f05ca2b3a07cc16917b2423c0b48bd917ae075c1ca827108e22e7407c80710c9e1904184830705fa0b6c5c88577046a080c2b19071153a17ec152823d1525075e1ca827100e2193c320830905fa423c7628577046a4fcc32285a705a21cd43504169a15210fc2098071278903e60388b4721520e54327864101f241fc2bb40f985fa0c24038839501f241fc11a40f985fa0c241858071060e2d345a3864f06124b842c98441087e12f42d3407388ae040c5af407183ae0e5497381690c064d4c322864f0c8203e42bb839500e201cc2cf828a80e7190417e86a1272e1a92038c30b0ca205a430193530c8a4be4210848114ea01d40398071060e0c241ca8183054a193c32080f90aee49fc504911b08c622045d2828116a62d641b9845511b5220632786410aee22ac45688a9110212348974a7582d2180c9a986450c9e190407c8577072a0bf421f84210d4a169c145d27f17dd05a61ca8e5f1ac205a40ebce5f072903e69a980f882d349840b4839503ae49fc5e641d782d22cb4028841707ea4f8c74940f9872a075c10e80f882d30c2c1ca830706120bf40b4927f170d05a61ca816924fe2f9a0b4c39502d24f8c72f4169950e0c2c1ca8183060e05a453a828b1cbd29d61ca8309060e0bf4185927f17e90a2e21f8395029e194418583e5090a193c18482fd0846164c53a85dd0c32186c417828a94eb0e5432786410ae62efc5f08bef0ac611a453a4a87872a060c93f8b5a83f7101c0fd47f78dba0802229cb6708a62dd229bc5a310ed0e561ca8b8d211e2ed21cac537072a06c4327864106120bf45d59353087e2ecc11885930aee108435285a68a6f2eac21f8a8717662d1432082fd082a107c5d48baf0fee1a8c220854f0a6e2dec7c38bb08fef0c2c3288a871766105420f848117520ff45a280270fee2d145d785450a562dec5dc8bb08fef2d140218baf0c8219446b08bb11e621fbc04087f71412118a3fbc7f700c92a1e0d8864f0c8216642bb8563173e0c240d882fd045e0c1c16d82d9153a2a5c5da8bab150e2e6c2f185f9174e0d645508ebd07952a1e5cf830903620bf411782db153a2e9c1a28b708bf72a2c18485fb150e17740e2859b15113ab627384409cbf49fc5ec4bbfa0fe2e62597c4c10d452cb61ca8bc6965709fc7184b29809238c207cc03501f125fe82883b1264525de4bb835912fd2c56361914c9627)) (q (ReplayFast.packedGroup 6 0x1984191868103ce239c45f844501ba123416a838706be1ef417d87b30fe20ba423788b707ce2ed441640db819e23cc0cf80db17de0edc384819f0e3a10d41ea83770e321a5485b861a8e332e1c2e285e68d2b2f9c468468391aa23ec1ef88e281b7067c38f80cf01b50ede272871881b723cc0cf871d07b20f5c4498709115e2274272889507122374473868301be1a5447a90e10cd622842fd90a706460794154888b117e05c416a835f01b60eda34ac19f0e3a0f7c4689101097a22848fe832303ca22dc0dd8694819f067c1d58bb1121604d400a801d019e0d0406b8a4917dd033e09a819f002a007406780d123fa12d438f4bef8e3e067a5f3c8f507be23725c3c4bd170e3c625d8c135033e0eac485843307ae13bc278866d096a118a38fc71f120e1c94478471f8e3a1c7c47648f39762067a44ac3d707aa23ca38cc19f086600541eb801d09de225c2788719112a12d41a091fd0cda2f360678462978710d4461c39927992306460871511852f0622084bd087d2eae28d88748b4b16945d54b8d97862e325dfc3990539083e19d84350866044c97683ca8413083c17b8208976b242c2e588d09767007c00a856d03b90a861d482a097631c6443c48ff8602422a479c4ad0a1211f22d6c8ff0b5a23ca2d0c59b0b4222825d7c6870d62453225dc31b09752ea638188788a37146c42f4b9b8cd615da261c4c300ed243621a843306764c0c1e6490b9736241c4828719119522d645a88768e2f1c5c47788f10e2a23b238bc717120e1c8448547178e361c5c48247098e121c4c38e890c8e132424384890697471c4c43e4b9b9736233c38a88cc97371c8c38e890a916b21e438a887a910b439c43a45ab890e0f5c1ea88790942123c42c92c910dd146e2d58878895f10cc28b851b095e4cba441d04f0fca4f22370c1f10b2d0b1e43a860510f9067e0cf900d033e2e6c7738015246e1b845d48460833f2e6c163819f10d21b8600a9237079d067e16386e11736006c1ea86d104b209c4135827308c224fc1d78edb18c222d474c8eab0052100c0fe82e5033a46940df8d150f1e027c8418277033d21fe08785f8858f22143708b9b002a3c046648baf1e8e2e8c50488830112382c434902b01fa0b1c872820310fd2e8e5cd888517452ebe5cd888520fe2e8e1e78868913f432c86148859736227c83f8884913f220c44f4885927e11841d78f0091071b8450490a91e8e24fc5cd81211e02382c664901b01fa0b9422a8883110a22f633d82f48dc31b8449f489f825240ac5d188728dc32e6c5d78461079e1b8497788bd04e64d4c5cd8baf08c20f6474c88b51dfa0b9444f85770cf2219245ecb9b1e022e6c5d783cf0dc21182459c8b306ca22f245aca091b59227e05681ff0ac622d49dc889e975f4bbc3ae80150036282483f923720ae04a45d893b920562ebc7054bb18036005482b8077018e40ac7058129175f22d47a34bab91ea227c2dc88f6916b0b942b188b497531b8449f4ba790ca0d644334ba590d221ec1b888649747158c7a34b9f8b32109c4354b9b802a44a25cbc3d5171b4a6c9d248df840a1eea46cc8d911ae237a5c3c0150036422246bc3d707aa128424788852592235a5bdc30321f12de602893d0834b0c0417981a496e301249c74b6f83ee42cc30c46638e6a198a378c30d0de216425b6cf31080e4efc3f74b658bc617e2328c33d0ca12d8e1d582b326210e2e7d38d7b030632e2194c39b0732028206dc0db07161ef2105c3290416491451c42e78cae1c5c33e42a585ce0a9481b4b618e3a0acc1dc4b5d81e24fba1d0c3a1177506360c6914496b70cdc16383c8837b16b40de83208f730cbc1e447798c0e472c7ec862e8eef09241a746358f721fa42b2446d899e13ba083c32d0e1a037408384950eee1de4851884108da18d433e40b7816e0fea5acc32f07952d4e42690fc83ef18640fb861c96a3215c9b84b4d960e164c1ec80209697177430c40698086040c03442398762097411c4b45805e4dcc72d4b41805e143a59cc0a9253d2a2e58490748b6310cc2d8465183da1942415c1ff151516262c4923c8a2320ac8d5800f0a212cbe20d858b25ed2c5e8fc81a122b516c658485f887e71a2c34483f282b71504267815a86670ccc2d84b0989a208a2368c01501111b2e36586d122990d4e6469194814709ac2f1829526c2094c00c801f01460d4c88c4ae98cea0bca56fc1fd004e1eea567c75f22252ade359912c952f148c9e7450f8ac63f02103c50f040d2a260f282ab103d1fd60f4860b0fe9031e063930c83df03a40f74a878bba132a3bdc77b1d12046c059477b9c4e28246d8877b18ce49fc059477b8ef62a1c68d477b807e49847448d61192a389c5048db103063ee43bd8455263a29d2543c137245e02a449783fd192a4b6c01f4a75807e02cc6b08271141249fc53a9237001e09c40458441013a061c72b8ec294eb32546498ddf1aae43fc761812101fa053c0b189109383054c9c892b4925f2c7495a488184b202cc130908d1d2906ce95a8153015206ca3a5c77d025d17ce98f829c8b1310dc2c4921c859b0b3470885f31c26098444046a588aa1d2c98d45f39c3e17cc1668e111382339c53a86a51c4241c41358273125e383c706935f186124be70b85f30d4a38842ee85f91d5a1d72352c9c119ce24bc70a8a750d4a) (ReplayFast.packedGroup 6 0x3743758653077a14ec2998eaf04323acc1ff886a877b034421987410cda13aa06ec86310d221dc156838901a206dc21a80dd22860ef43a080fb0c3621d4213c6071f3d0ef6068870107ae0f542a6872d08fa21e44378657064e0ef43eb88390cfa1a4c2498b9e81bb06dc1ea8eaf1d6a109c220843f096a03746e48eb2884f06dc7584219a27a1a1c00d801d07aa109c2148491043201d4286850901e912661408f4c892b17242c9449187aa11043a085d1084d11ee24c847b093e126c477447b890e222423d888c891f123c24888e5094223a2247c889111a123c443448188660f5c1ea847d090203c428b448587ae0f5407884848923125424888ee898307b404f43e78db610d400a801b07aa21d44358b9700f213041f386510c42218c3058fe687cf21d436d83d700360f5442e84af03de21bc1f384fb1fc113061ea868b0d0a21bc43c83e70b522f2a255c015031a021a1f8c3d507e105de00f8015003600740bb43f180ea10aa0bbc869250205dc42c434d90f2219c1938693070e0d7c1a68834878b07b464682a28457033c380887b10ea21e443988690cae0c9c2a98693258a1592106c43507b212ac33581d10bfa15ca0f1c3d5098210b20dbc1e3036e0a9c43d80d1045608340f3869b090e1c042cc88790cae1a4441e88290c6221da161c59910ee034438083d907aa174c2cb821d8c0618b2106c59901a221dc38082a7087e173c2e885c910e621e443a87790c62218c41382c5107221a4193860883c721ec06883d503c614b45cb41e387aa0f640db90e710ea21dc10e81e30b46166c43c84ab10e5078e0db83d507b2439c00a81e3058202220f1c87510ee10d400a88630c36181c91b9028836f0a9c42f887b036e078c104c87910ee1f6441e88290b7217ea0f1c0d10e020a9c0f1859910ee07940f38441087e1ce439685c510d221f41f8887483cf0f542148a2d10d507962cc885f002a006c02e807b0b96171443988750cbe07940dd886503624cca0f2c79b0411078e00a801b07aa078c5cb842700f5078e99a886510be007c00a801b07aa21dc21f842d00ee15d4335887303ba37620dbc635036e078c43c41b9802a006c0dc41b790f618d40db848701a2217c153868d0cae21dc3a0873d0b7215243308b9700ba08320dbc48710be078c43c81b70b7221da0f1c01500362f045cb81b9898601ea0dbc0d1078a1c0442f82a70cae4d2c41a883d10a21e740db82c310ee218c0f2910d041a21f402e873108822e5a0dbc85f003e00541ea8861036e146440f81db03c6079c8598874836f06c40db81b910ca0bc4439466187b20f540f281e710c640ec43a463590f6034434d885f10ee21e43ec883d1052166415385fb81a21c04318457987b2195432f86570af223da2e3c89b06ca22622d0c37106be22c22b8c323070e0d7c5b043f18d560e341f8452d888210fc2a4842c898310ac25ac549088112ae1ec8b9a868313441a0431f886e49220c5c30b063d03be0c580ee82130e740844499890e236223dc49911ad11be0148af288b7097444844578b722a22225c39d0c89111619a845685230a449a7443d8812243a1e9c1831f71062e0c5843c876f0dd457642bb82020aea0fac1f507a5086e294821a871f29d47c243818cd2198a103c44b040d0dde1ce845a81a31b1406840af804a15c202fc793015d0006000805e8313097c0c443418c920e3a18fc30308f50c7629690f485f700947ea42d3881a4f7203ec05100f905460138150857700b415d42a5826e0e02145c26124b103ee1ec83d50b8d03460cf88b505a6036c067833b0d0a0a2c07d83d907aa24341e68307061a0e741cb8bc3229a034445d88c50b2e195433583650d06440448488a7120623ec45d831d03760a92175c87310d60f7c43642e982a60b32145c0cf051610cc16980db031e13c216ac0fb10f90b4e0cf801f002a006c00e88770e364a02067c0cf10d10a2e43c819f0e2a21da0f4c1e910c5082e124857a81f703ec43d8ba9033d042621a843306220e5c58a40fb8db6067c00f801505160b5406d820b01a20b4c45c866702122814521859911f20f7c07d88d282130f5424384ad097a130447588d3111e0f7c18f88f921c242dc45281091201034606d82d901a10b4e0cf870505aa036c10583d5116e0b4c24384ad097a130447388d111162f9c18f90e1216e228447e810980c20f9c08442d3833e0b5406d820b0cc21c14145801f002a2814521859917ce234407dd1010b8a077407d420b91c21c1446e40fb8db610d430c819f01f623e448388b9114a240418e81bb0c0a200479e881308aa1ed417540fb8db610d430c867f0e0a1aac45b88f5114223f416981bb0aa6079c07d932f11ce11143a888090ac903ee45b831d05a6114433f8015003a035444580b51472082c6dd8db50f661b7c07d87bc85ab0b54382870711d90b56483871111e1034634284350866005400e8a490cde4534361839724ba0344238428b819e067c4678705119503761eb83d50a1212ac23e40cf819e21ea06dc01507ae00741a0866d051612d427283351799033e0cf871f01b6033c47983b701ba067c38e83d907aa1c2446e88f517ce40ec33088d111fa440425e85a10aa622848fe88b7037618d425d40dd833e1c741d583d907ae0f54870866b216e17ec38488dd1142222c47e8895214e))) (q (q (ReplayFast.packedGroup 6 0x19e433785970baa078a066c0d1036e1b4406682d5073a2d62066c3c101a20cbc087807501a2042c19780dd036e005404384ab027e03340c782ef08e20bcc07d81b10b4a11ec32a88630d2e21e2085c0d1065e01d40db822307320f2408591430e020374068807507b20f5442f887b172e079c2cc84870d36153439d88790cc240ec72185d503620bc2085c015003601dc085806e81f701d442f40dd80ea217c43d80d100ea03d419781b7086a10cc43b81cb055e0e6443087b9021e17e410580b310ce0dac42d80cd031e13aa068c07510be037443c81cd10f62194089859901a21c040ee8877055e21840e5821301a21c0407d887d0d5619720eec1cd00ea217c43b82af10c203d40e5839910ca21ec0db843500360d9443380fb04921ddc04e855b03ee0a7a0e6c0dd030b01d442f820910f5044e06e80750226169400f801503ba073428c411390f60344089807501ea005400d818500ee0ce40f681b707920e640e541ed802a006c1ea91431719044e06e81b707f207b40cf80d105aa044c48388b9112e0d8c81f88c083db06dc1fc81e303da21ec432837b10b5083625f874083db06dc1fc80dd00ea0f641ea81ed1756164c186818d174907b60db83f907aa2e940c6830d17863ed4859818d073a0f9a0f1c075002a006c03b818583c610fc5cb4113833e033c87b871681bb061406e8075041a06dc07a811305aa1ce422083f1172d037603a8185041a19ac34281b707b20f5c1ca865301ba44542b981b103d903760db81850cd61a141ec83d7072a194c1078075041a172c34d80dc841f083c067420d8cd6005400d807b00ee06e42e5857483db06140f6843f1782172c78c41ed972e01d40db8bb31e2106160c28075003e00540ee84350bf206dc78b81cd80ea06ea0c2c075003e00540ee81b701ea0cec08982d50e72021c0c281cd0377217c43281bb10e5073621a85f90866145c00d801f002a00747a0887d2502047627c885c822f10d400a801b003a0f540fb8b4d0c3103d642f8877056621a206ec43f03cd031e1ec8ac880eb10d403a85f90bfa031c198810e818f037421a80750bfa21ec06881cd0bf2083439e80fb018e03d207dc24906ad03d61de803e80eb03ec06e81ed036e03d403a823081eb02cc0e6887b01a2037400a833f06621cf406383570492022203ac0b3077a2f640e680fb10f603740db80150da209d40438249045601d499980c78b4222ca03ac01b013a03740f681b701f608bc43d80d1039a0b0c00a873d074e0c6481886ef00ea109408e4075803a0f5c00d83d508fa03d403a80c7022e171c36485a11192233424988c6845706dc06e81ed077a03ec368822f0b322f6443d80d1039a0b0c00a801b074a4cb42e8857901a21c0413a823b04920d3443441cd81ba06dc0e642138cba1ab443341cd866e0e6400a9129079103ee43d80d10e020f641ea81b101f608340e881d310ee21e4430886506f20c842cc85a3110903ee1de887b01a2037421a83d907aa17e45ec822b0426073407d903b0e790b0e34286870e7907360d880d10e020f641eb887710b221a44398875064a197c81b880f0f9e1fa43a78837109612ec304886510f219bc0e686850ca621843549228842710d42fc83bd01ba07b40db821300824e22109c0dd07320cdc0d883bd10f603440f681b707b20f5443982130b2603ec81d82250e76079c2a683c884570ef421a85f9036221ec06880dd03da06dc1ec801b07aa08ac248809d271221cc109859301f640ec16182250e76079c25b82ea8427197c43b860301a210d400f80150036007430c88750e5e1cc42cd903710f24a0410987cf0b560bdc41b82e689232f6421a86510d121a1c94a8bf707cf0b1c43b422b877a21ec068822b07ce08941f8c69b03cd0f9e1de83f1086a17e45ec80dd045603ec24883a707ce21f2248c22b236603740db801b077a10d42fc8bd90d0a194404e80fb10f6034421990310c321cb4275422b877a21ec06880dd07b20f5439e903b045616641f8859e845721ec068873d07b203741ea903b036208aa213c427120a109c47e859d11e9109e2d6859b0b4623da1dec87b105e0342161c3d907aa125210cc6af03231a7478e40dd886a037430e816f036e21ec43e886310ee21d40688705221a214c40a8839239621cc106873d0e7621e432b85a30d263c74196886510b20b6433c819102121ee2106c5cd0419037606e839d019e1bcc161872d10f6086443442c38d0e037418383d907ae0e7406786ed0ca60ef443d40dd90f6034406e87310e5e0b0a1c4c38904fe09ec699438989323512161c01b003e005400e886310ee4a0443c85ab0712195c43b80d10e0210d41ec83d50c06186c0f885930b320b0a1c4c65701a21c040b788750c0e168c161c691107a20a4315416f87b20f5437040dd90f603440db843510d2218c43b82ad01ba05bc10c80fb0e5a186c43a8441084d08664318877055a0e240688701086a0f641ea88790cae0c9c10c861b03e2164c2cc85c90b861a4c94c82c284330c9c32b80d10e021af4433835f0d8e0ee443987d7207220e443a85a30d2505be0db886910ee0ab41ca80d10d0e0f641eb84f50dd6194c1de872d0a1a1424299887910ba21bc10c832702de037c435885b09ca16dc3f9886c81bb06dc431886910ee0ab41ca887b01a21a1c1ec83d707aa) (ReplayFast.packedGroup 6 0x9ec0fe825b115503560ed81d9035219ec32940d183e2170c85940c3802a446205ec3b302722932001c0c3000602f2067c33103a60bc2065c0152316152c37d40c784a2427c8f840b58dd6438a055c30322dd01d677680fd1bf501be6d18d930272377a00fc2fd00e20a9c1e4401da6be3d9200dc33716b607445894015803e067c00d807500de005400e80c710d221dc43280ab0e46410c43c885d01b619a42f5886d175e216406a82fd060e02d40b8910324a614d45af40c780de0b6433a8baf0157007c0cf807510d22e8c43b401f803601d4037843507b20f5c38087330e52033c00f857d0c3202ac19380d105b219d406e80f510ee21f4163838d01be0ee407d86cb0ca61aa435b86e310ce214c1ad883910c2032c06340fb860a2edc5f99345043e1f440ea85d481eb15f41ec85990a36109c0e9857681bf1f5442887d71072033c1c680ab064e007c037801b0e021a4c319865b0dc6181408740dd81a2033c037807501bd034600d806f0e5221f4055801f0afa033c00d806f0e521c041c680d101ba03ec357887710ca0b1c2d1819081a302ac00f870101a2219407a8853107214dc78e40f5819e0e340558327003e15f400d806f0e521c0443b82c710ce168c3718f1d1e4618dc41a836d102221842c087d303d10346067838d0156007c2be801b00de1ccc3808865064e0f641ac87db1e461f5c2cc84270f6e19c42bb81b10dc902ae00d806f0e6621e200fc01b00de1ccc43c88770156007c43a868901a203d4067801b00de1ca438083d907ae21f4432885f071a3c7490a883d06da2e9c3ce886105b61adc3e9865310c619c40dd845681eb034407a80cf003601bc3948701086a05bc2e1861d020e2194439886106da06f2083c0cf00de1f4c1608ba707f103d6067801b00de1ca4380807501ea03740b780fb10fa219430183870431037e07a880501b9034603786890cea0f641eb82d90215007e00d806f0e52007a055c01b00de1ca42cc801f81a221d200dc07510d201bc00f80150036007494080ab033e1b5403780df09d221b41ec83d7033e1b4c366810710ca0c6c059835910ce0b6c1d090a70ca6217443e868b0d0a21bc245887881bf01bc42d80df033e1b54083886506de02ca083c06f0d9a1b4c03a83d907ae0b64329868b060a1a14574810702ee123c08484e908be06645c141098d0a1a2c24784ed099205045c141078866495c86940c7818e21ca07dc06f10ce21dc3e982ad10c503a672383451e99037e055887081bb21841588876819f01d443440cb8cb2167434940ab80ea21a4392887680eb0374055806f003e005400d801d10da033c0b680df0196433c197844b10b202b443e80e9088a0f2c43c87010e6e0cb443b928100ea16ac083886f090212a443585b70a4e1a62074c06f01be02ac43680cb019e03ec1cd84e30325037e03780ab10da03ec42d8015086a0f6400f801b003a2194271928101be03a41888307072e464443383630165037e00f801d002a006c03780ab10da033c271928110ca05b4380872b0e6a21f42d580750a4e037a074c06f015621b433980dd033e0f2c17e833b175e21e4386887c819f01bc055886d0ce603741ec83d7079e1b34074865305fa033a074c30506220f2206ec015015601bc21a843307b2007c1eb801b003a0a9c074872b0e6e01c4436928110fa21dc33980750d9a194c3449295224a0372074c1090226067c074887082130a9c038806f021219cc5d7887c822702ac03784e310d9043e27188dc82171b343294109815621b207dc06f015613a443640df80de067c903873510f103461ec83d5022e163a055c06f07b2007c00a83d700360074055819f01f61a1c358839d01a24a0443b81090e42194c334887881a301bc07d904310ba1ad443780df073a02ac92984f50d621a1c06881f907b20f5c08486530ce219a42d28c8110f1042617e8071054e0f2a07dc0ab033e03440fc845100de10d41ea887d01f621c443b870b10f24d0c1c085eb037212f4256885905d621ac43780610b7e186443a82c71aa103ee0cf80e98e2221da055c0d100de007c00a801b003a1cac39b873510ee21f494088790b720cac32d8075072602ac43188670fa6022206ec2c717d101d603a811c81a3114403783d9003e005400d801d10be03441bb816f10fa21d443b82c701ba1c0439b873508824a0443c85ab0cb6168c3488835107a2044428882901f621cc33880e90b9e2fc45f986cb0ae503a643a806f0e6a21e42d1801f003a005400d8737250216ac3808377058e0f5c5ef8ff917ba18bc26284cd0d960a9c0f784af01d201041cd90aa81f705bc43a806f06ee21f400d87f524d6218c17c82c5073240c4373807501390376037819f0e1621e485685d10b9a0baa068c85f08a210d406e811701a2186206ecbc301ba0cdc322806e81bb10d41ec83d5058a186c87380d18b86172417540cf860e0f22066c5631f6501d627a84f7090a21ba037c07501ba01bc0678701077a033424380d110be21ec43b8869172e0c8c2cc869b0e7a1d0443c85330d3220f44208829217a15c4433821d0d790346066806f019e01d400a801b00f601dc0dc820c819b03340689335077a037403a887b10ee07940f340cd81ba0612063c1d5018d01be06680d1065e0b6403a81b707b20f541e783c9061e0c340848bc300de)) (q (ReplayFast.packedGroup 6 0xfc6e689f9028a03e47a6405f8cee4fac231401d803a177402f81d1060a28240888cab1fe639a476f8ded080e48ba088c03f0bba0744047816305d2044483d826b0eca113449c878d02fd0c162ee801d00be07440a1830519563cbc7f9802703fa101c949935f0ea63d94827848f27090c1600e805f078200fc088c111025f109c182411180920cdc8ed87630e92044412d819e82233d8c7988c7280bf00748c7803f02220ba483d87650ffa22a4213805f044e0c12088c03f0bba07448c78e691dbe12440a5813911521d847b2877d2769017e7508e3922aa3d8a00ec5dd03a2007409783f10466023c02f8163126e0ba41a38ffc80bf04bc00e804907ca04441be8cab1e5e3ff47348ded004e1584054805f0eaa1d4c3a283791ec90df61f2812f003a0fc411985dd02864a6c2158a2b095a0964042801304b200fc213837d249e2ab2256c3e507e208cc256847b84d64a6c2158a84825f17740e8918f025e39a476f84910ec200fc3be838d11523d92097d18f05d241ec3b2878d025e0964226803f02ff09847158e8d1e6e04e40bf412f803a463c01f88a900620ba41828087026a05140974305897638aa097c02f025e38e423d8e6a825f41ec3b087910efa06dc097800b01520d1482c8dc0803b177400e825924aa1b3c01f933b084d00760f48305003a12bc6558f2f1cd23b7c014840303fa3f72257c08f03d20c1400e816305d212bc256c4ad007d007625e8cab1e5e100c0a183b9003912f601f8143077212b6024833723b61d8c86584ad0977067c78344ada0ca089c6394337809230f471583371c710c168c784bb011e3b7c5ea8e69060a052c25644bb811e463c174801f895a1b54182853f223a0c1c00f44ad82c612b225bd175059a04ec6d044af895a09ac22644ad81a612ae1e7893c85d3053c17444a1a546134423144958092125224fd2970bba076430d81a12445126e20384091fe9044621585411aba49dc088845f0daa1bfa244c3cf12990d262e2848880bf07f41a4935b0ec6017c0314499915a004c9c24495a2ca476a249cf9b0ac2320a1a3ccab1cd23cbc76f802708120d1a248c049106241f4734448b88564a6c245448fa0a2004c46d448b84660fc44a744858c7e15da240c563051511ee0ff8049069209e43b087630f221d247e08e310b5e4fa222bc3cf12f1112e1018f1681eb18a407a4439931a0fe2069c0d3007d0fc61f884391959034e0f980d31d6111163aa87910a1d10d621a895488730fc464181ff18d110d64a48365129510ce28c8f9b195a3d9c6f78ee11cd607f40158043033a03f4054874303810f9e1f38bfe884f09741308f0687e32c6c7cd82031e210f9e1308c0487b33514699825d007d0f5e2f090d687ab17cc04f43cba19645ea196c5e106590996419878e835b17741438265254a4d8492a844d0ce22c1c0d6832a878714fc6bb432b850e20fc1088fbc864f02a409d80c0850b211c142913a82ab0c9c9044113851e044c0aa42f3815206da0edc343065506960d38267006208940ed913f0ade0bcc0d282ff054617b48c192d8877b0ef405943c184d643fa1dec57f03790ee6135808a874347ac3ad439d805601240c4438780860e1a1cdd237002609c408b439387a630120dbc049036d0e360a58345027204ba0cac6d50bb62c5a053cf49032a441c0534387804a06221c0c26b0bc60dee82e90ea86f3413c0cd88db20a10dde1a28fc6869b0984059434782960cfe1018adc866f4d6c832432d89ae072a195c77d02550c5e18b831102c2449a193c1a101850bae29f82ea864b14a426791250396092615780b504910c8e07e8cda8643052c6ca431b8bba4752182c6d50a7e176c1824319868e06849264305868e45842b381a10dd2435c92642f98efa48e217bc5dd252a0372178c3af05490bae36a85db068d09f613d8b1083e7084c23083b307f1048e018827d141201348af829d06960c040f9812300ed0b9e69c8d4b1cb6361a16dc5f50b110b564278b5a858f24fc162c02b03110b0e13d8e5b0f524682157c6d7200d09261a091f6816b14a436a8fc30d36176c39d8459016a0d1a122c32f05dd08ae3bd83f8845337549738dc2844f01244904223851e044a108c1d30421043e138810e843b220c3a94219805200bc6354213875e3562108d29520e6072a107c2650bf9083609d82cc802b00542f84209802a2d420fac015156d07c600a937883df00548dc4123802a048a0f5c01503d5038e00a80e283db005483a40f3802a03ca0f4c0151725079e00a822883cb00548f341e3802a4b4a0eec01525c9076600a914a83ab005488d41d3802a1aca0e8c01524a1073600a88568397005421c4021802a00820dec25d0c1906ee22d82cc8373097c857407f8f8601fa0dbcb1d23b5067e13c8133868a054c8fd87610efa1e840cf813283531354871419f801608fa0c9c3a521e60a8a0c8cfb104a9063e4cb8244830b00541e1804d006244ac14b908f17260594181831701ce03745c741778d820d520b8c01525de133c961915e82df1dbc0014141a3fe04aa08ed05d1159045e2f190ea81bb00542ee90751726037458485830bf247548b48b4a82271a24965410fa5e227da085c13b0365042612f8226820f09b4147821081f7133c8fa40f587620afa06fc1db0b6a07d42ea40dd802a177454591de81b7) (ReplayFast.packedGroup 6 0x3c447838e2b084e0d145408083144e04e409d8e8d027e36ca041c143010502f690980a302ee00fc00d842b07e208cc05e844d021a2a0407a835d06c60dac5418a7f268e2a32086c427091103d6510814301a60f3c54140bda426028c0bb803f003610ac1f88233017a19043278bd716ea2e742bb8563068a2a7205ec2592426028c0bb803f003610ac1f88233017a03d42078e6b08663d9a07ac2592426028c0bb93a100ae00fc00d842b07e208cc0d791370286055c14b809f04ee03d424884310a8204340e3819907560774149813b1bde05fc6df42939cd638e47388b410c521e4c3d782b683bb373409d8e4681eb0a5c89b815702864e847e680a3003610ac1f8823301ea289c2188541021a071c517819922f2077419d8a350e1a28c20d7c03f096e07a40518083003610ac1f8823301ea0a4c218408380ae020c14b809d019e07bc078929d035d0a4e00d842b07e208cc22281c7a742015c36a8293078612a495340f580ae163497492cd145606bc0768083004102f690985dd014605dc9d0803f003610ac1f8823303d204fc0a2848b017a0ff42078c9d25d239ac77091911d8204e41bc40bd828a04fc90985dd014605dc01f801b08560fc4119848f092210c422f83c301a60f3c54c909706c60dac8bc9333038e2a9407a8aa3057e07c47358ee10e4202f2248d3a10bba4ba454d919106d62ab2247ca2b0862117c1e1844489173e647238f4d1f2a3ac2215c2a700e210aa244c25f1e99114e0698488888b034c1e78a28833f09740cf43cb89a60f2a219c345129510ae90981e90bba09c492a9295089a46442c58de087eb17742c38de0879709ac99d43878f2e1dbc000437d87f20b94669437994660f3c5138a2903e60d7c763435592b2256c1ac895c86570d641af8949103a2552143c25f02ff00bc0ce850f068a3f2a097c5dd252a072c0ee81a10635006e00d818302fd0456130803e819f27d404e401ba4fe07a401f801b1a3e3cbc78888a9025d006e01f832b050e49941bc80cf0272006a067c1e9007e49fc6b78ffd1f360984454819f1ecd006e1439265065607a41bc802f007e49fc2b1801b1ada351413088a903fe34cc7e092ab13f1006e2b1918f050e499419581e906f2058c90984d3006201440a5801b08364bdc1fa80cf01da210c4548e52819f051408a90a51436033c8df401b83d249fc454814b0ac600fc1aa837d1f323d9413083af03fe0d145348a5514d6006c52d437d829600bc41983050f1e0df47b18f9704b607fc287437d8a4229441a38f4c86f300bc01f927f19e2391c7358261075e158c0ff88a91c7209e47e0936305690d1e12f8f9486570a1c932918f1dc2342474682cd24fe3ac401f81ff04c200bc2b188a91d4206747e08279068a4b043c743058f121e1c3be904f21d90b2620d83f4850f00740f4828711523d72143cd631fc249fc7c6803f1e4a098413c81331cc108c63c8905884230c041e441eb80560b9414593f7018106b60f58230830b157c1f1401da11e0072068c3b30549007600e8271054e01c4087927f07ca177406881ad023647940e8803f030a347c6048d3319b20e1c678418587ca012414382c90ec21d8c3be90cb273a0c1494d80d881a3007408780d11a3e00fc00e927f021e3024021802f04e2479466c818519e2062469940d1807e012400e827124aa41c433882a700e217742b3821124fe0f9408d91e5089a034414387610ec61df486582c9273a31b4182cded1b2227e46df42c9859a31547508edf1b420d1405489c0850f41ec17484911dbd095e29193a8830b095c143849f0185034641f832b050e350406882c8803b423c00e416787fe073a00fc2f50cf61b5c278401d803a0f942ee801f072a3c446a28e4705ee07440bf80a3060a3e6c1f884931f323d3475887550efa1e4491c8b4123c2373200fc3e5003e059c5c882f70915059e0c285dd003e07441f2816703da134c01f837d06aa07f41a38ff317aa39a47b2840705ee0d14119842f15350d1e1f2801f030a17740e88167060a0df40fe81ed09a60d5401f84d108fa0f2c0a2803706f20bdc119842f09360d1c55384691ccd0de616f82d906160bf42ac4167830a177400f81d107ca07b4269803f06aa0df40b381fd17aa39a47b282f7066f0d14119837882cf007c0c2833703da134c1f2803f06aa09841be802703fa0f2c0a2803702ce0bdc11983471c7239ac222917a868f0bdc1f2842b068a289c09c8ee108120d1a215c2f707ca3a847b38139081210ac51543cb87ca007c1e58b7716ea037424543cb87ca007c0c2803f06fa010c0fe8453004e06246d08b6716d227e406e877f079610ca229ce39173a2e846df8ea101ba02a409d82e501fa4a6c599437d83da134c1aa803f16922d1c61e8c7301ba0d1411983f106f34a6c1a3c42b15350cde0c2801f07ca0c1609f803f09160bdc2298b9c830b177400e801f03a209ac22691e5014635b41e08c091a1233c46ba8cd901fa0ed4152401f803a17748c781d1007e22a40bf8d091a3e33c46b68d33003e11242908d6a82ff00c48c7804d03aa061200fc03f084e34246788d33029a007c0ce89f91ade4aac82c41119412373200ec01d0bba07447cc8f110092023c72391db0ec21d8c3be87490222320c0138f311f2e00fc1c08f4d13f2062475880a71b9904468c78eb12472))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e41828a5085370a6c0b18942846b08d413f900a866b30ac65c810118b90a8e0818da884af0c04151422d845a1db2129c0fd054908d613b827922923da210fc20507424c6a100d28f195a126c7f1418d909e06320d9c75f2339043608081df195103a60138188818f1c0400d810d018e03a48008edf1f32189c1da83cf192a006c80081b304d6443c56d82611e5d06ce7348c951eca09ec1a28b0126622b8a074c0c7021a09c48f28edf1bda32541d98edf192a04f493f8cab01fa006c8008e6901d205e476f8147029635b400688211fc103a63c4875702a241fc79740c7821a1c0406381b3079e1c040f9803f0a46006c100826b046a1b7410f8e4701d204e40a691110e961fe211acf9f1cde11247b542018a461c0400d823d23ca08d436e8b0d0c4e391c1008dcc846b148c7cf8e6f1be60f6c91c421f8e02189c58686fd0d7a411c1db41b3818e148c0868701003600fc1d9927f04e2479412986dd0366003483f9237001e08d46f382011cc106ce13891e5007e006c8ba829b02c6087c0d94253a3ca32c46f98029027a037c6b992e320fe3dac1bc8f34843f08f452f8a1f09ce17f453d85e30d7e0da453641b38536058c0d9939914dd06ce14d816314ed037e0a79375241a095a063c10d0e02006c77286dd018e3ac4313803f079e034c58683870dfa1af482390d11d420bfc0d98a3b26a9031e086801b1dca1b7438080df007e49fc1388c5523ca08f420c8da11a1200f410f8ea10bc624d42fe8671018e15b474682f506b9031e13885e30bfa1b3c49a8671018e46c49a4421f8036413477240df80363b9436e87010c463b8401f827123ca08f46d083bb0a3a147c39287211dba037c746836105ca2b5457c8aff04be0cec75083cd0bc60e641cb825281bf09c401c8c99043e44e406f833515d10eee380801b1dca09c420c823d0dba0fd41dd4419801a41fc767805704690fd668483f503ae3a821fad27f18aa00f400d8ee50502026416643bb84e2479483f8da1007e3a341b0880286d7411c37b86bb03950a262738600846b060c92d8821019e0a244f4830301e240cc16892cd0b9208d2086c10d0236006c8008f990c4e423c8c783c11e5e32ac06d8f64821b1c0408686dd06d6189c01f83b100360e1c1e0801b1c7204fc0a18dbf0276294c9cc8a4e876f434417f887f03650e1e153827b076e4d0458688ff054e08ec13d8bbf15d50dae01f811b027e423c89481430772463c7238dcd1e22008c7a681891905043600d810d007e0ec48478f3504c204fc1e08e6f1be63dac09d82e5068a4214142d17706fd0436086801b1f3e0a140c18f6b196200a401f908f06d63cd21bcc1891cdd0dae00d813f1cde37cc0c4c2e504be06241a2813b210a1e0c1c3877e821b006c08d810d200235b47cc908f0c4e3cbc64a8261231e0dac655410d82361c0400d83790dba04343138143007e0ec41dd83b7079712641c443bb87820a7a1dbcaeb27322b8a086c379023635148478f11231e320c1fc803d078235141c48f4d021a067483783a582a6391a1bcc11b00363e7c6b9908f1e6a050c8c78cb1007e00f40fe83b104c236dc1dc8f6a85bb0b7472d436b83fa4c621b1c03d05890d861779333065e2c121aec2e515f90b763d4860e8133054c9e793270131037e2b680de85534c441548b6305b90aa64c482a912d50ade21b82b686af25ec4ce836512e90d564c4837112e90cde299911e835f1afc0d7410d8362043218ac25b066d016620c8058832310dc0c84069880e01a2184c3090629056e20c815a866f18944124059a50e016211cc627047101a601280688657189c308431586260c5216ec2ab12c9006e847801a83670ec40d942b789a613442b485f881bb230c06e429b85d24f4c684429980a2055c20d858d17890a4e9db900883ef257c4ac836512b507764c4897b06be267207ac0f503ba1c8c38989a283bb266c387899e838f020c05e893e833306644aa412f825e0d520d9cb0115ea0d9458540a381460a620d7c357267a15ea0ccc94b077625320bfc97d13420d7c4c5416b8752032a0abc68b208104be0978361257504be4b7836d12f103d64c4898b0e16263a06ec1f70536187205ec63912ee0d7c1b8896e81470ea41d2861c803b007456983b715ee0d84581408385ba269200ec3ab15de2b4a00dc01d01062f245e380dd007e007404181e91fc2006c64f8f25004e3f8c10180a31ac6103c9758ecf02363e34119826126be11ec7ae40a3803a020c792801b193e3f8c101803f03da028c0878e6102ee0cdc7ae40838bba484c0f484d10856020c2c383f5169643548f6812f04d60c2c1848ad68107006c21583f1046617740f49213007e02f461e8cab1906020c60483cb02a631cc0bb88a314aa09e454790e9074a05ac5584083807e006c05e8c690856320c1308c3d07e208cc0f49213014605dc4518a810106289c09c813b18aa04fc61140bd803610ac2ee81e9242602f41e5817701ea0fc428c8f111a3e3c1c014840f1f9103d601f80f51aaa055c0bf813b081e37ba0bfc40f1cd5055e0ee8157027633649af8dbe81eb00fc1f88233141203d40a18a2702fe39ac207815682ff0d146998dbf03663d920abce471c724d7c67840f5807e0fc4119845312961b541958435048a253205ec03f003610ac1f8823303d2484c0518177017a) (ReplayFast.packedGroup 6 0x1960328a091dc23b746848da104023ac410f847b18a9087e7708d091d62378c767827f0c06087c746803f1dc609cc166928d1dbe093c0e8829f1d421afc244421f8c4a09fc01581ff007e09841728b2b057200249ea87ac840336847708edd0402315401e8411020600948ce8755007e1d5c16684550175080693f8ee280cb04fc0324085840a00a43dd4065a31e13ac0328f9b1bde35bc7fa8cad222600f43b190cb193a4672032c4eb0286463c100803924060234042838904b201946048d6b19b23514312821e80cb0964264803d152602546e68f970ec6040c01290cb08220192100c4eb231e0fc41008c091ad6336468f8411004a4c6c3aa87df27e908068c78c9d231e13ac1f88143040210bc26f83610f762b7c0128db286c3180c0388dcd1f2e112408180251f320d8488444dfa31e0fc41198c830c4a10c4555442fa31e0fc4119843109f10806301842f0402137c901808d053e0e2457384f72009137e11983f109be14246048d631ade475c68f450987e208cc2848f9b195a2b7c28c450989f214249c2802320c61eec7c644df8c06137a284cc8321de327a27ccaab09ef18947ce44eb854e13aa23dc205082211ea276cc5b18ba423c1c084ec89e307fc2b185bd22420f8a26fc29f07122a420ebc1d71b36313c75b8d031d6600b411a8411007a115475c908f15b23a1a0ebc12120fe137c6b0844104e2075c04584e709ca18042fe91f30d7e13dc6d38eeb09e2316a27bc2cd024213b427b8d971b3a0a1c6cc44f789e2342c1c78e8f09723a8a278c16308aa040c4ff89b513ba278c1b2885489db2ff460b8c51189612e462644dfa0fe04a45598efb024236a4776840b005a11541f187e10ee220bc62e810313f64d9c506868f09be0b32275d12921fe00e4275811b04d637346a28f9b1e220fe425c8f4c89d73e746b8844d007e3da48028df1225200e425c8f328993463c65742a18542144a262d18f225200e463742d585aa13247c684c51d5d132693f811b085a10fc76742d589d60b547cd84c51d6d0b56275908f08020b542628d9b1a063acc743802d08aa132498242d59d6237348c78f971e220b5464144eba11e49fc08d842d087e3b8462a8da11dba0b5474644c98fce158c26444d5898a3b5a266c4cd098a3bea266c4cd098a3ae2266c40120fe13145598eed1a223a546d49305005e11543ee44c98fbe0f8a262d18f085a454a261d08f19fd12fe78d8f05275a38a225ec07f12c112ee14682cc8973158c25444b785ca0c9a240c3bf0de21cfa03ec225101a44fc03e80ed16f111760bc8fdb0171093e13391e500a2133c0d381cd034a12048b383fb21261644127830d23050a6622e84b8842b11dc10a8298824705c4091434b809a02740af809f06964ab414e44af82963e0a256cf8f1fd23d7c2498f26895306e49c18108893f33cc3478cfc892707fc249449d980a09fc64d449b804a45c403544818072099c0d38481004112668e181ca8927067412d8a1889234f04067448f84fe09e47be40db9a42036c69a448b891604140818daa891737f407e8eee891309741a28ac289034794076425784ae47ba23dc0250f75114e1538b1b0466254a0c8c1d9034e099c0c844479a0a0b3422d8d0080b709ac2f1801900b6095422393608893133c0e585df065a050c29791f9063e4494224418f868a052c3a58761240a0024003818e814f029c62c8c4102963032226c26321fd0f5e0e584d108c618f433b91de85b7051416d91e4866f133c19b81d086831b5416b853f0bfa4e8c2ed84eb0aae0f5a19bc529055e0d0489291f6863b3a042b18e3285c73ba40858ec283eb36d49178e2c81f7050c8828ec90ce614bc26781d1224a07d48ac80fb066e0c72143c203050d06a619689350352030a07dc1d10bca050c764852f220a0b8c0fa847901f5112623c82e2888b453c0a180b682b70514046405982b6016221acfb505023d42219c25f236d10ae172810112310306054802b05ca04ec87d877f0ede030424e80b88777349c74a8db9245e38ca165c2cb05990ea607e81051b690c5e0a891d925e5086e138895a816f11d4267831704360eec02c81cb109a0ea405b81610626071220cc14b241e48b2191c10506450fd601380251b710b2e0598da900ea0b2c1518e9487b7052c6f243cd85ca27321ddc52926150b56081919681c30c4c07042a3815204ec1728b3285373ae40828fa6846b0a6c11a81031b35029e17480a6841f178c107407580ea041415142cb85963bea0b7c16f0f45063602682d5031a01da1dbcd731a3e34cc2b181ff16890e9605483a1a4f6489c87d415381da2032096c13b02a602a49e7878502590e1e3cb848086f30b9c28c43698c4a40121b0c3a51a890d76014920a808f00c402342c980a20b2217cc69b0bb10a6e08282359d66321407e8dce814f2ff40a68bfa814b01047ff8d71014e3b8c0a78e6d05f20a6c11a803f02720c1458f8521014a02a47fb8df1028a199217ccee3008235c4657937514121d8417c8df085373ccc01780411cda35c4771803f069a04e4419878f0eba051414d8df1247202a41728781163e1d9415592b71061029e7ff80411ae2463c0a18caf1cda054c95a87610ec61df486580a7007208d4046803f010a3da412c8132814f39b46b88caf007a3ccc79089a9014e00fc3938df0860b)) (q (ReplayFast.packedGroup 6 0x6cc8898adf0ec210343d08b811cb63a8c13581548367180c62b8b3d18c2305c62c84550c4e1b745758b21053e178c1eb4125824a189c780418982423acc6278461046a3ad420683e081ab317477680d51b5104960768c5d03fa220498c40ed98963a3c6cb80d5881a06ca03ec1171dba01f462a840d065501f608b8d091d6209fc06a91e5028a09640928edf059a0ba48fd87610f4203b4746807d1d4206ec01f40eda36e3b8c07c8ea081ab342408b8eb104fe368410e8edd04020144018811703123424758827f16fa2dfc30181d116f24bdc23c80ed044a01f4750829f007e0974771832d04e6079c06a839081db3b8c0f18e5301da4c02100c1171dba06246848eb104fe180c10091e5024a3b7c0b182e914c20a7c1358ee2824b2df45bf812503a1080608b8d091d6209fc6d08201043b3b7c01f928d059908066d08edd08aa045c0c48d091d6209fc30181d116f24bdc23c858504023a3403e8ea1053e00fc12e8ac715ca09cc7d5909884033424758827f16fa2dfc3018ee303c6079414f8ae50cf60f74570418987fa10741954117a71a07ec08b412585b63b8a08bcc551dba28246d08121020611547718a091b4200fc83f8e8d05ca09c41e389cd013322f44e94069822e026468181251a0e342c0348a0925b63334686846903122ff40908407020627bc9ab82d2831328246668031059a3414688908f20b633fc1468d0080d3108c5fe8a09199a35846868f310fde02040348d1103fa130a096d18d08da19cc84c824e81330494301821d25b602640968c571d663b4413f840312ce2b7c14f91411d1d04b60c482008133049410e92db14121d7409a82cd06c2110c28e854309ca02644c883ff1d7e3b4c0968eda8133366c6cf8da51b5a09fc024809886c33acc7688da316723ba215cc02d08aa02a484e83e2845736a40548ef507423b5a10ec3fd084635841008c571d662b7c747908f1dd908065048201211e08741158d9b15be365a115c02908aa06cc0818eb507f20214166421d941208048478c53182e31646288c4b005a115493d82e50fce1d5c19382cc8403317410e8d9b1b3e08046d2421d83663ae208bc1251412358408b8d071a163334686843f08463ca45fe4117822e10fa0c4c3ff081a314a08bcd61141241fc15383fd084608741389237011620bc0118013026a045c166818918a63b446cf8ebf03ae3b4a0c4c22b18ae368c7478ec303123a8a115c22b0482305c6d280731b59090602480a9074232541628ea48457312c7488d9703ae08aa10eceed141241fc62e8da91dea0fd405981d7059904966848edd1d9e049410e8eb104fe0ae4771803f07fe41ac3b087630f421f7c3a492830afa0d841ff80311b4209040168455044a0f8c746855f044e24d475042b998aa101c195421d80923b7415c8c55080e3b8c13891e51b42048408189f3043a46721e3ce8d007e097c1cd8ea0857341fc9738e8d1d42282401f82cd058a3682092cd091d9e012476e83fd05720cac0928ee286c3051407c81bb1d41090601f8da1005a11541f1855f126a17547508471044e09741208fdf1d190496018803f1412423c82d812486573ac46848c55036628246d042b99dc649fc21441259b423a8416682c51d19016e032812507fa454c8c783c706c2463c1fe8a2d0286480c08d860305720f2c88987610ece1e84411840d17a22f4c7968b170892396c7fd8ff31ec60cac02d857d07ed0f2e2068f968573050c901811b231e180c5a48b47190631a458b844904fe32cc15c8caa878f463c4d44361981210346b542dda0ce06e2092c065231e498409f81248543067411c8cb2824b04945ab8b5519b2050c87f931304b2347c6b8811b162e09ac6a28d75007e0e2469983b105ca33c409d8b10824b050c150803d024a046c90182dd1f2e37348ce8753209e025416ac2770795065e6c8845b1b7d0496150814326260b7416a8f9d007e065c2a38124832f3fdc8068df11ffe39b428f812c824b050c1e393f1032e4744883812485ab050c3018ec9220a19cc7ce84630c92193416a42dd95be36cc0d98f2c85ab11342f781d08543050c5a48b47054232ac657811b24062c5c6418c69196609fc15cc6270dba0b741e08c7285432d1c5a481430c0632bc08d844924062c5c6418c9f18d200fc659827f0c4e09844bf424f85421452100d16520d5075e0818455010b02a409d80bb23fe43ea032c065040202140eb824f1dd6103462d424f881e102c62b41d787fa1d7450492db026a0b3488b81d71daa343c6d382f31de5075e5049117059a0ff496d824f03ae0ae468384051a150ae613f82b9080a368c774928d1d850ae66cf8ed3251a3afa0ebceb3080a3aba042c2b9010a28246878c5b007a3bac6d381d7233a2b3c75b4085857228240eb80851a06342c6668bfd005211540818b370eaa1e843ef83e31a22158c67f910f088d021616a808509d90b567598c4f1b3600f4012919d08aa1d543a987df209e3ae41f180950ac609dc1408e8721423a6a0ebc2a703ad0ae650482cd222e0ae476a8d0f1dd612546b08ef28573282488b80310572423c16a905b0c4a0d84898857f1a0a06f468043619d16124c74f42b99412445c12782b91dae43bc68842b99412445c2668eae849f282488b82a724fe133426a421f998a2b7c6c241b3807a06cc8894201a4c2) (ReplayFast.packedGroup 6 0xc4301806d25de282407982590222351c6908d650ac62c3c0b74111822204940c78cd706c2354a0c7c4050ac605be2bf81ff0c4a16ec40c88170f221f947ab9044824b350c66983f9080a158c19f41119a32347468d840b0c4a15fc0de8d2720b6345a036c6031a8a35ac68f8563081635c401f8261067e0edc66c826b23c901a602f811100da14640348cb71f4a00f40fe80272226405c3b087630f42432c72d80631ede03f413591e51bf101a6301816f024a01a413f8219031e31e210cc25b236e052c621418f84d647946148081188501a60348cc482df32241ae80ed1f5a10d40f18fb280db01b40c7835b0432124c0b7837398ea09ac8f28c2503c632d48608fbb187d08666428219081e080c56e814b1c910d6e6358f13163600a420787ba831f3cec7d38cb902df103c56f406d82de063c1ad837304fe18940368a090816158c1e383af04c20cfc9ed932486e70e54017856308160dcc01e820301da0d748618add05021d540a3814b0fbe0f8c22a8e4b099e14ac25881e31e1236f21b9c3f9067e282460e43618ac6102c19f435b831e0d1c13f862500da0d8463383af06b64c921b0c14b18650d6e12c91e507410d1e63280ed06ba0a0478a81e31e05063e1198129031e0d1c0ff937e868f063c205856307f20cfc5048dd4831f3c5c637806d820a2c6c889841100d905be11983f1086232744a7411180be180c018818f02224bbc0798a0920b609640b78519068e3fa47e78e751bf20e747b74347843a0d1c3b0906b01fe052c73143478eae1e8472d8dc1057638f210ecdd324c639320b7c21d02de0d1c13f862503fe2ca425643479b9e0fe425c8f4e82df05bc13f86251bc607fc2498f83029638da0b7c3f902de372c25c8f4a82df05bc3f387a1037236f4118d2631c69087610e8f1322623c9a10ec21d0c4a378c25f421d9c4a498c6d7411182223fd410e8a091bdd08767cd827f010239aa088c03f02223e5c796827f0c4a08c2088c03f022209fc312821d046307fc130883b1c621eb40048230843b282410e4111807e3c442b1840b02220cfe0178101027a0b9422a83e32136000a0c7c03100be180c19f92ef01e6282412c82750476063c80b8fa704fe18940598feb075e2c8a0c7c18f1f6608a613f8e0701023a020c7c347045209fc31281ff1bc6063a114c2290fce05bc7c942298eae393c15d8228868f3c5c6f18f2a867f40140948f331f3a18942b18998849f09fc0fe9113075e09844eb41f5829602a422e418f895e399202fc603031e49fc13891e503ea017c6b0843f011620bc1fe8381026a08f422084e70c02157c8f99087067e093c6058d571af233cc1438d34849f05b40908393020a093c67b82b919bd093e1278cf519fa127c31191a6849f093c66a828719a10cfe6908bff199e33a4127c1050571017e0b681211ade30246b58d1f086233642b182d300be0fd20fad27f02da09c48f281210c06093c6b0843f01160224417816307fa0e0409a8023047a110428e84e70c02157c8f9908703ea0d1c3648a7507220cfc1f94347868e0414692892d125624a420c87031cfd0d1e1e38347182a12a461a434782960d6c60d8347184d0d6e08082e5135d07d60fa83a1020a349420c8e2e849f49fc0b6827123ca0484218835b049e37ac0868c9d123d093e8f28373004e00f4127841120f20d843aa814b0fbe4fd46c84373886205b40908cad1846040422a8c9d0ac627b402f89f086b709c48f2821d1e59050661e8c230296040401582e50152079c22e917306b605020c7c18f1af60e2c1b98a090776303c6ad8cf719be041420683f687770e2c1dd812906e60fd40b68a090242304408282030822270c4f8882f13fa2834347849f127e33941fbc13905710fd60b68d6f181235ac218820308220414554909513e10e4e1c9842b17f10eee1c585191a422ffc50481050822333c3bd813d06e60ae4674438b854e01743ae8a0907160dcc09a8d8519f2338420581010571063e0c783bb202e28241f043f3984a12e463a43e19bf639dc65c83d7881e48ba0facc6b0a32103c0fa43bb82da282409083bb025228241eb8cc51c0e3a041eec40d245d0f5e1e581050ac624921e5cc4524c630aa1e3cc3924c6307a1ddca090a3205b41d0841107750e86619926318310e4665b8df91ede0c5c73a436183be1044884432b9be20a269318e6c849f32b46f78e6b193a48ba10ecdb324c638aa100cc731c7204140138f5883cf04041e6418fa5ce28240c78a751ee244bc0f38519095237e20f3cdfb09723cea0d9cf630312399a0c7c0310112096450492e7054e063c9c581b31d02498c70341b3836602cc0dd90af09721e8c6f4874902dd06ee6dc92631c6506ce11492631c7d063e01f8f69200a3ccc25c8df081db00f407641898272063a079d3e525f2105c97d92db01e505be202930482ab040422a807c81ab00f406a9112824b00f48898105004e07f48e44117807a0a04076c09501ab227c3b1408182960aec4b1809680fb04f4172816f037101b6036876280d3103456f40658fce1fbc3ab87df0102000c7aa83e280b7019402d8069141201f420a915726a6045c09080d51a06342c5fe8d15199a040c313840d13e5035603e841507e6455c9a981170c064b6c1b5818901da035421d8273240615b414440ed84fe180c1b580ed024a))) (q (q (ReplayFast.packedGroup 6 0x6a602e8452832b01d419a418b80ba08d20c0c5470329059e29f8298814b0a9c052415b886e3782092c3010611045e187818a81f310ec00d40f38882006a060c43f00350216788911318d101f61748ede80db016c011806d00be282404280c101e601f46128ddf049e373a03ec0f9022e03f403e411781f209fc3018c93187e0ebc94681fb196a0a7c26780c3197103e66428e49071e49bc0a840f382da04849c68a751ac21b240b1891101e630940378df701be20bc6ff40f381fa04f461f8ca105e632d2060ce2d1b6a31ac0a5922d01fa02a409b87610eca1d5c3be878d05f604ac0bc83591e3d02167338ca9029648b43b08a090efa4c3c6f5406d80be4d4c7968e67029601b48f2814504b246dc7b180f91fed01b66f58e6702963cb40b68603007e0b940368f9704fe0ebc13081fb03663fdc0c9893504d647cc52c406d80624b9c04482590365008e011805a808b4e241cc82108047017c0798a09024a05b40908023010a01b4082807d008a0fe203ec027007a07f48f14045808a363420681da808b0e54082813d008a03045b98e4b1c9e115403e81a91c690306082922f03be49c2036c60300da0fe460f8c39093a0202036c117020204f4060816f075e01b422a814f00fa310462281e318690306172813d0056040461b81db03ea0ff406081f325aa321a08bcc1d182a09fc13083af029604e40ad91b72456306c29285e304d647b4617408582aa021406a8daf068e036a042cc6718ca05bc619402382da4e346b08163004602140828911029e052c08b8e3a810b059c0808911029e052c620402382da058c91a839b0046021408283db122102160b38101016611546228085197d059e60a8c1f1842059c6134141827a00fa092c16d0c060504504812103020434092832b007e0b9448c91f305de24d49eb8389122d05060a091e504b2098c138803f1ed2063e0c48e6c8283060401f8141065609c40c7825f18e610341004125824a308a0efc49708310506131810d030205b4090803f22ea0cac95283b9041e47cc2748141024a0b9422a89dc831f00fc086818102da04840c782ef05ea0bfc197863b0cea460c0f3410d83be043461141e793aa27441af89ce831f45d40b6812103ce0504092c40d024906066348e2b07ba36ca0adc16f020a04046154155820a040460c40f380be4d4c02f80f302b6060401f83890c060a7c21383af031e05548f2827503f62dd471c8b77236e0b6c0a781d11cd107ee0b6814b12762d4c4b241558712180c14f816d12ca2d4c49d814b1c7205546c8418f9e0e062471541819e223d3401f8a0902aa37320adc0f3141200fc0ad83af04fe45d40c08df11b2209ac2f1922b23da14946fa4181875e09fc080808100da39b40a781e31cd1056e01f816d1e223e746e6802f04d6178c080813d05ca47b472380d303e903ce93f81fb25ce282401f8f331ed237c47f2839d1cd901a60a78e6880bf017c034806b211e35ea035c06900d6423c6c2406b80d241fc03580f3211e056c3129141016634ec60883af04f608140828b3722d60af20adc3f91a9a480c09a814519da334c05482bb0ed6412c098910f157103ce01c8603211e45040798d4d0c4a359c69d840b077901ae6b78d45007e18946b89203026a05146788cd9275a02a415d8d330ed628ec825818080d301a483f806b031e32dc7d291130ec21df473a8fcf10920e346fc815b1edd063e0c7827f01aa325c621814b010203fc614876123ca1df4133838d18f1063e6448e4d081a00a40828f5882df0ebc0a5813900d901ae034806b20fe05bc8f2825904e6063c5498cb8831f3214207818e82df05bc1f08219043f00a410ec40f11bd0866312837319264eb461f416f990a373c1eb8e4880d741fc0b6860302de480c1398145024201ac13f862501aa0f1c10c8c150202443c14f8c3504ba272a10ccbbd24c6443c60d406b8816076c6c68c3706ba03b472581e300d5076e0b6814b24c630740148235221105be83f816f23ca099c205818f0c4a035463d80b3275a31120c7ce4f02da052c645829b192105be83f816d081605bc06d8c1d1b1a00a411a8f5882df03541e54125984636440ef80291eb101a601c860320fe01a4504908f01e604940b78229202d05be10e8fa4824b04940b7818f08023faa0c7d0ef1fd505be13f8de31cca02046f441259f4e04466ea80dba4c6393a035c281046101a683f80691fea3e6c13f90052406051473580811bdd01a601f907f00d209fc312806b1fee480c09a81451cce37ac0a58bbd015203fc7b1876103b628ea035d08f00d501b679c80fe80d741fc034803f075e0cac312827f23ca0964992814b1cd901a67cb8f9d240605146e692631c8d017e0b6860300be01a4036823301b614646a58c0f1af207f4082840d00d6087c3aa87a105ce09ac8f281211225036e0b6806d046604446a38c0b1a4218940ff80db1af6078c13591e502420c8c0b186c9135504460368233022204940ff8a0902da0484489810502022fe2092c11100da300c08284110ac60494669833f07f10496208820323ca096403587551a9a1e441358b411a5904460368bff1a32041458d84110c4a01ac3ad87b11a4e346c1d793af057e345c12c81e323ca348c667825319d101b6301803100da14646bc8a0919ee337c15d87731b0a41dc82d82e680db) (ReplayFast.packedGroup 6 0x1e4018905480d301a403e4119827a083203cc2c908ee119420d92f70b1a2cbc8da805102ae0f9459692651be23ffc0188119042a461c03c8ee309661204806852309fe39b204ac09525c202549c580231971025683f8caf01220b240a98df1236a3da47ce8fff04f200fc9468e6c81233fdc011c16f0046075c04a8df3027e024204ac02303ae090465884872756040c01e82350122046c0a18f9f24063cd48ce81890ea63dac82785e304d64e1404a8013205d09068c78090846b02440eb802324c2402a115d261003508a62b181ff155d02fe858933f017d075e0eb816f003506ce34781b283af05bc0488bd903ae03ec7ff41d78122463c01f8caf027e37c40eb8e6c82ef1afc0bb81ca83f7463c64141798c7e46b20b7d2610121030663081031b590246011809101823b946b08a09018202440118ef7090e36ac016816f18be103424582e9221105be0488023018236ac77f8ee500621d7488b82cd026a416c8478ed91d2e0ffc1204161858a00fa08bc4cf224a4b4428a86f50c26045c0b040c1818235840b740c1941202440fd82cd01f208ac02e8179090e0484060826483f707ec115805d0122121c1148145046a093c77a8091059a103424a8ed6846b02440bc8efa845307ec115805d02f20244243808f024209a40b18235082a08a414482d3219908d6014809104690a26243805d0242103420a8075136509a60488efa84cb02447798da703ae3b1a115c179012208ac2ee830d167a2cfc62d81cb03420c6c8ef858302b508ae5048179012207ec11583ff18ba4d4c88b8ed4845728240fd809118ba02449a9875d222e0b347798da7026a0e9476a41fb81223b8a0bcca09045605e4208809103f603e41dc9203059a00a4132820525261d4c82792b51d224d7c752426581223ad46cd81d707f107ee048848702f208ac02e81210b3207ec0c8823302522acc1328205032a270a132c08f02c601740908eb503160ba44db41fb8052104404881fb040a3f24753422b82f200f4048907f141208ac12bc0f9240108ae24384110b320b2a0bcc09102de05e4205822b18b2314c86d87ef0ed20ba483d422b82de1d740a2813501220b341868179045507ee0488eb882f306ec0fd80f9059a0ee49018a0902f107ee62e81bb8eba051488b417998b2312c60b8c4d18a2158c084813b04c905be048801b1dc503761d781fa8123282406e809102f2358406e8091004605bc2438121051105e60118df31cde0f7465840918062024493f8269026a037404781bb02f2416c14f8d6101ba09a409a81790046023c0b1825712760a6413c85211eed05e60118df31cde00fc080814b075e05e2134c02301ba024414d875d02de121c090808f025a09a214dc0231be6498c737412d899e04b40bdc6d50a8613bc14d913281bb02442ee81cb099e024406e80f98bba0c240e540dd890e024400d80dd26a60484060c5dd0036072c24384d105ce056c182847d018207c426e834901f103062ee85f90b82030206ec0910bba072c184848701220c3409085dd05ce2a1c06e81f105e610b407c40dd8bba121c173920103e6023c1dc81cb09a60374901815b0bf215542bb82010cee05ec060430d8bba072c3ae830989b603ca182c415261105ee1f7817a85e717740e581f102b6137491f80f881bb264c06e420184022dba173c01b06361b542a1829b89de128427942018df6056c18690b283f709e40fd417982f21e243ab82ba812302441004299854e25042a1821309550a26047826982c6095c488412d8a5604b212bc14b029e39f20d5c6291991062601e81fd26b607020bdc91d130a12344c14111928624dc159893c8123282404840db84ba0622048c1ab01b60444615803d06ba05ec7008753099e413c0ec8dc304f20c8404841ab81b604446f891170356358470041ab8a42053c0d58d8f060a376a06dd26301b60444622835d02f639ec3a984cf209e07643cc8e3e84a710c448f40dba4c6036c6b0828881b71154016875d026a036c73d41bb80461d740a28e5124c6375a088ca0903760442100c023141238249318e82837706ec6b082528377121c04782531412058c0dd812107960d749678200837710fc1fe8a0920fe4d4c3ae938b026a02cc0dd825724c6380470383a31bd1095e6ca831d067d094e504832a849f10542888229882a129a100c105122103b623480ec82f700f4861416f890e122c0808c2c81db0fac3f58775094903566d9819d1b7d008e243808f00b6121c04780ed0045020628e8440809f0ebc0fd402381aa08a43018487011e05ec13f805f004600e405983af046205bc0d28225053e02043ae842300f625949c3804f207902066f880811cd905be100822901aa05ec13f8487011e008c05983af046206540b78c448463180c0478145011a0a7c3ae808f03f63112022c95d008a255a0bdc2291412044204bc389012d03b6847802281b704040bd4069829601a206ac23101b610340148229090e023c08280d501da442413b82810296008c8508e3481b708c411480d51412036c014840d020a44240a580d50452363211ac4871dea01d45b68ed68463023c243805a845341fc04784870045086682480968423445449a4201811e121c0b6805a83bf178c1348a3b2142069c233839f04ad076e58d894680cb009403241d78052075a0d9c02f09e1)) (q (ReplayFast.packedGroup 6 0x11ac2b7820880df01f403c907f011e0144042839519163e4c98b80b71d7202cc7d78e4f0272037c08584611baa201c037408581664504042807925c23992042c051091e01e483f9317011e014414f808500a2023c5c28ed711023a9c05b81331de90216047804e80fb01e483f80230eba450409a9317141206ec7328feb1f2637a47b080a9265209e458f8fec80f341fc0118079262e4f8c7d3807d1dd901e606d80790b3241fc98b809302c20212049c0510812024c7db8eb90afe00a487890632466052c0a781570a0a392a049c4090125036e03c907f00463e9c65c840921de0c12049c029040a237c8bd80fb1dfe1d4c0a7917f2045021614d824e80f341fc0118079049e33146458cb9262e09fc20f8c5d01660ebc1188c2b2512093c83587610efa02cc09e8cbf2572311203cc3e520fe008c042807900a214e49e18eed1f4e40649589113099e14ac0498761016637ec3d08145011a39dc22d8f7080f3021483f80231f66405c28293171c0e00942018078810b41fc01180db2022407c028841f0a7a021414c40db81b641fc98b80511df602cc814802906420874037c145011a01ba06dd07f262e061429e80da830b02cc98b805120fe008c7d38eed20320c846fd81451cee02349d88f7081b7014420f80db010b1d8c3a4804908060fb493c857d08ca021206dd37520a23ae413f8efe810b00a43b087630fbe432c0f0806701ee061201bc037010a008c04780db1e762e640288531265214142678c6f1b7214e474a80b71e56100c04940db9fa207a419a4085806e008c047805117223ccc7968b950a0a11146d98f25010a3a3406d927f18d2100c9178e2a81b702147468b91172a01440118f2d011e11147928049007e14146d98f351e2241a43b087630efa1e8471580a90122116c1a18f0704d6178c12a819b005a1d1a042cb91172a01440118f2d011e11147928529007e0abc2678f350236050c8c78ec91e220b54882935d18d2021422c821f0d9e3cdc3b184030a32194c31383b10e924b748ee8b230afa1574213403786563ccc7978037231e31a45048db301b638aa01bc0231e5a3cbc0288f351d1a0d1c788827f21821d843b2877d0ffa0d246d98e2b152e00da1a4ce8d247238aa1a3c0231e5a2e441388341018e3cda0c2c4c703f211440c285d6806f00dc0a2845f23ca4e141e182591e1a04cc49f43358046023c0368f3c8657008c047931d00da014479e4321805a100c8dd431d804601447d4430f8f860bbc19782d08613135c35c81ca860b014480c42f38c4e0ec457142e7851a39b207fc27f222603fc8fd8c3d231e0ba2171d20304d6178c51b881d23e617fa121c79f04850b4e01280fd244a0bea165c05120163f945b8900485933a3476791d71dc10a8e83587610bfa1f241c2426984d2398210ece07043a375214dd0ef19150a667d7911320450a2629187f684d330f48da8e6884cb0144805911304fe32bc0118ff71caa41447ff91b51fc9095e0288c9a849f01446634241a31e32c211ac36f06e228ca10ad00b001a3f92106cf691cda3ccc1a28fa125e507660c18cb1001a327a0ebcdf31b66379c6f783151b7d068e0fe82a2832335ac7fb8115032241fc7968edd030632a401f92e314123d8c73383171bd5064608d81158082423c79681151ec628246f5803f051a399a08acf2d03223b747cb88a90bc609ac0f191e50242043408a8f2d1f2e32a40fe8ff31ff226e464691ed0dfa068c7fd4191a1fe04fc135803f1cce37ac1468f628313058c14c417b98e648b471c416f9b42042c76f4161880610046624117879e034c4ae40fb88122b72037d3750ec21df4014806f081e4bac1028f5280df3ecc740819f1ef50146504805103d2058408b8051004603ec6fb822b0046368c028801b01f205ec6ef806f01be37fa0b0c0510036498407d81170046023c028801b0d92058c02e812104ae03e40bd83cf02c203f40f989b082c3008c17182cc822f045c0f48050822f03ec0288023022e32d461f80f924020ee46498c85033e31d208bc30d00a103ee028801b0a7a03ca049c09327cd01e6957875327ce45ec77d405180a2358407d405181f6014408b80791c02008c6fd80291c0e103c0ab92eb0f8a36a20abc2050406375483f8db880f3045c07d805124c2054c01480231dda404403c901682a7017421f84132789045e07d8023022e42a46fd411781f601449308029087e008c1fe841f1dda46ec80840fb80a237c408b8153200a103c07d41539be2008c7fb937700ba202c07dcbd901f648bc73640fb81f63b8a08bc0511be23ffc73680db821600fa04ac52908ea045c0e84079881e46ea028c07900a2008c65c8caf010342a49e2407d82da008c0478d610d92020203cc07900fa0252040c163010102560118095231e4f8c77640958046023c0b693e31ac2058c3648fa7010305b4040829880fb10fc93093531ac211049f18023011e41fc3ae92e7159a44bc2738a7502ee058c3648a7914d60d7c1b28a71048a299203cc05100f201f2048c0a9026e4afa03ed18f1f3a3f94771804900fa3ccc04884cf03b2089c7b44091a31e3b8c6f88fff10621d843be92391cd901f67ce803f03223da406d8e6c80f301446f88fe525ce41fc0248f691e660584736405180a2432401192e11971014604a8caf00a24994048841b0b1a) (ReplayFast.packedGroup 6 0x29cc4548ba10306463c7508059009a00c40ea923905121dfc7b6876f06320aec08a40598092006c53940519e7e01260118cf1007e008c028918f1a1201646b5804900d634cc011803120b635c2035c0230272351468f8261075e08ec1a2806b19b2040401582e501521f2c1bf406b804605148f28275003635cc14f8389148242e451f4049804601240a292031ae1012601180511a8a463c684803f075e01ac0248d73034a0e241ec829f1ae209cc2b68ac505ae0f3a024c023009101ae01180591ad6463c684806b009235ca02cc0231ae2008c018805920b634ca02cc0230036014411d829f1a8a463c684803f00b233640168cf1004604f400d8d7304f609741d7845b068a2c449d8915101521e9412182e51ada1dac3c086c51a3e14a4766812b04e611440b98aca80b3008c01f801b1ae601448c78d091a8a141467893b11ad90146011927f1ae1012600d8d70808b37c46f3801b001a37ca01ec36b164900de1a28242804701240b68045007a00dc0d88023011e282402880590a3a14f42a1852b00da3f4c6fe9013203a04f40a780df197649fc0c4831c80b3110401e4049807a023c01b81b100924c74036404f9412305c25d8c5080930124022803d006e06c4027805900a214f450490df00de3aa463e8f5b1b8a14e4720810b1eed01be13585e320ba22b412a8211238d0166028804f008a008c77783c11ee5013e022803d0046013c50480511dde3f4c08d81431f5204b473c819f2025013e01e853d00a208ec0248045006e06c40478a0925c2437c027811b0a720a7c03c806f00b2380c0cf8dd680df08cc1fc806f04ad01e6119808f04760a7c7288c4700df09e40ed4059827602a41b18ca7036e3302027cc5f1d9636ac1b182cc8093011401e80370362008c047830d24fe22a48c78a09053e01247778ecb1d523aec6d5842104f20b9425e4049807a00dc0d8808f27c601b2022c0370362008c047804500a201b480c4045a63a00f601b8059008a0ee401f804900fa01440278f9f04823dac5048261007a009c0fe819d1be60b940df93590f1d013e024804500fa023c16a804f03f63d3401e82dc809f0124504918f008a0984027806903fa444c98c87610c4e1e8472d8f6c80d30a84639404f811e06c403686d5078611cc22880690ec2013a034c7570f42396c0cb8e39005612da027d11301fe32aa024c049008a01f402880231dca2df45bf8edd1d623a8401f8493033a08e47708ee705d606849ae404980fa05b401f8051004601240278e6f1cce2dd4723819d047210cc2498e7100d202d473540498272282403c4045809200fc0a28143026a01f40288023008a013c03c8e6f1cce3644723843300de089c174805d04d101e60278051029601e421980a91be5013e0478051053e3dac1c48f4d009e38e2022c049007e05140a1807d00a2023c135808d1be6373413f8261075e0112046c1b1028a02142b585e304d6012401f8143026a01f40288023011e0b940488e6f1cce2ddc7238261075e02341518069088a3982048c03f05ca00ac0d88145010a178c1358049028601f4047814b011a024c52c809114c6034c1ba86d514cd024e5d680231f2e15ac028808f0326058c456844503363f147c64091a3da0f3a046c261075e29645a98ad0810b47cc40e8b64809300fc0a28143026a01f40288023011e3b945be8da116fe3b7475882cd00560b9413f826101522c7c76f84cf088a3b3c024906b058a1d84750875704d6178c19382a308a24934069407d8236021490082cd007e49fc62a803d00463b745bf827123ca36840288ee5054e01c40d8808f02de11141648249058a17f403e8ea0810b09c48f282a700e249fc0288023010a3fe46588df30682009c07e900f0116014409a803f1cde0b941d981f4810b09c48f282a700e249fc0d8808f00da0d040428c231bea480409a803f1b22037c0a58ded0866133c0618dbe80df02343b087570f4206e40374085a4fe021401f839b011b05ec14081b920da1e9461e88a30f020242042c7610f421d5c93f803f03720e6c037407d89c2030a037cc7302a238e202cc0591ed200dc504803f05ce37c202cc0231fee01448058037036201bc12c82631f3a00fc13f8059231e3b8c1d782650ece1ec415a883b03f2029486e8369099e4034212816705f1016603782631f3a09640118ff717b201448058bdb006e32bc5499113200a1d8c05290cb00b241947f2406f9cda47946f880231fee014480580370112003c0188caf00de3b8c2268f9d15be0ff4405881b014901be65780a900463fdc09b922f125e0ff4405881b1ffd00de01b806f211e01f4771808504ca41fc7ce408580de00dc847808504ce47946f880391cda02a40468135034e01f477180231fee2f64028808f0ec21d8c3ab877d21961d2495c8fff016e3f9402482d3195e41fc0d282ca810b00dc037908f00fa3b8c01f805120163da4140808523ca37c4736834502960864048408580de00dc8478f6900fa3b8c01f8259031d01f698b803680f3052c0478051053e0d1409587810eca01e406e8f9e80f3023c04b406f806e423c037405f80be016a037d07f0046023c03c807d00de3e9c5f08be319723fac98b8eed01660ebc028901900be09fc88984150ece455c3d8901b0c4e48c49d782bd20223dc40fc81d1039a133c295831f08f2)))) (q (q (q (ReplayFast.packedGroup 6 0x90c72d84930f46063c865938d20ca064a024c26b00920b0c031824902f60a1c132406380920b0c0fa8273003e4e3408a84030086282414d80fd027a019c4038063057a49cc22a806480cf0b0c0fa829b01fa0b740f983cf123a0484986841f15e1018e89e880702ae11a415e40498c0609ac14f801f009207e40ff81fd01be03ec9c6827b04720aa41e780ab227a201c0998483012e11a44b4404984e609ac00f8603009209ec0b780fb075e018c0338167271a0b9c31281a880cf096483284030ea6019c3f2860702d1018e13d826b04b2007c3d1908321961eac15f862502e64e3483281668093180c135829f04e6007c4a3823306a6259417983af03f6201c02d401f80de007c08d827123ca018a00fc06f0246282416a860304ae06ec036804900f2423c06e81fd007e0b9409d82e3003e0a7c51193b91479048e0a1814500c7018c0c240e3858641fc10c40b9927e32540c4828904fd02de12780d301260a2405c4067808600a41d7916d00cd0256312874c8123097c862408d808e38ac6c88e3901fa0b94001825f139a09c472340518036011c9798317050e1e945b38def0f020c944fc8dec808f00fc010c04700a2320c010907f18d10146010804718d201e4153908f0081011e0108051008d01f69d08bc8808f012402681831e22011c7838427141236cc715917525de0d14054827500363cd413d936d0f4d011e02488a914e5008602381b102da01f4024802f030628243ae803109d202240c68021024605c400d8274804306c401788bd009205b405e804d00422c9c1cf820a80430d3c920824d004101f6657801b19622d245a38c3d027201f46418261075e023463993b104fa32ac17284cf18460b6c0e5408d80fa30f409c8047195206c40f18cab011a327c51681ce811b30f403c81e31956053465485210186023411983f10122081c13740919422136c52b408d8186178c5a48b4703422d3c8ef407d803601e40b681d9239e31cc451817704be086a023ca09036205b4023807900fa320c1d7808d103a0bbc17a832f117a30f418182ff0c763b34020918302ca32ac042814d114629a2046c04700fa320c1d7826118460b9409e816d187a023400d8cb104fa31cc13581e315a232ac055814d018a2962046c04100f101f6023807925c631cc611828d1879011e024804d008e00c40ea4047809205b453981b1005e22f40c1875d008e00c445492ef031a01f41728971075e391c1468f4c80fb0124539801b030637346f98d911b7e075c9d883251bd9018e0dd814100c6012403c81bb04ae01f43bf876f02a200fa03ec1bb007e48e40a5908500de0d140f1824080c7012403c81bb01fa00b406e8063012211542068039007e095c08c80a926d20ae424d876b0abe01bc0fc904b243604c41a2824080c703740248079037603f4046803f04ae046404a806300fa11bc3aa877d210a0d148a08240812b06ec12b80a9007e0464024807901fa052c0b19239029a1dfc825876f0f0e0bec17683af06e20d641b6806d237a09b452e89ad14b6038c5004063812a02da001c2e5027a00ac13081fd01fa001c00181bf0ee200243ac8062800f03f43ca87970ee21d6c8b980070381038e01c81a701c60ccc08f833d228d008e011819085d3008c19142e780460de216ec02306f90b5e01183e685a7008c60842cb8046304a164c0231a210b0e0118c02857b008c6a342bb8046339215ac02319c10abe0118cdc8547008c66542a18046333214dc02319a50a660118cd4850b008c6b442818046357a13fc02319dd09e60118cea84d3008c67d4265804633b2131c02317f5095e0118cf0849f008c67442498046352a121c0231a5d09060118d328473008c603423180463462113c0231809087e0118d16843b008c68d421980462ffa108c0231a4108260118cce840b008c5fe41fb804634520fac0231a0507860118cf883b7008c66f41cd8046338a0ddc02319b106e60118d4e836f008c6c441a5804634f20cfc0231a25066e0118d7c832f008c6b941938046354a0c7c0231ab506260118d04830b008c684417b804634b20b9c0231a7105be0118d0082cf008c6984161804633420abc0231a91053e0118d368297008c6b6413380463032096c0231b0104ae0118d82822b008c6a1410b80462fe207fc0231a7d03ee0118c0081ef008c6c340df8046303a06ec0231a3d036e0118d2881a7008c67f40b9804634aa05ac0231a3902960118d7a812f008c60540938046348a048c0231ad5023e0118d7e811b008c5aa407d8046358a03cc023181101be0118d7080db008c6a2401f836228dc00f881d23e64e4a02cc627058500be0288059005e3cd40248a7311523c1c0c18f11231e3a3401f806d1c564ec4797402f809229cc01f88a9030600bc7a68a091b9a01ae1468e46805f0124539803f231e01640178ee5075e22a47b5875d026a4bbc12c8a0900da37cc737900105ca0d1414289f8805f012453992ef04b200fc02c918f00d6067472d87a30ede1e4c82c8a0900da00bc6d08d91276237b2017c02f00921d7409a92ef04b200fc018804d03060b940df81f900ee457407b8003017211540548115084a39aa035c04914e622a45048dbf009229cc4548e39231e3a8401f805900da3d9491c806b0f060e1c7b3406d809a00c40ea81831f860cdc091406b8092) (ReplayFast.packedGroup 6 0x17e6df8d9100a236ca02dc0090702109c01083af054e05b402d805f27720914986894d123a07f407e8db280bf00241c0816d054e0ebc213805b00be018c50086d50bea25e40e880c722f1018e004838100be05dc05e405f80420a9c02e816d00360d4c1e786d500c615ec1e4835706022efc02f406382da008402e82a706a60e5c1cc835700bf017c4a482ab12c1017e02f836512aa0aac4b6405f8192252a02dc11712ba1b5412290b903ed007e5ba8b9116ce2d1c5be83171739002e1d380ca80130024323863b0c96192432181e4801300fc002882f001209c40c1810f2402046c220843f024a48dc6b084e7001e180404e80cf1f1227a4078903305a2173c9e24009800a24cc504800900620134186918f27c60d2c02f4009a4c200146b08c9507f220bc49f89331412423c1e7805b21524e3421f8441003e017c0058055002632340048063029a044404d82a880c731440fe8e88801304849888009013604440a68c511d9601cc761401f8bba07b414b815b03e2007a02dc82f079e35841fc893f211e08cc21c805b0bba07b4079815b263a4c440f886170996020a02dc005211e20bc6b089331412016a02fc491013d016e21c823307f20f3c220853d0242017c498800900b607cc6518a9e80bf4e9c248931080b73b2c7448ec7062a3a72005c3f9079e397400582cc80970e9c050404987f6142c2204037957e2aec3818abc803f4a2c2fc400780ae001a009c3d500a6059414e80a0801707cc313898880133afc64789e51bb5001e3e083fa800b001c2ee81d10026002c05680050012007c0248037240648042af91f30096086412780930462087407e82f0809705b40b180ad009604f41728a1300b6269c053405b82da46240908a4503e605d42a48a46809705b40b183f9044e09fc64a81fd01fa04dc0a680af054a0ac450e404981f2001a01bc0070bba17e42ee81f101e5007e0038013001603e490183b904560814166818901a603a40b74007800a001c84780da800f001400982cb0016001c0cf80fd0362007c056808505020914986881d0f860bbc17a81a505fe18ec12f835103ce09c40dc81fd075e26f2003c143003e001400982cb001602b4901920101b606e40fe800707820a7c12287c32621001e002819f0502001490081b900260b2c90180db03fa007c170800b004a02b400380850122069200fc0050502001484780db00160b9400f81b904e20e6c02581a4803f001484780db00160b9400982cb054e07f4130801f00260a7c1e2826b14fd007e002811d034a001484780db00260b2c0fe82a700160b94012800901221e5c3ad894904664e3483282848027002c002800925de1d7493f88a904b209cc09a830d0372069406d828100560b940ce80370092007c009834301ee07fc0df878f0f2a420c3e6823f06fe0e0c156835480930eac00292ef061a0a04005827301b60b9445481a50eba04d412c80490abe04243ca87cd06fe0d141344049800a002400592ef04e60c3493f81b9006e0a0406d92bd26a603da01bc0db25de02b48f988bd277201fc2108423033603dc22a8228803f004c07b89730bee02f2009c00922fa25c41d783b1033e153c0db400b801617740e8801314120aba009c00b002608ac50482a08027002c27a816d141203e4186920324020ee408582a302c60a6414d81af02720ebc02e816d029a285c50a8353068a28440fe821e8017001450481cc8013006c0cb4005800a09c491b80130012178c107825104aa0a0c5dd4009803e00240b687c500b5002600f8005141241fc13886031ac220bc0b1823d00120824150829902c20a8c15782bb04be05342d94009800a007c4178d6120fe02e405b8005003e35844178037054e49fc00482e504be002a01bc16f04f2053c14480fe8017001400f8a0920fe09c4187927f263a048402d82e91399002607180fb04c60a34113400580ca01b4033804925de00dc03190ff0c060a7c002821d0486096c02f40058c060a7c002827b04ba002415080d303fa0b9453e87c3158100261d78ac506a6462453e89cb03fa03f41044005805205bc0b0821f01fa04f40fe826105ca001c0018005037e0f7c004800b166501b6024908c80cf178c024837a806f01248f2806300924bbc3018037040a423c1e082d7053e03ec02fc27b12ad00de031804925de007c01b805f01be189411392e1047215fc20081bd01f6443c119821905ae20aa01bc06300924bbc11383af021604f430180670072077c96b80fb0d8a098c13d825d006d019e031804925de089c1d7810b027a086416b82e504c609f41c080fa80c7018c847823080c70e0403181f502f6012497782c307f2019414d831704c9019602491e480c705ec02492ef0586007c1fc8065022a0994143938d04910126024806300ce463c161406784e6018c118801f009209ac0b68065022a3d1402d4065827e0a6c0bd83f900860b141324063803e012409f816d04e609ac12c805b2486448c7a2806300ca019c07d8173012a059a033c19d1cb61e8c3c9905901be076c01381fd05ca0242032c21f0432146421e80b480c70874121818f062a064a024c01f00924d4c00f931d00bd0126301826b053e09cc00f804901a608c410e821f04320ebc13d896506a60f3c4a3913d1636024c9c68807016a3e1c108404984d6007c02483f9044e)) (q (ReplayFast.packedGroup 6 0x14604b8ca9190a32e41c0908f001231d4635825d033a20bc5048cbd184a30fc1d882e5009f04ec1a283770f8d012e29c8159007b0014037402d9636112a012c59900ba080c0128121004e00f40168431052626fa016c203007a0094013805d02421664027802d0ac6270c84389c9081e26fc216925b009627142d189c68097470c4ed84db088100f62b1804b004a013c02e8599036208cc087802d004e0484207803d207201741298441087e136c21693a7039620841fd85df090a2d7201ec121007a27c4220842d09ce496c160860080970094013805d0095013e04782bb081607ec2b1833f127d00b601382030362166402e804b0ac60484004802d24020f3c8f9808b046626f44dd85f70469012e0d885630242012a013c05d004e03f40828dfe809716640948924807b048421882931dce04344f8402d810e022c007809f12a20b04119402781823bc2012c02524c23fea012c02502860aec043800f0116027c13b8027033a371c1358e0a804f09642b18203004e070c3c78e0b210646bc1358dc6804b158c2088203004e1a92001c12b0096118401e8f43005a330c001902104062824702802525c63de449f8e7f033a097c09d82e5037e0ddc3c7404b807a3d0c0168cc3000640841018a091c0a04ac153823300963be44f280e7023e0ce44a683af00a1012e5048e051cfe012c09d8050809724fc01e8f43000640842b18a091c0a39fc054826103d6012c22a901480972824702812b1cfe02a4801803d1e8600b466180032042080c0128f451fde010c2b180950946409c3f68f788007000c7f7938d2005000e0258ef9007a3d0c0168cc31412381480180432152405422a804f08c2000c028c0092049013e01e8f431412381409592e31cfe0b1c7bc404ba4c2400a01ed08f204900b6812802d211e3d0a016d00302562824702804b0842405422a902526a6408401e8fef080200b40c184610ac60f8c3f1879705160022025d00302562fb45f5803101dd00f69c59002806f0014169402f808e10fc023931d04c6011c0178c37105e31241fe816d187e11042958c41006e105461d803d013e028401d8053028e03140b591e9059e1fac2e487fd0c3e140c623403d987e011c0178c37088214ac620816d04c620bc01b8415187611a41168c49051e4d0462386dd132900de6208c3f1892098c621842d274e1a3c92d92ff019e4d0462383030c461b743538b34805f3114153804702da423c5048009105e30cc60a83af079e0b940178c430466158c0ff8a9523e62a82017cb3b05ee107c20a8c3b187e311c131882f1ac23124620822d0c4e1b74234803c8057480491b81872269006662a8441005e31540158c590032317c102803725c2152420f8c5318c20dac62d8b310b2a37749a740378056316400c8c5f18aa00dc36e804a806f315c28e8c550056316401b8c5b271a314c23484fd18ae00ac62c8c5d18aa147401b8c5b271a314c234802f040a08b41fe801918be1fec3a491e90076150c630803d0c4e313c0a491cd1896013c626403798ae315400c8c5f00563164102803718a6496c4108277028e14043ff88230c1e188c025c82f18c100de23481b507d100be21f8c548057358462a401998ba00644178c54803307a400c820503da056c2aa8c61021e313c2ee8b3f167a464417b84d323360adc62d82010cd6312c1198629014607fc0658036803307a41668205021e313c2ee8019189a2cf42fc81d30636318405f82f718b631441e78629068a0ec458040198bd200640e88c588033081427a82952766028400c805325420592011c6f902be012a010d3170f7d007e5048001a11e000200dc0a9005a3efc05d40018702002400f802100360b347468ea1023200b497982e504be0b143d1876f0f260c9c0008451005e315200dc0210702008c78380091c560d1409d801b1e6a43fc08d82591e222bec9334023804200241c080231c7204ec5ce8ba105ca00140a18159231e046c6398f4d03fa031c7b68e73162e22f41198a2480470084015800905ca0e0400d8143231e046c03580231cde03a46584023833a097c83087a30f2606fc1f881fd168e06040344021803e0e040048da11b7e03546c88db325e6097c3d187930236373482c8def070236fc00d8df3023637345b38005028605640c08ded00b237d200fc3810012018c02d806504e201cc03680090036007c01180050702016c0329237001e1154010936d1089008603980090702016c032827100c638e4715808d04be026200fc0730012006c1c0805b00ca09c4033816d00c6008402e801f22ea0d0402f833700a238e47158e7104be0ecc4e840738012006c1c0805b00ca09c4033816d0042017400f9175261a04841a0833700be014471c8e2b1ce2097c17283b315a1014600d80511e6a3cdc1448f2e80a302a401081510ed6412c90c80511ec9019e004838102da008402e801f00ce43941a0812080cf0024122838100b601940b680630042017400f917500ce01b66df8d911b660d1412f8177139d019e00480671c7238ac12f83cc80cf001491b800f0012019c783834502ee246a033c0a90756008400d815105ca1dac3b789cd20961e2c12f921917423d94196815d013a05dc98f8125077e051c4ec86f922f205f44ef871113c101960108f111e9a391c18b8dcc80c7008402e810d01fa) (ReplayFast.packedGroup 6 0x16c930882f015e27a400e402d808e003c05086150b16029403891de801f011c027801f2672001c0078007003e011c504804f2672017402280cf01920484094805d00c200b44e14059808e028430a801f0882022c26d89da808b007c9708046801f02fc02c4007808e007c9708057003e001c023938d001e14ac9308067271a016c070804480cf007c0038047271a49842ee8066800f001c023938d003d01a621f801e800f011c00f92e1000e011c00f80a100d21854220806b0a8a007a035c04700b6007c02783fb009202ac04f807100be4d32034c01f088215140038067803e011c2208049009e02ac02d805f105e07c4057807300f90126024805b0a0e276a024c0a100b6013c30a8048800f4504023801f014e104c02d8007040e276c10b8b5d0881008e184802280af110400f4047941201a40338057011a007c201805d105e02bc9308d61011e0324090808700160334291804680af007c034806d015e015c854809080af01a40338057010a026402e806a80af188c3a68099211e015a036c4b5003d01ae00f807105ee4f12034c06900d6007c6b0801f01720252035c06900d6007c6b0809c80d701ac0818455005202ec05a406b80d6040c3b8875908dd01ae034801f1ac201aa034c07f003e01b4930806880db01fc00f8093215201b4110809a812701749e2801e80ff007c021840300ba3ca4067809301b21d543be9239278a007c854807e819f498400f4093803e024c05cd0a902a501f6353801c80ab0154028402b886e06840158440806f072c0f685e3019d007e00f8040802702e419d807c801b00dc6fb4005801a004c0024007801a001c002402380460012067c00d07aa0012010c00d004103361168004819700340d640c9801a062a062c0cf0009030600681f2817f003406640bd801a2dea05cc329000902de1488004816b00341fc40af801a1182056c7ed000902ae98f800481534b3400240a7801a24c40024041800a003402040a5a7420012051d3a70009028692d8004813f0a5c002409d801a392a02ac0550009026e0068e44813300346ea4097801a3eca04ac00d1f45024e0068eb2812300346e9408f801a366a046c00d1b9d021e0068dd0810b00346eb4081801a0a7203fc00d1c9101f600683c880f300341e74073801a0f42037c00d04e901b60068f8e80d700347c84069801a3aba033c00d1b950196006823680c70034117404d809a0012030c00d046501660068f1680af00346d74053813a0012028c09f0009013e02b8004809724744c08061129900b60068b1b005a3eca01fc005001a0c4c02983d48077001402a84c0801700140b5800b0141003e00292cd2552496c410820709310036002800d001e0a3c050803f25fe060c21f84411ac220bc01d93c4801f0014006804b090e358400792e320fe28240c18019105e49840598075009e01447418e091dfe03448164051800a00349308a0920fe4b8c007804b090e3584059804f0306048400c8075105e01447058e851e023d1c18b8f7e80a300140bb80b306d6292c36e8a0b13ce014455a8a0f07660d944f589e106524202022c00500ae2084067804501e240ca025c00d001e012a027c005030600647008f751cf63d0418b8ef4801f0014971907f1412003a025d31d000a282483f92e31e7639dc7b88dfb051a02ca022cf89038a00aa01fc00524d20a9c0388113009611048a1804e807700ec2e485e68077001404f82cf0142014c062400da0fe007c006803f000a4b8c0c180191cda3da479980e9027e37c2006c03f20fe003400292e300b239b477188210272051c106400d800a0034153807125c627dc97f8107007600fc7368f691e660b14504804480bf0c0c1d6405b90420012006c00500fa00341118bde80b30854002404f800a049497f828f0142179c2c986470bca4e02023c04308d203b4501870b140d00f605e85f5025d00de6b08dea805f249c48e82b3122500ae0f885f8800b282401580050592498401e402b800a0ad4017802b006e0014096822103c100de00280a4805f00bc01e808125c200f2017d3e3007900ae6b0803c803b032c0414019805e007400c8c8b006e423c6328009141230741c08c3718e204ec0548345058a067412f803b013e027413b8147132e08fa00ec01f195d006601b92e3141241fc00c800f80121104138923700563584417830f001e05dc00e89e90139006683f8a09006e4b8c0178c6f185631ec4179261033a011c6648c4500320b9412f83b3009d01460f881d30db1007604584e70039011e1e983f8805f016484780390112099c63d805900720224133931302860064023817700a200bc84782a701660ebc25a834508ad016602c8051263a31a2028c05100b2423c6348c6b0012282460c838118661154631926102760d1400c81550035014602880590989014600c8047054e2824090882f079e01441098c2b0202247202cc059195e016c9308c5c80b70164657843f141200dc98e8caf105e33240b683fd185632e4090819508aa358465f805b198a1054652822d08d2248a02dc1ab036501661538059003e08ec004882f02ee498400c83cf075e4614017405983622824000926100122824000882f070230d460d813b16860a9c00c83cf00b20bdc07c82330d4101665048001105e0e0463f8c1b186a31f41448d6118ed))) (q (q (ReplayFast.packedGroup 5 0x14f427a800524c23bf421f908f1412028c74c80250039001600f926100ae150c5c5893f00f214f4008801723fa00ac1c08177007a072a000c01f08821b5426c84e7005e001449f8001003e49840e580c3002a01e42fa802d277a417c8cc8366800314f40248000800b00bc002853d018d001626c80c3005e13640f686d5006649840e580150bea00b482f830105fe0012019c0c7005f14ac00f402da1fe015c00b86d520e248242a8843f005300fc05180c4802f01a400f882f00220bdc20a90a924c200a4220852b019a00b436b84d909c607c406180150bea175401d8037002e113c1888004805b004417b800f21520e04295926100f20dac0418003019a05dc03c8083127e147402381dd038e05fc01682b301820664198803b211e0182016c987131e261430284fb203a47147f840298052007c008841505ee2c6402a859680531a2432785df003e00ac0e5401d80a600c4044802d018900668a0801880231104930830b0a56004402680c480230bf418392610a8601cc320931d0d4614ac038830b05b20b7c02e802917022f941da801d09ce138c00880b116d500a698e92610a860c1c295864b0df60bf403986410d4600a407a8b8880534c749308543060e14ac32586fb00520bf4185805d00e619043518e9300e2041407a800317722f3c0548415007200ba008c01101ae017401940398076018a010c0190081006e003894d123a012c0fe841f0751006601080450072423400d804d0032014c055802d1ac2059200dc021141202cc05c806500ea006c027882f00f1006e03a80b31b520b3455a8eed08aa006a027c007075e2472022c0211412013c03780890062001c03590a9163601144a2406b809e019403a891480b3019403a8912809f09640448031000e013c12e80b2809f09640448031000e42341a68f0a805b0c0c07580e503de00b40e480ca806b0c0417f8080803300d402c804f0031019e026805080bb0174093406580ba0482031c05d00c9018602e8062808b01740304019808a0062016c02d003101661128018809f108c00c403180620062019c033003100d601a8018809b013400c401d8e02007200dc13b0035008e011836a809342ec00f4045809a01ea016c04d00ed003e9a98018800f033c0038045008e013c00f80ab0142016c6b0882f271a1104057800f07f6470c84981f10c7a031434f80bd0039003e0788164800f011c003804f003e4ce4007804500b60fec10381ed012e017402480f108fe05e403085a7003e011c0279339008a012402d800f07f603c423f863f105e1a7a007c02d000e011c027801f2672162c2bb866b00b2003c2fb80490156) (ReplayFast.packedGroup 3 0x13403380530496091c0e881ef0189000600f800302da000421f931d211e28246b0882f00f203040028017001e1744032801a800b002421f816d0146005400e802700ca013a001c001000a0044009801f24c24c746b0882f001601e400190870105004e00f8001248e2d940089261087e4c746b080288023000400b80110bf2007c930908f00264ccc0124011802e172c03440058002007c0088005002e1a1401585b1039500ae00f800500ae150c29e801723fa498403c80258bc600240bb803c800b001400f926100ae150c03c853d09ea000400ac43f0016028c0418051150e1a9c26585e30069001602b801f0a86)) (q (ReplayFast.packedGroup 2 0x1c06780031412019400240078002033c0018007081a3bb2003c001019e00340018007003e008450480191d2a02dc02d8d6103fa017c0308058801b282406782cd0006001c00f800100323b5c6d480b300ea3a5402181a2801703f4082800c801320bc00f400580f2030448e4003819e000401080310112) (ReplayFast.packedGroup 1 0x2010498e8009019e01e400380c1000600040108a09000a02b4013800b0046263c36e848a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27961 : (runProg 6 (evenMask 217) (s27961,get4 s27961 0) p27961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h77 h94 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s27961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7810 u40 40),(R u1 Z3 1)⟩,⟨Z1003,Z5029,Z1003,Z1003⟩,⟨(R u34 Z1821 34),Z6735,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7284 u54 54),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z193 u72 72),Z4068,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1164,Z5315,Z1164,Z1164⟩,⟨Z2220,(R Z6818 u94 94),Z2220,Z2220⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7392 u54 54) u77 77),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z578,Z4704,Z578,Z578⟩,⟨(R u91 Z1380 91),(R Z5659 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7069,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3264,(R Z7487 u54 54),Z3264,Z3264⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4849 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1524,Z6322,Z1524,Z1524⟩,⟨Z2616,(R Z7164 u54 54),Z2616,Z2616⟩,⟨Z3446,(R Z7634 u94 94),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,Z7845,(R (R u65 Z34 65) u69 69)⟩,⟨Z1029,Z5073,Z1029,Z1029⟩,⟨Z1862,Z6755,Z1862,Z1862⟩,⟨(R Z2858 u103 103),(R Z7305 u77 77),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z4300 u120 120),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1198,Z5367,Z1198,Z1198⟩,⟨Z2242,Z6849,Z2242,Z2242⟩,⟨Z3100,(R Z7415 u40 40),Z3100,Z3100⟩⟩,⟨⟨Z613,(R (R Z4742 u8 8) u72 72),Z613,Z613⟩,⟨(R u27 Z1398 27),(R Z5813 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2442,Z7088,Z2442,Z2442⟩,⟨Z3281,(R Z7518 u94 94),Z3281,Z3281⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4901 u8 8) u72 72),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1591 91),(R Z6420 u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,(R Z7194 u40 40),Z2651,Z2651⟩,⟨Z3519,(R Z7666 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5104,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z6774 u77 77),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2934 121),(R Z7330 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z484,Z4504,Z484,Z484⟩,⟨Z1228,Z5418,Z1228,Z1228⟩,⟨Z2268,Z6876,Z2268,Z2268⟩,⟨(R u121 Z3150 121),(R (R Z7436 u40 40) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4777 u8 8) u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1430 91),Z5974,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 Z2474 110),(R Z7107 u94 94),(R u110 Z2474 110),(R u110 Z2474 110)⟩,⟨(R Z3316 u120 120),(R Z7558 u54 54),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z905,Z4943,Z905,Z905⟩,⟨Z1642,(R Z6506 u94 94),Z1642,Z1642⟩,⟨Z2676,Z7223,Z2676,Z2676⟩,⟨Z3578,(R (R Z7705 u40 40) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3992 u8 8) u72 72),Z161,Z161⟩,⟨Z1106,Z5225,Z1106,Z1106⟩,⟨(R u110 Z2162 110),Z6792,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u57 Z2952 57),(R (R Z7362 u40 40) u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z534,Z4616,Z534,Z534⟩,⟨Z1307,Z5511,Z1307,Z1307⟩,⟨(R u110 Z2365 110),(R Z7050 u54 54),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3225,(R Z7464 u40 40),Z3225,Z3225⟩⟩,⟨⟨(R Z771 u77 77),(R (R Z4813 u8 8) u72 72),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1505,Z6178,Z1505,Z1505⟩,⟨(R u34 Z2551 34),(R Z7127 u94 94),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3384,(R Z7602 u54 54),Z3384,Z3384⟩⟩,⟨⟨Z935,Z4990,Z935,Z935⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z6642 u54 54),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u101 Z2734 101),(R Z7243 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3637,(R Z7771 u40 40),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R Z7814 u40 40),(R u1 Z10 1)⟩,⟨Z1012,Z5039,Z1012,Z1012⟩,⟨Z1828,(R Z6740 u40 40),Z1828,Z1828⟩,⟨Z2815,(R Z7290 u54 54),Z2815,Z2815⟩⟩,⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z4096,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1180,Z5322,Z1180,Z1180⟩,⟨Z2224,Z6825,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7400 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z589,(R Z4720 u120 120),Z589,Z589⟩,⟨(R u91 Z1384 91),(R Z5747 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R Z7074 u40 40),Z2414,Z2414⟩,⟨Z3268,Z7497,Z3268,Z3268⟩⟩,⟨⟨Z809,(R (R (R Z4855 u8 8) u72 72) u120 120),Z809,Z809⟩,⟨(R u27 Z1558 27),Z6346,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,Z7172,Z2630,Z2630⟩,⟨Z3470,(R (R Z7640 u54 54) u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3829,(R Z7849 u54 54),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1033,Z5077,Z1033,Z1033⟩,⟨(R Z1866 u98 98),Z6760,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2877,(R Z7311 u77 77),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z411 1),Z4388,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1206,Z5376,Z1206,Z1206⟩,⟨Z2251,(R Z6856 u40 40),Z2251,Z2251⟩,⟨Z3105,Z7421,Z3105,Z3105⟩⟩,⟨⟨Z617,(R (R Z4748 u8 8) u72 72),Z617,Z617⟩,⟨(R u27 Z1402 27),(R Z5853 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2462 110),Z7093,(R u110 Z2462 110),(R u110 Z2462 110)⟩,⟨Z3293,Z7535,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z866 65),Z4910,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z6458,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2655,(R Z7199 u54 54),Z2655,Z2655⟩,⟨Z3525,Z7671,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1070,Z5127,Z1070,Z1070⟩,⟨(R u121 Z2093 121),(R Z6778 u77 77),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),(R Z7336 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z499,Z4524,Z499,Z499⟩,⟨(R Z1249 u120 120),Z5422,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2272,(R Z6882 u54 54),Z2272,Z2272⟩,⟨(R Z3181 u46 46),(R (R Z7441 u54 54) u94 94),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z725,(R (R Z4786 u8 8) u72 72),Z725,Z725⟩,⟨Z1461,(R Z6000 u40 40),Z1461,Z1461⟩,⟨Z2478,Z7113,Z2478,Z2478⟩,⟨Z3323,(R Z7567 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z910,Z4949,Z910,Z910⟩,⟨(R Z1653 u94 94),(R Z6572 u40 40),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2683,(R Z7227 u94 94),Z2683,Z2683⟩,⟨Z3599,(R (R Z7710 u40 40) u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4008 u8 8) u72 72),Z165,Z165⟩,⟨Z1128,Z5247,Z1128,Z1128⟩,⟨Z2175,(R Z6798 u40 40),Z2175,Z2175⟩,⟨(R u121 Z2973 121),(R (R Z7372 u40 40) u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4640,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1330,Z5548,Z1330,Z1330⟩,⟨(R u110 Z2374 110),(R Z7054 u77 77),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3239,Z7469,Z3239,Z3239⟩⟩,⟨⟨Z775,(R (R Z4818 u8 8) u72 72),Z775,Z775⟩,⟨Z1509,(R Z6204 u40 40),Z1509,Z1509⟩,⟨Z2574,Z7143,Z2574,Z2574⟩,⟨Z3390,(R (R Z7609 u40 40) u54 54),Z3390,Z3390⟩⟩,⟨⟨(R u27 Z954 27),Z5003,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6684,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u101 Z2742 101),(R Z7262 u54 54),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3645,Z7778,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7824 u54 54),(R u65 Z21 65)⟩,⟨Z1016,Z5057,Z1016,Z1016⟩,⟨Z1838,(R Z6745 u54 54),Z1838,Z1838⟩,⟨(R Z2831 u39 39),(R Z7295 u77 77),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4152,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1186,Z5330,Z1186,Z1186⟩,⟨Z2230,(R (R Z6831 u40 40) u94 94),Z2230,Z2230⟩,⟨Z3073,Z7406,Z3073,Z3073⟩⟩,⟨⟨Z604,(R (R Z4734 u8 8) u72 72),Z604,Z604⟩,⟨(R u91 Z1389 91),Z5751,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z7079 u54 54),Z2427,Z2427⟩,⟨Z3272,(R Z7504 u40 40),Z3272,Z3272⟩⟩,⟨⟨Z822,(R (R Z4859 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1566 27),(R Z6370 u40 40),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2642,(R (R Z7180 u40 40) u77 77),Z2642,Z2642⟩,⟨Z3489,Z7655,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3841,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1037,Z5085,Z1037,Z1037⟩,⟨(R Z1870 u98 98),(R Z6764 u77 77),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7316 u77 77),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z471,Z4424,Z471,Z471⟩,⟨Z1216,Z5403,Z1216,Z1216⟩,⟨Z2258,(R Z6861 u40 40),Z2258,Z2258⟩,⟨(R u121 Z3132 121),(R Z7426 u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4756 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1422 91),(R Z5865 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2466,Z7098,Z2466,Z2466⟩,⟨Z3300,(R Z7542 u40 40),Z3300,Z3300⟩⟩,⟨⟨Z883,Z4926,Z883,Z883⟩,⟨Z1621,Z6474,Z1621,Z1621⟩,⟨Z2660,(R Z7204 u94 94),Z2660,Z2660⟩,⟨Z3550,Z7681,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u69 69),Z5159,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2117,(R Z6782 u94 94),Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R Z7341 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z507,(R Z4576 u120 120),Z507,Z507⟩,⟨(R (R Z1253 u72 72) u120 120),Z5432,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7040,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3195,Z7454,Z3195,Z3195⟩⟩,⟨⟨Z734,(R (R Z4793 u8 8) u72 72),Z734,Z734⟩,⟨(R Z1495 u94 94),(R Z6018 u54 54),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2486,Z7117,Z2486,Z2486⟩,⟨Z3341,Z7574,Z3341,Z3341⟩⟩,⟨⟨Z922,Z4955,Z922,Z922⟩,⟨Z1657,(R Z6602 u40 40),Z1657,Z1657⟩,⟨Z2693,Z7233,Z2693,Z2693⟩,⟨Z3611,(R (R Z7715 u54 54) u94 94),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4024 u8 8) u72 72),Z177,Z177⟩,⟨(R u70 Z1137 70),Z5262,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2197,Z6806,Z2197,Z2197⟩,⟨(R u121 Z2977 121),(R (R Z7376 u40 40) u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4668,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1355 u94 94),Z5598,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R (R Z7060 u40 40) u77 77),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3246,Z7473,Z3246,Z3246⟩⟩,⟨⟨Z783,(R (R Z4827 u8 8) u72 72),Z783,Z783⟩,⟨Z1513,(R Z6246 u77 77),Z1513,Z1513⟩,⟨Z2585,(R (R Z7149 u40 40) u54 54),Z2585,Z2585⟩,⟨Z3417,(R Z7615 u54 54),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z971 91),Z5015,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1811,Z6694,Z1811,Z1811⟩,⟨Z2784,(R (R Z7269 u40 40) u54 54),Z2784,Z2784⟩,⟨Z3704,Z7796,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7830 u54 54),(R u65 Z26 65)⟩,⟨Z1025,Z5063,Z1025,Z1025⟩,⟨Z1852,Z6750,Z1852,Z1852⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7300 u77 77),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4204,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1194,Z5352,Z1194,Z1194⟩,⟨Z2235,(R (R Z6836 u54 54) u94 94),Z2235,Z2235⟩,⟨Z3077,Z7410,Z3077,Z3077⟩⟩,⟨⟨Z609,(R (R Z4738 u8 8) u72 72),Z609,Z609⟩,⟨(R u91 Z1393 91),(R Z5783 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),Z7083,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3277,Z7511,Z3277,Z3277⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),(R Z6390 u54 54),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,Z7189,Z2647,Z2647⟩,⟨Z3508,(R Z7662 u40 40),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3860,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1041,Z5090,Z1041,Z1041⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6768 u77 77) u94 94),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u57 Z2929 57),(R (R Z7324 u40 40) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z480,Z4464,Z480,Z480⟩,⟨(R Z1224 u8 8),Z5409,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2264,(R Z6866 u54 54),Z2264,Z2264⟩,⟨(R u121 Z3142 121),(R Z7431 u54 54),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z674,(R (R Z4769 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1426 91),Z5962,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2470,Z7103,Z2470,Z2470⟩,⟨Z3309,Z7548,Z3309,Z3309⟩⟩,⟨⟨Z896,Z4937,Z896,Z896⟩,⟨Z1628,(R (R Z6501 u40 40) u94 94),Z1628,Z1628⟩,⟨Z2665,(R Z7212 u54 54),Z2665,Z2665⟩,⟨Z3568,(R Z7686 u54 54),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3976 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5209,Z1095,Z1095⟩,⟨(R u110 Z2144 110),Z6788,(R u110 Z2144 110),(R u110 Z2144 110)⟩,⟨(R u57 Z2948 57),(R (R Z7348 u77 77) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z511,Z4596,Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5452,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2358 110),(R Z7045 u40 40),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R Z3206 u94 94),Z7459,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z759,(R (R Z4800 u8 8) u72 72),Z759,Z759⟩,⟨Z1501,Z6142,Z1501,Z1501⟩,⟨(R u121 Z2525 121),(R Z7123 u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3355,(R (R Z7585 u54 54) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z931,Z4979,Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6618 u40 40) u54 54),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2698 u120 120),Z7237,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3619,(R (R Z7727 u54 54) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4040 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1151,Z5301,Z1151,Z1151⟩,⟨Z2207,Z6814,Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7381 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z566,Z4688,Z566,Z566⟩,⟨(R u27 Z1371 27),Z5607,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2392,(R (R Z7065 u54 54) u77 77),Z2392,Z2392⟩,⟨Z3259,Z7482,Z3259,Z3259⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4838 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1518,(R Z6266 u77 77),Z1518,Z1518⟩,⟨(R Z2592 u98 98),Z7154,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3439,Z7626,Z3439,Z3439⟩⟩,⟨⟨Z989,Z5022,Z989,Z989⟩,⟨Z1815,Z6731,Z1815,Z1815⟩,⟨(R (R Z2800 u102 102) u120 120),Z7274,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3752,(R Z7801 u40 40),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R Z7811 u40 40),(R u1 Z5 1)⟩,⟨Z1005,(R Z5032 u120 120),Z1005,Z1005⟩,⟨(R u34 Z1822 34),Z6736,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2806,Z7285,Z2806,Z2806⟩⟩,⟨⟨(R u70 Z290 70),Z4072,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1176,Z5316,Z1176,Z1176⟩,⟨Z2221,(R Z6821 u40 40),Z2221,Z2221⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7395 u54 54) u77 77),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z580,Z4708,Z580,Z580⟩,⟨(R u91 Z1381 91),Z5661,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2407 u39 39),Z7070,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3265,Z7489,Z3265,Z3265⟩⟩,⟨⟨Z804,(R (R Z4850 u8 8) u72 72),Z804,Z804⟩,⟨Z1525,Z6324,Z1525,Z1525⟩,⟨Z2621,Z7166,Z2621,Z2621⟩,⟨Z3447,(R (R Z7635 u40 40) u94 94),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R Z7846 u54 54),Z35⟩,⟨Z1030,Z5074,Z1030,Z1030⟩,⟨Z1863,(R Z6756 u40 40),Z1863,Z1863⟩,⟨Z2864,(R Z7306 u77 77),Z2864,Z2864⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4304,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1199,Z5370,Z1199,Z1199⟩,⟨Z2245,Z6852,Z2245,Z2245⟩,⟨Z3101,Z7416,Z3101,Z3101⟩⟩,⟨⟨Z614,(R (R Z4743 u8 8) u72 72),Z614,Z614⟩,⟨(R u27 Z1399 27),Z5820,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,Z7090,Z2445,Z2445⟩,⟨Z3282,(R (R Z7519 u54 54) u94 94),Z3282,Z3282⟩⟩,⟨⟨(R u1 Z849 1),(R (R Z4902 u8 8) u72 72),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1592 91),Z6422,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2652,Z7195,Z2652,Z2652⟩,⟨Z3521,Z7668,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5115,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z6775 u77 77),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u121 Z2935 121),(R (R Z7332 u77 77) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z485,Z4508,Z485,Z485⟩,⟨Z1229,Z5419,Z1229,Z1229⟩,⟨Z2269,Z6877,Z2269,Z2269⟩,⟨Z3155,(R Z7437 u94 94),Z3155,Z3155⟩⟩,⟨⟨(R u110 (R u70 Z712 70) 110),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u110 (R u70 Z712 70) 110),(R u110 (R u70 Z712 70) 110)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u110 Z2475 110),Z7109,(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨Z3317,Z7560,Z3317,Z3317⟩⟩,⟨⟨Z906,Z4946,Z906,Z906⟩,⟨Z1649,(R Z6530 u94 94),Z1649,Z1649⟩,⟨Z2677,(R Z7224 u54 54),Z2677,Z2677⟩,⟨Z3579,(R (R Z7707 u40 40) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3996 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u70 Z1124 70),Z5236,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z2167 u98 98),Z6793,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z2953 57),(R Z7366 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4620,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1321,(R Z5538 u120 120),Z1321,Z1321⟩,⟨(R u110 Z2367 110),Z7051,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3233,(R (R Z7465 u40 40) u54 54),Z3233,Z3233⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z4814 u8 8) u72 72),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1506,Z6182,Z1506,Z1506⟩,⟨(R u34 Z2557 34),(R Z7137 u40 40),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3385,(R Z7605 u40 40),Z3385,Z3385⟩⟩,⟨⟨Z936,Z4993,Z936,Z936⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6644 u54 54),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u101 Z2736 101),(R (R Z7245 u54 54) u94 94),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3639,(R Z7772 u40 40),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R (R Z7815 u40 40) u54 54),(R u1 Z15 1)⟩,⟨Z1013,Z5041,Z1013,Z1013⟩,⟨(R u34 Z1832 34),Z6741,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2824,(R Z7291 u54 54),Z2824,Z2824⟩⟩,⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R Z4108 u120 120),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1181,(R Z5323 u120 120),Z1181,Z1181⟩,⟨Z2226,(R Z6826 u54 54),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7402,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z596,Z4724,Z596,Z596⟩,⟨(R u91 Z1385 91),(R Z5748 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z7075,Z2415,Z2415⟩,⟨Z3269,(R Z7498 u54 54),Z3269,Z3269⟩⟩,⟨⟨Z810,(R (R Z4856 u8 8) u72 72),Z810,Z810⟩,⟨(R u27 Z1559 27),Z6348,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2632,(R Z7173 u77 77),Z2632,Z2632⟩,⟨Z3471,(R Z7641 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7850 u54 54),(R u1 Z43 1)⟩,⟨Z1034,Z5078,Z1034,Z1034⟩,⟨(R Z1867 u98 98),(R Z6761 u54 54),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7312 u40 40) u77 77),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R Z455 u77 77),Z4392,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1208,(R Z5378 u120 120),Z1208,Z1208⟩,⟨Z2254,(R Z6858 u40 40),Z2254,Z2254⟩,⟨(R u57 Z3106 57),Z7422,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4749 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1403 27),Z5854,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2463 110),Z7094,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3294,(R Z7536 u54 54),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z868 65),Z4921,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1606,(R Z6462 u40 40),Z1606,Z1606⟩,⟨Z2656,Z7200,Z2656,Z2656⟩,⟨Z3545,Z7672,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1072,Z5139,Z1072,Z1072⟩,⟨(R u121 Z2102 121),Z6779,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),(R Z7338 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z501,(R Z4540 u120 120),Z501,Z501⟩,⟨(R (R Z1250 u72 72) u120 120),Z5424,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2274,(R Z7037 u77 77),Z2274,Z2274⟩,⟨Z3186,(R Z7442 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z726,(R (R Z4787 u8 8) u72 72),Z726,Z726⟩,⟨Z1467,Z6002,Z1467,Z1467⟩,⟨Z2479,Z7114,Z2479,Z2479⟩,⟨Z3325,Z7569,Z3325,Z3325⟩⟩,⟨⟨Z914,Z4952,Z914,Z914⟩,⟨(R Z1654 u94 94),Z6588,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2687,Z7229,Z2687,Z2687⟩,⟨Z3601,(R (R Z7711 u40 40) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4012 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u70 Z1131 70),Z5252,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2188,Z6799,Z2188,Z2188⟩,⟨(R u121 Z2974 121),(R (R Z7373 u40 40) u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4644,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1331,(R Z5583 u120 120),Z1331,Z1331⟩,⟨(R u110 (R Z2376 u102 102) 110),(R Z7055 u77 77),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3240,Z7470,Z3240,Z3240⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1510,Z6206,Z1510,Z1510⟩,⟨Z2578,(R Z7145 u40 40),Z2578,Z2578⟩,⟨Z3412,(R Z7610 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u91 Z964 91),Z5011,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6686,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u101 Z2745 101),(R Z7265 u40 40),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3647,(R Z7779 u54 54),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7825,(R u65 Z22 65)⟩,⟨Z1018,Z5060,Z1018,Z1018⟩,⟨Z1849,Z6746,Z1849,Z1849⟩,⟨Z2843,(R (R Z7296 u77 77) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4176 u120 120),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1188,Z5334,Z1188,Z1188⟩,⟨Z2231,(R Z6832 u94 94),Z2231,Z2231⟩,⟨Z3074,Z7407,Z3074,Z3074⟩⟩,⟨⟨Z605,(R (R Z4735 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1390 91),Z5774,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z7080,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3273,Z7505,Z3273,Z3273⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4863 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1571 27),(R Z6371 u40 40),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R Z7181 u77 77),Z2644,Z2644⟩,⟨Z3491,(R Z7657 u54 54),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z5086,Z1038,Z1038⟩,⟨(R u101 Z1898 101),(R Z6765 u77 77),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),(R (R Z7317 u54 54) u77 77),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z472,Z4428,Z472,Z472⟩,⟨Z1219,(R Z5404 u120 120),Z1219,Z1219⟩,⟨Z2259,(R Z6862 u40 40),Z2259,Z2259⟩,⟨(R u121 Z3136 121),Z7427,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z4757 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u91 Z1423 91),(R Z5869 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2467,(R Z7099 u40 40),Z2467,Z2467⟩,⟨Z3302,(R (R Z7543 u40 40) u54 54),Z3302,Z3302⟩⟩,⟨⟨Z885,Z4927,Z885,Z885⟩,⟨Z1622,Z6478,Z1622,Z1622⟩,⟨Z2661,(R Z7207 u40 40),Z2661,Z2661⟩,⟨Z3563,(R Z7682 u54 54),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1092 u69 69),(R Z5189 u120 120),(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u34 Z2126 34),Z6784,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2945 121),(R Z7342 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z508,Z4584,Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5441,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7041,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u110 Z3196 110),Z7456,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z739,(R (R (R Z4795 u8 8) u72 72) u120 120),Z739,Z739⟩,⟨(R (R Z1496 u77 77) u94 94),Z6102,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u57 Z2490 57),(R Z7119 u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,(R Z7575 u54 54),Z3351,Z3351⟩⟩,⟨⟨Z924,Z4957,Z924,Z924⟩,⟨(R Z1658 u94 94),(R Z6604 u40 40),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2694 u120 120),Z7234,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3613,(R Z7716 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4028 u8 8) u72 72),Z183,Z183⟩,⟨(R u70 Z1140 70),Z5275,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2198,(R Z6810 u40 40),Z2198,Z2198⟩,⟨(R u121 Z2978 121),(R Z7378 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4676,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1356 u94 94),Z5599,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z7061 u77 77),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3247,Z7479,Z3247,Z3247⟩⟩,⟨⟨Z784,(R (R Z4832 u8 8) u72 72),Z784,Z784⟩,⟨Z1514,(R Z6248 u77 77),Z1514,Z1514⟩,⟨(R Z2588 u98 98),(R Z7150 u40 40),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3418,Z7616,Z3418,Z3418⟩⟩,⟨⟨(R u91 Z973 91),(R Z5017 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1812 u103 103),Z6696,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2786,(R Z7270 u40 40),Z2786,Z2786⟩,⟨Z3716,(R Z7798 u40 40),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7831 u54 54),(R u65 Z27 65)⟩,⟨Z1026,Z5067,Z1026,Z1026⟩,⟨Z1853,Z6751,Z1853,Z1853⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7302 u77 77),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z343,Z4208,Z343,Z343⟩,⟨Z1195,Z5353,Z1195,Z1195⟩,⟨Z2236,(R Z6837 u94 94),Z2236,Z2236⟩,⟨Z3095,Z7411,Z3095,Z3095⟩⟩,⟨⟨Z610,(R (R Z4739 u8 8) u72 72),Z610,Z610⟩,⟨(R u27 Z1395 27),Z5789,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2434 u103 103),(R Z7084 u94 94),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3278,(R Z7513 u94 94),Z3278,Z3278⟩⟩,⟨⟨Z830,(R (R (R Z4898 u8 8) u72 72) u120 120),Z830,Z830⟩,⟨(R u91 Z1585 91),Z6402,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2648,Z7190,Z2648,Z2648⟩,⟨Z3509,(R Z7663 u40 40),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1042,Z5091,Z1042,Z1042⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z6770 u77 77),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2931 121),(R Z7327 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z481,Z4468,Z481,Z481⟩,⟨(R Z1225 u8 8),(R Z5412 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2265,Z6867,Z2265,Z2265⟩,⟨(R u121 Z3143 121),Z7432,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z677,(R (R Z4770 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1427 91),(R Z5966 u77 77),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,(R Z7104 u54 54),Z2471,Z2471⟩,⟨(R Z3311 u120 120),(R Z7549 u54 54),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z898,Z4939,Z898,Z898⟩,⟨Z1629,(R (R Z6502 u40 40) u94 94),Z1629,Z1629⟩,⟨Z2670,Z7213,Z2670,Z2670⟩,⟨Z3570,(R (R Z7697 u40 40) u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3980 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5210,Z1096,Z1096⟩,⟨(R u110 Z2150 110),Z6789,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2949 57),(R (R (R Z7350 u54 54) u77 77) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4600,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5460 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2359 110),Z7046,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨Z760,(R (R Z4801 u8 8) u72 72),Z760,Z760⟩,⟨Z1502,(R Z6158 u54 54),Z1502,Z1502⟩,⟨(R u121 Z2529 121),(R Z7124 u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3357,(R Z7586 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z932,Z4980,Z932,Z932⟩,⟨(R u38 (R u34 Z1723 34) 38),(R (R Z6620 u40 40) u54 54),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R Z2699 u120 120),(R Z7239 u94 94),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3620,(R Z7729 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4044 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1152,Z5312,Z1152,Z1152⟩,⟨Z2214,(R Z6815 u54 54),Z2214,Z2214⟩,⟨(R u121 Z2982 121),(R (R Z7389 u54 54) u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z574,Z4692,Z574,Z574⟩,⟨(R u27 Z1377 27),Z5637,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R Z7066 u77 77),Z2401,Z2401⟩,⟨Z3260,(R Z7483 u54 54),Z3260,Z3260⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1519,Z6302,Z1519,Z1519⟩,⟨(R Z2593 u98 98),(R Z7155 u54 54),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3441,(R Z7627 u54 54),Z3441,Z3441⟩⟩,⟨⟨Z992,Z5023,Z992,Z992⟩,⟨(R Z1817 u103 103),(R Z6732 u77 77),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7275 u54 54),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3753,(R Z7802 u40 40),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R (R Z7812 u40 40) u54 54),(R u1 Z6 1)⟩,⟨Z1008,Z5033,Z1008,Z1008⟩,⟨Z1826,(R Z6737 u94 94),Z1826,Z1826⟩,⟨Z2811,Z7286,Z2811,Z2811⟩⟩,⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z4088,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1177,Z5317,Z1177,Z1177⟩,⟨Z2222,Z6822,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7396 u54 54) u77 77),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z583,(R Z4712 u120 120),Z583,Z583⟩,⟨(R u91 Z1382 91),Z5735,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2408 u39 39) u45 45),(R Z7071 u94 94),(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3266,Z7492,Z3266,Z3266⟩⟩,⟨⟨Z806,(R (R Z4851 u8 8) u72 72),Z806,Z806⟩,⟨Z1526,(R Z6338 u54 54),Z1526,Z1526⟩,⟨Z2623,(R Z7167 u54 54),Z2623,Z2623⟩,⟨Z3449,(R Z7636 u94 94),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R Z7847 u54 54),(R u1 Z37 1)⟩,⟨Z1031,Z5075,Z1031,Z1031⟩,⟨Z1864,Z6757,Z1864,Z1864⟩,⟨Z2866,(R Z7308 u77 77),Z2866,Z2866⟩⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨Z1200,Z5371,Z1200,Z1200⟩,⟨Z2248,(R Z6853 u54 54),Z2248,Z2248⟩,⟨Z3102,Z7418,Z3102,Z3102⟩⟩,⟨⟨Z615,(R (R Z4745 u8 8) u72 72),Z615,Z615⟩,⟨(R u27 Z1400 27),(R Z5834 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2454,Z7091,Z2454,Z2454⟩,⟨Z3284,(R Z7531 u40 40),Z3284,Z3284⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4903 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),(R Z6438 u54 54),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2653,Z7197,Z2653,Z2653⟩,⟨Z3522,Z7669,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5116,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u57 Z2067 57),(R (R Z6776 u54 54) u77 77),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),(R Z7334 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z488,Z4512,Z488,Z488⟩,⟨Z1232,Z5420,Z1232,Z1232⟩,⟨Z2270,(R Z6878 u54 54),Z2270,Z2270⟩,⟨Z3158,(R Z7439 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u110 (R u70 Z715 70) 110),(R (R Z4784 u8 8) u72 72),(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨Z1455,Z5982,Z1455,Z1455⟩,⟨(R u110 Z2476 110),(R Z7110 u40 40),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3319,(R Z7561 u54 54),Z3319,Z3319⟩⟩,⟨⟨Z908,Z4947,Z908,Z908⟩,⟨Z1650,(R Z6532 u94 94),Z1650,Z1650⟩,⟨Z2681,Z7225,Z2681,Z2681⟩,⟨Z3589,(R (R Z7708 u40 40) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4000 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨Z2170,Z6794,Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z7367 u54 54) u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4624,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1324,Z5542,Z1324,Z1324⟩,⟨(R u110 Z2368 110),Z7052,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3234,(R Z7466 u40 40),Z3234,Z3234⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z4815 u8 8) u72 72),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1507,(R Z6190 u94 94),Z1507,Z1507⟩,⟨(R Z2563 u54 54),Z7138,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3386,(R Z7607 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u27 Z941 27),(R Z4998 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z6650,Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R Z7247 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3642,(R (R Z7773 u40 40) u54 54),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3780,(R (R Z7816 u40 40) u54 54),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1014,Z5044,Z1014,Z1014⟩,⟨(R u34 Z1833 34),Z6743,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7293 u77 77),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4112,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1182,Z5325,Z1182,Z1182⟩,⟨Z2227,Z6828,Z2227,Z2227⟩,⟨Z3052,(R Z7403 u40 40),Z3052,Z3052⟩⟩,⟨⟨Z598,Z4732,Z598,Z598⟩,⟨(R u91 Z1387 91),(R Z5749 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7077,Z2418,Z2418⟩,⟨Z3270,Z7500,Z3270,Z3270⟩⟩,⟨⟨Z815,(R (R Z4857 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1560 27),Z6354,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,(R Z7176 u77 77),Z2639,Z2639⟩,⟨Z3472,(R Z7652 u40 40),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3833,(R Z7852 u54 54),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1035,Z5079,Z1035,Z1035⟩,⟨(R Z1868 u98 98),Z6762,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2881 u54 54),(R Z7313 u77 77),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z459,Z4400,Z459,Z459⟩,⟨Z1210,Z5380,Z1210,Z1210⟩,⟨Z2255,(R Z6859 u40 40),Z2255,Z2255⟩,⟨(R u57 Z3112 57),(R Z7423 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4750 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1404 27),(R Z5857 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 Z2464 110),Z7095,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3296,(R Z7539 u40 40),Z3296,Z3296⟩⟩,⟨⟨(R u65 Z875 65),Z4922,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1614,(R Z6464 u40 40),Z1614,Z1614⟩,⟨Z2658,Z7201,Z2658,Z2658⟩,⟨Z3546,Z7678,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1073,Z5141,Z1073,Z1073⟩,⟨(R u121 Z2106 121),Z6780,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R Z7339 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z504,Z4544,Z504,Z504⟩,⟨(R (R Z1251 u72 72) u120 120),Z5425,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2275,Z7038,Z2275,Z2275⟩,⟨(R u110 Z3187 110),(R Z7443 u94 94),(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z728,(R (R Z4788 u8 8) u72 72),Z728,Z728⟩,⟨Z1469,Z6014,Z1469,Z1469⟩,⟨Z2480,(R Z7115 u54 54),Z2480,Z2480⟩,⟨Z3326,(R Z7570 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z920,Z4953,Z920,Z920⟩,⟨(R Z1655 u94 94),(R Z6590 u54 54),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2688,(R Z7230 u40 40),Z2688,Z2688⟩,⟨Z3602,(R Z7713 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4016 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u70 Z1133 70),Z5257,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2193,Z6802,Z2193,Z2193⟩,⟨(R u121 Z2975 121),(R (R (R Z7374 u40 40) u54 54) u77 77),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4660 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,Z5587,Z1347,Z1347⟩,⟨(R u110 (R Z2377 u102 102) 110),(R Z7056 u77 77),(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3241,(R Z7471 u54 54),Z3241,Z3241⟩⟩,⟨⟨Z777,(R (R Z4824 u8 8) u72 72),Z777,Z777⟩,⟨Z1511,Z6214,Z1511,Z1511⟩,⟨Z2580,(R Z7147 u40 40),Z2580,Z2580⟩,⟨Z3413,(R Z7611 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u91 Z967 91),Z5012,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6688,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u101 Z2746 101),(R Z7267 u40 40),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3649,(R Z7788 u54 54),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7826,(R u65 Z23 65)⟩,⟨Z1021,Z5061,Z1021,Z1021⟩,⟨Z1850,(R Z6748 u77 77),Z1850,Z1850⟩,⟨Z2845,(R Z7298 u77 77),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4180,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1190,Z5341,Z1190,Z1190⟩,⟨Z2233,(R Z6834 u94 94),Z2233,Z2233⟩,⟨Z3075,(R Z7408 u54 54),Z3075,Z3075⟩⟩,⟨⟨Z606,(R (R Z4736 u8 8) u72 72),Z606,Z606⟩,⟨(R u91 Z1391 91),(R Z5775 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),Z7081,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3275,Z7507,Z3275,Z3275⟩⟩,⟨⟨Z826,(R (R Z4882 u8 8) u72 72),Z826,Z826⟩,⟨Z1577,(R Z6372 u40 40),Z1577,Z1577⟩,⟨Z2645,(R (R Z7185 u54 54) u77 77),Z2645,Z2645⟩,⟨Z3493,Z7659,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z5087,Z1039,Z1039⟩,⟨(R u101 Z1899 101),(R Z6766 u77 77),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),(R Z7320 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z475,Z4448,Z475,Z475⟩,⟨(R Z1222 u8 8),Z5405,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2261,Z6864,Z2261,Z2261⟩,⟨(R u121 Z3137 121),Z7429,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z671,(R (R (R Z4764 u8 8) u72 72) u120 120),Z671,Z671⟩,⟨(R u91 Z1424 91),(R Z5870 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2468,Z7100,Z2468,Z2468⟩,⟨Z3303,(R Z7544 u40 40),Z3303,Z3303⟩⟩,⟨⟨Z887,Z4928,Z887,Z887⟩,⟨Z1626,(R Z6482 u54 54),Z1626,Z1626⟩,⟨Z2662,Z7208,Z2662,Z2662⟩,⟨Z3564,Z7683,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1093 u69 69),Z5196,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u34 Z2132 34),(R Z6785 u40 40),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z2946,(R (R (R Z7345 u40 40) u77 77) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z509,Z4588,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5442,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z7042 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u110 Z3198 110),Z7457,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z755,(R (R Z4797 u8 8) u72 72),Z755,Z755⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6138 u40 40),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u121 Z2516 121),(R (R Z7120 u40 40) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨Z927,Z4964,Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6610 u40 40),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2695 u120 120),(R Z7235 u54 54),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3614,(R Z7717 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4032 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1143 u94 94),Z5286,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2201,Z6811,Z2201,Z2201⟩,⟨(R u121 Z2979 121),(R Z7379 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z560,(R Z4680 u120 120),Z560,Z560⟩,⟨(R Z1358 u94 94),(R Z5604 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2382,(R Z7063 u77 77),Z2382,Z2382⟩,⟨Z3257,(R Z7480 u54 54),Z3257,Z3257⟩⟩,⟨⟨Z787,(R (R (R Z4834 u8 8) u72 72) u120 120),Z787,Z787⟩,⟨Z1515,(R (R Z6262 u40 40) u77 77),Z1515,Z1515⟩,⟨(R Z2590 u98 98),(R Z7151 u40 40),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3425,(R Z7624 u54 54),Z3425,Z3425⟩⟩,⟨⟨(R u91 Z977 91),Z5020,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1813 u103 103),(R Z6702 u54 54),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2788,(R Z7271 u40 40),Z2788,Z2788⟩,⟨Z3722,(R Z7799 u40 40),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,Z7832,(R u65 Z32 65)⟩,⟨Z1027,(R Z5069 u120 120),Z1027,Z1027⟩,⟨Z1854,Z6752,Z1854,Z1854⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7303 u77 77),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z4240 u120 120),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1196,Z5357,Z1196,Z1196⟩,⟨Z2238,(R Z6838 u94 94),Z2238,Z2238⟩,⟨Z3098,(R Z7412 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z611,(R (R Z4740 u8 8) u72 72),Z611,Z611⟩,⟨(R u27 Z1396 27),Z5793,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,Z7086,Z2435,Z2435⟩,⟨Z3279,(R (R Z7514 u40 40) u94 94),Z3279,Z3279⟩⟩,⟨⟨(R u1 Z836 1),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1586 91),(R Z6418 u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,(R Z7191 u94 94),Z2649,Z2649⟩,⟨Z3512,(R (R Z7664 u40 40) u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,Z5102,Z1044,Z1044⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6771 u40 40) u77 77),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2932 121),(R Z7328 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z482,Z4472,Z482,Z482⟩,⟨(R Z1226 u8 8),(R Z5413 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2266,Z6868,Z2266,Z2266⟩,⟨(R u121 Z3144 121),Z7433,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z683,(R (R Z4773 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1428 91),Z5970,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2472 110),Z7105,(R u110 Z2472 110),(R u110 Z2472 110)⟩,⟨(R Z3312 u120 120),Z7550,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z901,Z4941,Z901,Z901⟩,⟨Z1631,(R (R Z6503 u40 40) u94 94),Z1631,Z1631⟩,⟨Z2673,Z7215,Z2673,Z2673⟩,⟨Z3572,(R (R Z7702 u54 54) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3984 u8 8) u72 72),Z141,Z141⟩,⟨Z1097,Z5220,Z1097,Z1097⟩,⟨(R u110 Z2155 110),(R Z6790 u54 54),(R u110 Z2155 110),(R u110 Z2155 110)⟩,⟨(R u57 Z2950 57),(R (R Z7351 u77 77) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4608 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5462,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2361 110),Z7048,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3219,(R Z7461 u40 40),Z3219,Z3219⟩⟩,⟨⟨Z768,(R (R Z4802 u8 8) u72 72),Z768,Z768⟩,⟨Z1503,(R Z6170 u77 77),Z1503,Z1503⟩,⟨Z2537,(R (R Z7125 u54 54) u94 94),Z2537,Z2537⟩,⟨Z3359,(R Z7597 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z933,Z4982,Z933,Z933⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z6622 u40 40),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u101 Z2729 101),(R (R Z7240 u40 40) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3632,(R (R Z7730 u54 54) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4048 u8 8) u72 72),Z191,Z191⟩,⟨Z1156,Z5313,Z1156,Z1156⟩,⟨Z2217,Z6816,Z2217,Z2217⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7390 u77 77),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z576,(R Z4696 u120 120),Z576,Z576⟩,⟨(R u91 Z1378 91),(R Z5649 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7067 u77 77),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3262,Z7485,Z3262,Z3262⟩⟩,⟨⟨Z800,(R (R Z4846 u8 8) u72 72),Z800,Z800⟩,⟨Z1520,(R Z6318 u40 40),Z1520,Z1520⟩,⟨Z2594,Z7156,Z2594,Z2594⟩,⟨Z3443,(R Z7630 u54 54),Z3443,Z3443⟩⟩,⟨⟨Z1001,Z5026,Z1001,Z1001⟩,⟨Z1818,Z6733,Z1818,Z1818⟩,⟨(R (R Z2803 u102 102) u120 120),Z7276,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3754,(R Z7808 u40 40),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7813 u40 40),(R u1 Z9 1)⟩,⟨Z1011,Z5035,Z1011,Z1011⟩,⟨Z1827,Z6739,Z1827,Z1827⟩,⟨Z2813,(R Z7287 u54 54),Z2813,Z2813⟩⟩,⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z4092,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1178,Z5321,Z1178,Z1178⟩,⟨Z2223,Z6824,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7399,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z588,(R Z4716 u120 120),Z588,Z588⟩,⟨(R u91 Z1383 91),Z5737,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,⟨Z3267,(R Z7493 u40 40),Z3267,Z3267⟩⟩,⟨⟨Z807,(R (R Z4854 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1554 27),(R Z6340 u54 54),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,Z7168,Z2626,Z2626⟩,⟨Z3469,(R Z7639 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,Z7848,(R u1 Z38 1)⟩,⟨Z1032,Z5076,Z1032,Z1032⟩,⟨(R Z1865 u98 98),Z6759,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2868,(R (R Z7309 u77 77) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z4312,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,Z5374,Z1201,Z1201⟩,⟨Z2250,Z6854,Z2250,Z2250⟩,⟨Z3103,(R Z7420 u54 54),Z3103,Z3103⟩⟩,⟨⟨Z616,(R (R (R Z4747 u8 8) u72 72) u120 120),Z616,Z616⟩,⟨(R u27 Z1401 27),Z5851,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2460 u40 40),(R Z7092 u54 54),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3291,Z7532,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z862 65),Z4908,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u91 Z1597 91),(R Z6450 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2654,Z7198,Z2654,Z2654⟩,⟨Z3524,(R Z7670 u54 54),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1069,Z5120,Z1069,Z1069⟩,⟨(R (R Z2086 u33 33) u45 45),(R Z6777 u77 77),(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨(R u121 Z2939 121),(R (R Z7335 u40 40) u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z497,Z4516,Z497,Z497⟩,⟨Z1238,Z5421,Z1238,Z1238⟩,⟨Z2271,(R Z6881 u54 54),Z2271,Z2271⟩,⟨(R Z3180 u54 54),(R Z7440 u94 94),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z724,(R (R Z4785 u8 8) u72 72),Z724,Z724⟩,⟨Z1457,(R Z5998 u40 40),Z1457,Z1457⟩,⟨(R u110 Z2477 110),Z7111,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3321,(R Z7565 u54 54),Z3321,Z3321⟩⟩,⟨⟨Z909,(R Z4948 u120 120),Z909,Z909⟩,⟨Z1652,(R Z6570 u40 40),Z1652,Z1652⟩,⟨Z2682,Z7226,Z2682,Z2682⟩,⟨Z3598,(R (R (R Z7709 u40 40) u54 54) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4004 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u70 Z1127 70),Z5245,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2171,(R Z6795 u94 94),Z2171,Z2171⟩,⟨(R u57 Z2956 57),(R (R Z7370 u40 40) u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4636 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,(R Z5547 u120 120),Z1329,Z1329⟩,⟨(R u110 Z2371 110),(R Z7053 u77 77),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3236,(R Z7467 u40 40),Z3236,Z3236⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z4816 u8 8) u72 72),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1508,(R Z6202 u40 40),Z1508,Z1508⟩,⟨Z2568,(R Z7142 u54 54),Z2568,Z2568⟩,⟨Z3388,(R Z7608 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R u27 Z945 27),Z5001,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,(R Z6678 u54 54),Z1773,Z1773⟩,⟨(R u101 Z2740 101),(R Z7257 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3644,(R Z7774 u40 40),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R Z7817 u40 40),(R u65 Z19 65)⟩,⟨Z1015,Z5056,Z1015,Z1015⟩,⟨(R u34 Z1834 34),Z6744,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7294 u77 77),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨Z1184,Z5328,Z1184,Z1184⟩,⟨Z2229,(R Z6830 u94 94),Z2229,Z2229⟩,⟨Z3069,Z7404,Z3069,Z3069⟩⟩,⟨⟨Z600,(R (R Z4733 u8 8) u72 72),Z600,Z600⟩,⟨(R u91 Z1388 91),Z5750,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,Z7078,Z2421,Z2421⟩,⟨Z3271,(R Z7501 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z819,(R (R Z4858 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1565 27),(R Z6369 u40 40),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,(R Z7179 u77 77),Z2641,Z2641⟩,⟨Z3488,Z7653,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3835,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1036,Z5081,Z1036,Z1036⟩,⟨Z1869,Z6763,Z1869,Z1869⟩,⟨(R Z2884 u40 40),(R Z7315 u77 77),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z462,(R Z4408 u120 120),Z462,Z462⟩,⟨Z1214,Z5384,Z1214,Z1214⟩,⟨Z2256,(R (R Z6860 u40 40) u54 54),Z2256,Z2256⟩,⟨(R u57 Z3118 57),Z7425,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4752 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1421 91),(R Z5863 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2465 110),(R Z7096 u94 94),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3297,(R Z7541 u40 40),Z3297,Z3297⟩⟩,⟨⟨Z878,Z4924,Z878,Z878⟩,⟨Z1620,Z6466,Z1620,Z1620⟩,⟨Z2659,Z7203,Z2659,Z2659⟩,⟨Z3547,(R Z7679 u54 54),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u69 69),(R Z5144 u120 120),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2112,Z6781,Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R (R Z7340 u54 54) u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z506,Z4548,Z506,Z506⟩,⟨(R (R Z1252 u72 72) u120 120),Z5431,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7039,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u110 Z3192 110),(R Z7453 u40 40),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z733,(R (R Z4789 u8 8) u72 72),Z733,Z733⟩,⟨(R (R Z1494 u77 77) u94 94),Z6016,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨Z2481,Z7116,Z2481,Z2481⟩,⟨Z3339,Z7571,Z3339,Z3339⟩⟩,⟨⟨Z921,Z4954,Z921,Z921⟩,⟨(R Z1656 u94 94),Z6598,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2689,Z7231,Z2689,Z2689⟩,⟨Z3603,(R Z7714 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4020 u8 8) u72 72),Z176,Z176⟩,⟨Z1134,Z5261,Z1134,Z1134⟩,⟨Z2194,(R Z6803 u54 54),Z2194,Z2194⟩,⟨(R u121 Z2976 121),(R (R Z7375 u40 40) u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4664,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1354 u94 94),Z5596,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u110 (R Z2379 u102 102) 110),(R (R Z7057 u77 77) u94 94),(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3245,Z7472,Z3245,Z3245⟩⟩,⟨⟨Z780,(R (R Z4826 u8 8) u72 72),Z780,Z780⟩,⟨Z1512,(R Z6222 u54 54),Z1512,Z1512⟩,⟨Z2582,(R Z7148 u40 40),Z2582,Z2582⟩,⟨Z3415,Z7614,Z3415,Z3415⟩⟩,⟨⟨(R u91 Z970 91),Z5013,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,(R Z6690 u54 54),Z1799,Z1799⟩,⟨Z2748,(R Z7268 u40 40),Z2748,Z2748⟩,⟨Z3651,Z7790,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7827 u54 54),(R u65 Z25 65)⟩,⟨Z1022,Z5062,Z1022,Z1022⟩,⟨Z1851,Z6749,Z1851,Z1851⟩,⟨Z2850,(R (R Z7299 u40 40) u77 77),Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4184,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1193,Z5346,Z1193,Z1193⟩,⟨Z2234,(R Z6835 u94 94),Z2234,Z2234⟩,⟨Z3076,Z7409,Z3076,Z3076⟩⟩,⟨⟨Z608,(R (R Z4737 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1392 91),Z5776,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2432 u103 103),Z7082,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3276,(R Z7509 u54 54),Z3276,Z3276⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4889 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1580 91),Z6374,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,Z7188,Z2646,Z2646⟩,⟨Z3495,(R Z7660 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3859,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1040,Z5089,Z1040,Z1040⟩,⟨(R u101 Z1901 101),(R Z6767 u77 77),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2923 57),(R Z7323 u77 77),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z478,(R Z4456 u120 120),Z478,Z478⟩,⟨Z1223,(R Z5408 u120 120),Z1223,Z1223⟩,⟨Z2262,Z6865,Z2262,Z2262⟩,⟨(R u121 Z3138 121),Z7430,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z672,(R (R Z4768 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1425 91),(R Z5871 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2469,Z7102,Z2469,Z2469⟩,⟨Z3306,(R Z7545 u40 40),Z3306,Z3306⟩⟩,⟨⟨Z894,Z4931,Z894,Z894⟩,⟨Z1627,Z6488,Z1627,Z1627⟩,⟨Z2664,Z7211,Z2664,Z2664⟩,⟨Z3566,(R Z7685 u54 54),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1094 u69 69),Z5201,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u34 Z2137 34),Z6786,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u57 Z2947 57),(R (R Z7346 u77 77) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z510,Z4592,Z510,Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5443,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),Z7044,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3201 110),(R Z7458 u54 54),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z758,(R (R Z4799 u8 8) u72 72),Z758,Z758⟩,⟨(R Z1499 u77 77),(R Z6140 u40 40),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u121 Z2519 121),(R Z7121 u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3353,(R (R Z7580 u40 40) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z930,Z4965,Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6614 u40 40),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2696 u120 120),Z7236,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3616,(R Z7726 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z5297,Z1148,Z1148⟩,⟨Z2205,Z6813,Z2205,Z2205⟩,⟨(R u121 Z2980 121),(R (R Z7380 u54 54) u77 77),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z565,Z4684,Z565,Z565⟩,⟨(R u27 Z1364 27),Z5606,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,(R Z7064 u77 77),Z2388,Z2388⟩,⟨Z3258,Z7481,Z3258,Z3258⟩⟩,⟨⟨Z796,(R (R Z4836 u8 8) u72 72),Z796,Z796⟩,⟨Z1517,(R (R Z6264 u40 40) u77 77),Z1517,Z1517⟩,⟨(R Z2591 u98 98),Z7153,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3432,Z7625,Z3432,Z3432⟩⟩,⟨⟨(R u91 Z980 91),Z5021,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1814 u103 103),(R Z6704 u54 54),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2797,Z7273,Z2797,Z2797⟩,⟨Z3729,(R (R Z7800 u40 40) u54 54),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3821,(R Z7843 u54 54),(R u65 Z33 65)⟩,⟨Z1028,Z5072,Z1028,Z1028⟩,⟨Z1861,(R Z6753 u94 94),Z1861,Z1861⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7304 u54 54) u77 77),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4292,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1197,Z5363,Z1197,Z1197⟩,⟨Z2239,(R Z6848 u40 40),Z2239,Z2239⟩,⟨Z3099,Z7414,Z3099,Z3099⟩⟩,⟨⟨Z612,(R (R Z4741 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1397 27),Z5799,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2441,(R Z7087 u40 40),Z2441,Z2441⟩,⟨Z3280,(R Z7515 u94 94),Z3280,Z3280⟩⟩,⟨⟨(R u1 Z840 1),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1590 91),(R Z6419 u40 40),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2650,Z7193,Z2650,Z2650⟩,⟨Z3517,(R Z7665 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1063 u5 5),Z5103,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z6772 u77 77),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2933 121),(R (R Z7329 u54 54) u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z483,(R Z4500 u120 120),Z483,Z483⟩,⟨(R Z1227 u8 8),(R Z5414 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2267,(R Z6875 u54 54),Z2267,Z2267⟩,⟨(R u121 Z3149 121),(R Z7435 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4774 u8 8) u72 72),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1429 91),Z5972,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 Z2473 110),Z7106,(R u110 Z2473 110),(R u110 Z2473 110)⟩,⟨(R Z3315 u120 120),Z7557,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z904,Z4942,Z904,Z904⟩,⟨Z1641,(R (R Z6504 u40 40) u94 94),Z1641,Z1641⟩,⟨Z2675,(R Z7219 u40 40),Z2675,Z2675⟩,⟨Z3574,(R Z7704 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z149,(R (R Z3988 u8 8) u72 72),Z149,Z149⟩,⟨Z1100,Z5221,Z1100,Z1100⟩,⟨(R u110 Z2156 110),Z6791,(R u110 Z2156 110),(R u110 Z2156 110)⟩,⟨(R u57 Z2951 57),(R (R Z7352 u77 77) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4612,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5470,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2362 110),Z7049,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3220,(R Z7463 u40 40),Z3220,Z3220⟩⟩,⟨⟨Z770,(R (R Z4811 u8 8) u72 72),Z770,Z770⟩,⟨Z1504,Z6174,Z1504,Z1504⟩,⟨Z2541,(R Z7126 u94 94),Z2541,Z2541⟩,⟨Z3382,Z7598,Z3382,Z3382⟩⟩,⟨⟨Z934,(R Z4987 u120 120),Z934,Z934⟩,⟨(R u34 Z1726 34),(R Z6624 u40 40),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u101 Z2732 101),(R Z7241 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3633,(R Z7769 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4060,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1158,Z5314,Z1158,Z1158⟩,⟨Z2219,Z6817,Z2219,Z2219⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7391 u77 77),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z577,Z4700,Z577,Z577⟩,⟨(R u91 Z1379 91),Z5651,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7068,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3263,(R Z7486 u54 54),Z3263,Z3263⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4847 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,(R Z6320 u40 40),Z1521,Z1521⟩,⟨Z2600,Z7157,Z2600,Z2600⟩,⟨Z3445,(R Z7631 u54 54),Z3445,Z3445⟩⟩,⟨⟨Z1002,Z5027,Z1002,Z1002⟩,⟨(R u34 Z1820 34),Z6734,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2804 u102 102),Z7277,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3755,(R (R Z7809 u40 40) u54 54),Z3755,Z3755⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27961 ok27961)
