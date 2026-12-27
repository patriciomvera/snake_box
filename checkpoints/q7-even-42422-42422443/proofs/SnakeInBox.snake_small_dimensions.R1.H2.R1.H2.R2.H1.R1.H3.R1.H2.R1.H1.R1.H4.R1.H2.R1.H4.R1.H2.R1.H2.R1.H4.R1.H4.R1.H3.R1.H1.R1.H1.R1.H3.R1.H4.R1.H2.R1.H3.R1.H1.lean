import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s34818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700960) (lf 8781343814799604269076) (lf 57349)) (node (lf 6641602578041397330052) (lf 16644276344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 9371954901322555981888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1612353544697692198) (lf 1062970465587003443) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 81605370723245044522893318) (lf 3375425) (lf 130852219371546) (lf 81605370723245044522893318)) (node (lf 59927477723173) (lf 136355548954736) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695939) (lf 135801498304560) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 990876589544407066) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 720660063086346376) (lf 3359103) (lf 8707854084876131860516) (lf 720660063086346376)) (node (lf 106114751783081) (lf 1080962877085319220) (lf 106114751783081) (lf 106114751783081)) (node (lf 991319) (lf 135805256450062) (lf 991319) (lf 991319)) (node (lf 8389566565) (lf 6051225687487578062860) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282383) (lf 1026927929504596020) (lf 9445804944504986124382) (lf 105014166282383)) (node (lf 8120639541) (lf 7822284272944942678060) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 846766893926080548) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 1044916486940033038) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 8781388850795878055956) (lf 1409392645)) (node (lf 15503581351) (lf 125355869110316) (lf 15503581351) (lf 15503581351)) (node (lf 12819325103) (lf 9150593983432754987092) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664621465828) (lf 140753059078272) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161240211) (lf 3490139) (lf 90170691190816) (lf 14161240211)) (node (lf 103915728511117) (lf 7084324427007554584600) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731087) (lf 15570370611) (lf 7449731087) (lf 7449731087)) (node (lf 62129856946225) (lf 11006967844) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120409073901723) (lf 13087801408) (lf 140749300564016) (lf 120409073901723)) (node (lf 417827) (lf 1135023664799907924) (lf 417827) (lf 417827)) (node (lf 8255152219) (lf 999880487445356564) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 8781370831999322030092) (lf 974951) (lf 974951))) (node (node (lf 35736342749209) (lf 1144021520621748288) (lf 35736342749209) (lf 35736342749209)) (node (lf 11584834534455804051482) (lf 9298167914032467279916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 70925010329693) (lf 1153057305299779620) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 8117288046444081840142) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 8191345242015231868948) (lf 10134560903)) (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (node (lf 96718788228421268288241712) (lf 9372026976508780085344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925347) (lf 1062926487001071628) (lf 1925347) (lf 1925347))) (node (node (lf 99516071190661) (lf 3457383) (lf 15570567200) (lf 99516071190661)) (node (lf 16040468655) (lf 9150548914451132366872) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 846775145632071692) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347121) (lf 1071960074534895676) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521223348365) (lf 1080971123154092056) (lf 129754989428796) (lf 88521223348365)) (node (lf 134702859460773) (lf 7896161313535881281566) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 127553684004890) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 8707655913298387664908) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454621) (lf 1144037463741677664) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860085) (lf 8486367060699206123566) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 1153018270220443696) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023743073) (lf 8707655914397899292686) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1155085) (lf 3326257) (lf 90170288537626) (lf 1155085)) (node (lf 12550791331) (lf 131955623329876) (lf 12550791331) (lf 12550791331)) (node (lf 9445602264933595545776) (lf 135799082385420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091621) (lf 693635715602530324) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 3473779) (lf 8117360116132747804708) (lf 14429642899)) (node (lf 62125695688749) (lf 864785696924631084) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960574963860) (lf 693632411363393550) (lf 120960574963860) (lf 120960574963860)) (node (lf 2007219) (lf 129757942448236) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 1135014319756378152) (lf 15973810286) (lf 1302559)) (node (lf 1515671) (lf 9371810772940340330536) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 10738393120) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 9445723834631716569100) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29140078370853) (lf 116558433779736) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 9298167918430513791028) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418382426148) (lf 1900663) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304359002353) (lf 1044957168870866958) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1106053) (lf 9482761497348356702400) (lf 87970862596116) (lf 1106053)) (node (lf 8412526040113556504708) (lf 105563719991326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 9298239982621621616704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394278) (lf 1071977669606621276) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113260302033030) (lf 3178821) (lf 8781641055673546145818) (lf 113260302033030)) (node (lf 12685025453) (lf 139654620758136) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 1114163) (lf 1925315) (lf 1925315)) (node (lf 140203907735783) (lf 1071941382837223450) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 828750302635262088) (lf 3473791) (lf 8781650068370359042084) (lf 828750302635262088)) (node (lf 132503030833321) (lf 954865386053599290) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967253) (lf 1152999578523328526) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 8191048000041778364428) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 1008913531397734458) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 9150449846254446313516) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 12013830180) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 6051225688587089690638) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 172037) (lf 3326223) (lf 8191147083631627206676) (lf 172037)) (node (lf 26940786663461) (lf 139649520484396) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 9150611997831264501844) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664621465768) (lf 1153057310131617900) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10182836929063844724740) (lf 3277149) (lf 8707601881097975398432) (lf 10182836929063844724740)) (node (lf 130304812884133) (lf 8412490000317058220056) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845519) (lf 129754385678444) (lf 16040845519) (lf 16040845519)) (node (lf 13577380161132323242032) (lf 1071946880395362340) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 981886983818403986) (lf 15302418532) (lf 8781641067768174051376) (lf 981886983818403986)) (node (lf 1466531) (lf 1117015863360159840) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 1112519959777230868) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 90169349013516) (lf 2023655) (lf 2023655))) (node (node (lf 1297089471455674392) (lf 1035944475614822484) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 105016045559963) (lf 9298239971626505338924) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329633) (lf 12013928496) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106302) (lf 9445453619753585475598) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 747680011046158471) (lf 3277089) (lf 1044957169273520148) (lf 747680011046158471)) (node (lf 101716705222793) (lf 116561118134336) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691323553) (lf 9298240002412830916708) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930565189677) (lf 693632417067646990) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7822122132367603810436) (lf 3244397) (lf 1044956070567182368) (lf 7822122132367603810436)) (node (lf 131403519221903) (lf 963857192145567774) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 990890333708189708) (lf 14698569875) (lf 14698569875)) (node (lf 16175145137) (lf 15838806124) (lf 16175145137) (lf 16175145137))) (node (node (lf 121506840682637) (lf 116561320050772) (lf 8781641074365243818044) (lf 121506840682637)) (node (lf 9002857885867424759972) (lf 8264916056523206393896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 1153019921233346586) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 8707709956493916209164) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671624773784) (lf 1144039662764933220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311917) (lf 8855446057362144362542) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181492323) (lf 1112510066856788028) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590881) (lf 1044938477172916238) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1206988890263601156) (lf 3408183) (lf 8781388854094412939290) (lf 1206988890263601156)) (node (lf 128654538801314) (lf 125358687682646) (lf 128654538801314) (lf 128654538801314)) (node (lf 9445602263833815416992) (lf 135799619256340) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9298240007368016167116) (lf 846758102933405716) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 103365099356196) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 1080958479038808108) (lf 35737416605737) (lf 35737416605737)) (node (lf 134155184283796) (lf 792711603165724686) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023603) (lf 1153051256106778732) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121423) (lf 1026927928967725100) (lf 140753461313646) (lf 34636831121423)) (node (lf 1466519) (lf 7084333445201925619756) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 127554086658080) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419772) (lf 1062977064804384780) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88253503491431971867082756) (lf 136349643374616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 9371810782835944980538) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081112293) (lf 15972810803) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358904001) (lf 1062977064938602510) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8781370836397368541204) (lf 1204359)) (node (lf 6912598055) (lf 95668786282536) (lf 6912598055) (lf 6912598055)) (node (lf 8523358271) (lf 9372081002112122585152) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659625) (lf 135805257105502) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3293509) (lf 9445732849527552720922) (lf 1204243)) (node (lf 11611185293) (lf 783712107270357016) (lf 11611185293) (lf 11611185293)) (node (lf 1941709) (lf 120955406614579) (lf 1941709) (lf 1941709)) (node (lf 140203773452463) (lf 846764700003172384) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426501148682) (lf 13087473688) (lf 8781713118765142343716) (lf 10404369013426501148682)) (node (lf 8855301943827497320616) (lf 954868684588482624) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120868889) (lf 738671710735466516) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 9445426597056309575692) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 1144021520219095098) (lf 122608365592719) (lf 122608365592719)) (node (lf 16711622837) (lf 8265096202707324796972) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 990890335318802468) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513899808129212) (lf 1044919785474965518) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 8117414150532183326740) (lf 11074084997)) (node (lf 1333096279248805926) (lf 116559910174766) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 70922862583857) (lf 9298239993616737894484) (lf 70922862583857) (lf 70922862583857)) (node (lf 8255299691) (lf 720652915320291340) (lf 8255299691) (lf 8255299691))) (node (node (lf 10182981059645284720644) (lf 3211615) (lf 8191147090228696973344) (lf 10182981059645284720644)) (node (lf 1433647) (lf 7896161310237346398232) (lf 1433647) (lf 1433647)) (node (lf 16175079629) (lf 130851011485806) (lf 16175079629) (lf 16175079629)) (node (lf 132507192074417) (lf 999895883427070000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 103914654638235) (lf 16913031292) (lf 8781650074967428808752) (lf 103914654638235)) (node (lf 93091568025198314593337380) (lf 1117024659453182064) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 738675009270349850) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283625) (lf 8707601870102859120652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357631641) (lf 1026938375871692886) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325083) (lf 9372080991117006307372) (lf 12819325083) (lf 12819325083)) (node (lf 8657838113) (lf 999895880608145456) (lf 8657838113) (lf 8657838113)) (node (lf 2105473) (lf 8191093037137563779086) (lf 2105473) (lf 2105473)))) (node (node (node (lf 83572078723204) (lf 3408169) (lf 1071984264596013076) (lf 83572078723204)) (node (lf 6789194545579406164104) (lf 131954281152576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557105825) (lf 9372081028500401651824) (lf 106115557105825) (lf 106115557105825)) (node (lf 13429788193594314408036) (lf 846754804398522382) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822230220957885309060) (lf 3162479) (lf 1044957170078826528) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 1134993977985957918) (lf 16040583343) (lf 16040583343)) (node (lf 761941) (lf 127555362455564) (lf 761941) (lf 761941)) (node (lf 958515) (lf 127558113886300) (lf 958515) (lf 958515))) (node (node (lf 121508719730837) (lf 136352529350776) (lf 129757136912476) (lf 121508719730837)) (node (lf 466995) (lf 9297942731852075089960) (lf 466995) (lf 466995)) (node (lf 1567320846489067604) (lf 792721498770374688) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980598971) (lf 15570403340) (lf 16980598971) (lf 16980598971))) (node (node (lf 6644080675) (lf 1135043458626453624) (lf 6644080675) (lf 6644080675)) (node (lf 11658900736126696767540) (lf 7084387492795500675124) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15504007331) (lf 1071960077420576828) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 15570419726) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 112161729912964) (lf 3391803) (lf 8191147086930162090010) (lf 112161729912964)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 178127595274244) (lf 87970057445408) (lf 178127595274244) (lf 178127595274244)) (node (lf 9298226494919463764140) (lf 127553282048020) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520954929301) (lf 3473785) (lf 120957285662756) (lf 88520954929301)) (node (lf 11215908654132681343016) (lf 810743600907714606) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254830145686) (lf 1112492471583473678) (lf 135254830145686) (lf 135254830145686)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 86441664369572614550798358) (lf 1026927929101942830) (lf 1071984269427851356) (lf 86441664369572614550798358)) (node (lf 1368215) (lf 9150368781461153497132) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 1112518861070893088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768189) (lf 9445795892225754628108) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 99517413499043) (lf 12080873524) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 8855392024062220468288) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008067021611234) (lf 17181335680) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224751809) (lf 9445795893325266255886) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 90169885884436) (lf 1597587)) (node (lf 15503532199) (lf 98967589650476) (lf 15503532199) (lf 15503532199)) (node (lf 12953575611) (lf 9298122900026426048596) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803301) (lf 129757942800492) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3244363) (lf 8781713113267584204826) (lf 10134659219)) (node (lf 15906218125) (lf 963856092365504536) (lf 15906218125) (lf 15906218125)) (node (lf 15906480269) (lf 122054918258739) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762365821102) (lf 1062937482117349408) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 102815008792731) (lf 13087637548) (lf 122057602613296) (lf 102815008792731)) (node (lf 1080969475564863656) (lf 1008922875233304660) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 991257) (lf 9932529684) (lf 991257) (lf 991257)) (node (lf 16443547829) (lf 87970325725196) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 1026927930309902400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416524441) (lf 9371900847131911159852) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 999889285216452644) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 6051252710184853962766) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1105927) (lf 3244315) (lf 15570468884) (lf 1105927)) (node (lf 97318121824393) (lf 136351119769646) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567457) (lf 9372081013107238862932) (lf 70922862567457) (lf 70922862567457)) (node (lf 1941739) (lf 9396355084) (lf 1941739) (lf 1941739))) (node (node (lf 117108525670547) (lf 3391845) (lf 8117414157129253093408) (lf 117108525670547)) (node (lf 61027123585039) (lf 9298113859841822457880) (lf 61027123585039) (lf 61027123585039)) (node (lf 131956429406412) (lf 806232303625043980) (lf 131956429406412) (lf 131956429406412)) (node (lf 141303419347177) (lf 12617580604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 121506572230805) (lf 878297595049787416) (lf 9445795912016963928112) (lf 121506572230805)) (node (lf 103916265447573) (lf 1144050655263965304) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 10335182874) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 96766418878476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123705863954585) (lf 1026943873429831776) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026805) (lf 9297969756748374245422) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321377) (lf 1112518862144634928) (lf 15101321377) (lf 15101321377)) (node (lf 70927023841345) (lf 96766553096206) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 92369178402948) (lf 3178801) (lf 87971265249306) (lf 92369178402948)) (node (lf 12550791341) (lf 117661971955796) (lf 12550791341) (lf 12550791341)) (node (lf 141300197695665) (lf 135801497608240) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314358828) (lf 127552879394830) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671562903) (lf 3457393) (lf 9445795903220870905888) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 1080956280015552552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241820693) (lf 1071955127001006092) (lf 6241820693) (lf 6241820693)) (node (lf 2023669) (lf 127558248104030) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615939732) (lf 954870334661230632) (lf 129757271130206) (lf 8117414157133615939732)) (node (lf 93696104730989123072213014) (lf 7084387486198430908456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 846764698862321696) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 8191345237617185357836) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 106115557187765) (lf 9298023803242437673012) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806309) (lf 16577691740) (lf 6778806309) (lf 6778806309)) (node (lf 70926084087873) (lf 1044956069359222798) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9961448981879698046982) (lf 3277117) (lf 120956614574106) (lf 9961448981879698046982)) (node (lf 33538393350157) (lf 131956697071716) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 90169081258020) (lf 1695949) (lf 1695949)) (node (lf 69826572574823) (lf 738675010411200538) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715631349909) (lf 3375485) (lf 130852890460196) (lf 101715631349909)) (node (lf 11216124835161333661736) (lf 1080959578550435886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839167513) (lf 990890333842407438) (lf 5839167513) (lf 5839167513)) (node (lf 8389599349) (lf 1044916486805815308) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282395) (lf 878307492533633076) (lf 9445804943405474496604) (lf 105014166282395)) (node (lf 1515577) (lf 8412526040109193527340) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 1153057305031344160) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719085) (lf 6493920524759159963662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229469349) (lf 14362574934) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 9371909865326282195008) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008066820260004) (lf 1112511168515915868) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303956250849) (lf 84672327663636) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700928) (lf 6051252713483388846100) (lf 155653)) (node (lf 8412526040113757855906) (lf 16912711804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697948) (lf 9298185939426093072448) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407277777123) (lf 1062970470351863900) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 96217938911367) (lf 3408193) (lf 140747824168986) (lf 96217938911367)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 103363220308019) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 999883788799164442) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 828750302635278484) (lf 3383707) (lf 8781641061171104284708) (lf 828750302635278484)) (node (lf 132503030849705) (lf 1135006072613863476) (lf 132503030849705) (lf 132503030849705)) (node (lf 712729) (lf 1112518859862933518) (lf 712729) (lf 712729)) (node (lf 8389566549) (lf 6493947545257412608012) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326799) (lf 1135014320561684532) (lf 1071986469256413292) (lf 122606352326799)) (node (lf 4362543145) (lf 8265006130714777223212) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424395685918) (lf 846775147242684452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527069) (lf 8707529813608332689422) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 9445471637450629873684) (lf 2483134469)) (node (lf 15503515783) (lf 131952938975276) (lf 15503515783) (lf 15503515783)) (node (lf 12819325087) (lf 9298167936022699835476) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 1071986465699643500) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7748434236364146507923) (lf 3178845) (lf 8117306070738196004896) (lf 7748434236364146507923)) (node (lf 130304812916909) (lf 7822194189957278826520) (lf 130304812916909) (lf 130304812916909)) (node (lf 1827023) (lf 15570722952) (lf 1827023) (lf 1827023)) (node (lf 70926084202545) (lf 990882087102545956) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 837756402579759250) (lf 14228676692) (lf 8191345257408394657840) (lf 837756402579759250)) (node (lf 417811) (lf 1008923974744932438) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 1062930883168067604) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 9445453618654073847820) (lf 974935) (lf 974935))) (node (node (lf 53328528793625) (lf 963886881576763476) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751533025091634) (lf 8486529189186280128556) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051105) (lf 846773490995847216) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358756543) (lf 1044923084009897998) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208302727) (lf 3178785) (lf 1044956069761875988) (lf 11208302727)) (node (lf 101716168319113) (lf 105565599039546) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691421873) (lf 9298276029010826690656) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056427) (lf 1071933686255829004) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 3539303) (lf 129753110380576) (lf 117110136316053)) (node (lf 97318524477583) (lf 9150593950447406153752) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1112492471449255948) (lf 14295916691) (lf 14295916691)) (node (lf 16175177905) (lf 14765064284) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914654638229) (lf 1135014318682636312) (lf 130854501072956) (lf 103914654638229)) (node (lf 134702859460757) (lf 8265096195010743402526) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956933029675162) (lf 1112518860668239898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 8781442889593360089100) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454617) (lf 1035953271707844708) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860077) (lf 9298023799943902789678) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821409) (lf 12616958003) (lf 17248821409) (lf 17248821409)) (node (lf 70927023743041) (lf 8781442890692871716878) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 147335430619140) (lf 3391797) (lf 8117306067439661121562) (lf 147335430619140)) (node (lf 15772115119) (lf 136353669906516) (lf 15772115119) (lf 15772115119)) (node (lf 9445602264933595545760) (lf 78074452795406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823917) (lf 720657313366802452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546503) (lf 3506547) (lf 8191147092427720228900) (lf 10671546503)) (node (lf 35737416622121) (lf 954857689472204844) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 720654009127665678) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056439) (lf 130857454076014) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 1144021519011135528) (lf 17181769856) (lf 18144022454287)) (node (lf 2023609) (lf 7896161319033439420456) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 16577200160) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 8707863078881247084556) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528357437477) (lf 117657945423896) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665309) (lf 9298185932829023305780) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307766132963) (lf 2023656) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002337) (lf 8707863079980758712334) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 8117288049742616723476) (lf 1204357)) (node (lf 8412526040113757855876) (lf 117658348077086) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592315) (lf 9372026958916594040896) (lf 4362592315) (lf 4362592315)) (node (lf 1108013067185963174) (lf 1112519964609069148) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 113261375774854) (lf 3195205) (lf 1044957169676173338) (lf 113261375774854)) (node (lf 11879686285) (lf 139654889193596) (lf 11879686285) (lf 11879686285)) (node (lf 1925339) (lf 1466504) (lf 1925339) (lf 1925339)) (node (lf 140203907735759) (lf 1153006176130039834) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 3211649) (lf 9445732855025110859812) (lf 1269787)) (node (lf 132504104607917) (lf 1008908581582143546) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510256153) (lf 693635709898276884) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 1044919785340747788) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 1026927929907249210) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526453) (lf 9298023798844391161900) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 11006828580) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 6493947546356924235790) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 303109) (lf 3178773) (lf 1044931880505704468) (lf 303109)) (node (lf 31339370061861) (lf 98967723868206) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325151) (lf 9298185950421209350228) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664621449384) (lf 1153052358504087662) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10182981044251920580612) (lf 3293533) (lf 9445471644047699640352) (lf 10182981044251920580612)) (node (lf 130303739076749) (lf 9150359763266782461976) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972559) (lf 135805524836460) (lf 14966972559) (lf 14966972559)) (node (lf 16175194349) (lf 1153011673688178724) (lf 16175194349) (lf 16175194349))) (node (node (lf 981886983952621714) (lf 15436636262) (lf 9445723854422925869104) (lf 981886983952621714)) (node (lf 1466515) (lf 1135030261869674592) (lf 1466515) (lf 1466515)) (node (lf 6107586587) (lf 1153057304226037780) (lf 6107586587) (lf 6107586587)) (node (lf 2023639) (lf 8117306059743079727116) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225560) (lf 1080980471888609364) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12685107355) (lf 9372026947921477763116) (lf 12685107355) (lf 12685107355)) (node (lf 8657838173) (lf 16577331248) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 6493992582353198022670) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001325703) (lf 3326241) (lf 8707863083279293595668) (lf 92919001325703)) (node (lf 128105521225897) (lf 117660629778496) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197744817) (lf 9298276031209849946212) (lf 141300197744817) (lf 141300197744817)) (node (lf 68727060930661) (lf 720654014831919118) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7822230220957885309074) (lf 3260781) (lf 8707854082677108604960) (lf 7822230220957885309074)) (node (lf 11745419407) (lf 1008893188419354654) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 1112510063635562508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952497) (lf 15973023854) (lf 17248952497) (lf 17248952497))) (node (node (lf 121508719763613) (lf 123158389817440) (lf 1071984267280367676) (lf 121508719763613)) (node (lf 9002857885867424759956) (lf 6641611585233067819048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567305453124927572) (lf 738678303241830432) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114833147) (lf 8781496932788888633356) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079196) (lf 1135033563021803622) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723570810925) (lf 9150620984139798331438) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 127555965780019) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 8781496933888400261134) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 95118293049477) (lf 3473719) (lf 9445471640749164757018) (lf 95118293049477)) (node (lf 128655344124076) (lf 136353804124246) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728707) (lf 84671522562074) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 9933226004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3408249) (lf 8117414159328276348964) (lf 1253401)) (node (lf 62125695672361) (lf 1116987276057837612) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254830145746) (lf 1112485874513608718) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056419) (lf 1153052355618406510) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165839) (lf 1144021519279570988) (lf 8707863122861712195676) (lf 52229017165839)) (node (lf 1564839) (lf 7822203208151649861676) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 127555362619424) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 1071984264059142156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274414894044026257412) (lf 10604478494) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021021) (lf 9298185936127558189114) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132901) (lf 15973376110) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358772929) (lf 1071984264193359886) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 9445453623052120358932) (lf 1335431)) (node (lf 11342766243) (lf 105564391079976) (lf 11342766243) (lf 11342766243)) (node (lf 8523341883) (lf 8265105231896812109908) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803303) (lf 1112518865231642718) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 3342661) (lf 1062977065743908890) (lf 1543675923)) (node (lf 15906218149) (lf 810733705034629144) (lf 15906218149) (lf 15906218149)) (node (lf 1679501) (lf 120958292656220) (lf 1679501) (lf 1679501)) (node (lf 140203773255855) (lf 10738532384) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10404369013426299748362) (lf 1597596) (lf 103365904662576) (lf 10404369013426299748362)) (node (lf 1080961229026328744) (lf 1080969474155085888) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 991329) (lf 792714901700608020) (lf 991329) (lf 991329)) (node (lf 16980549845) (lf 6051252709085342334988) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 954870336271843392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526441) (lf 8412670155297269645356) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 1112510065246175268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9335178535360133824700) (lf 8707556835206096961550) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 8781496937186935144468) (lf 10000375941)) (node (lf 97318121824421) (lf 123156980039726) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222010401) (lf 9372026969911710318676) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040960235) (lf 738667313829806092) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 3318163) (lf 1044931881311010848) (lf 86321931657363)) (node (lf 61026184060967) (lf 8265096191712208519192) (lf 61026184060967) (lf 61026184060967)) (node (lf 131956429406412) (lf 135805659054190) (lf 131956429406412) (lf 131956429406412)) (node (lf 17248952559) (lf 127555161096240) (lf 17248952559) (lf 17248952559))) (node (node (lf 121506840682651) (lf 17047249022) (lf 9445732861622180626480) (lf 121506840682651)) (node (lf 93091568025198314593337364) (lf 1135039057962696816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853203) (lf 792718200235491354) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 8781388846397831544844) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 106113677910173) (lf 1080981571400237142) (lf 106113677910173) (lf 106113677910173)) (node (lf 16845856923) (lf 6862999539014284247086) (lf 16845856923) (lf 16845856923)) (node (lf 15101321437) (lf 127555160399920) (lf 15101321437) (lf 15101321437)) (node (lf 70927023841401) (lf 8707601871202370748430) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 92368171745412) (lf 3424553) (lf 1153049057888829460) (lf 92368171745412)) (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197728433) (lf 9372081032898448162936) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429734148749317144620) (lf 9530572814) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2080579607) (lf 3211631) (lf 8707863089876363362336) (lf 2080579607)) (node (lf 16040452239) (lf 1144001177240715294) (lf 16040452239) (lf 16040452239)) (node (lf 6241820693) (lf 135805256433676) (lf 6241820693) (lf 6241820693)) (node (lf 1007715) (lf 1062970467466182748) (lf 1007715) (lf 1007715))) (node (node (lf 121508719730829) (lf 138551552606332) (lf 130856648556636) (lf 121508719730829)) (node (lf 516147) (lf 6862999535715749363752) (lf 516147) (lf 516147)) (node (lf 123709890978005) (lf 1112485875721568288) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 129751768203276) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 1144050657881211000) (lf 11208532131) (lf 11208532131)) (node (lf 11658900736126696767532) (lf 9297996781644673400884) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8634112179769926238370) (lf 14764703795) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926621089889) (lf 129751902421006) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 112161730035853) (lf 3440955) (lf 1044931880908357658) (lf 112161730035853)) (node (lf 33538393350181) (lf 138553498501216) (lf 33538393350181) (lf 33538393350181)) (node (lf 745551) (lf 87970058002464) (lf 745551) (lf 745551)) (node (lf 9298240007367613317292) (lf 1062930885047582740) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84122774184073) (lf 3539321) (lf 122056797306916) (lf 84122774184073)) (node (lf 11216124826914795126824) (lf 837765198671986734) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510272597) (lf 9529876494) (lf 6510272597) (lf 6510272597)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572614550765582) (lf 1035935128356700206) (lf 1153049062720667740) (lf 86441664369572614550765582)) (node (lf 2023591) (lf 6862999537914772619308) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 1071955128343183392) (lf 1826911) (lf 1826911)) (node (lf 139105067180253) (lf 9445804899425009385484) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125906229436579) (lf 12483526714) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557073053) (lf 9150539929242110165056) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003074085041039229092) (lf 17180917879) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304224686305) (lf 9445804900524521013262) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 8117306064141126238228) (lf 1597603)) (node (lf 11745419427) (lf 105564659515436) (lf 11745419427) (lf 11745419427)) (node (lf 12953575599) (lf 9371909876321398472788) (lf 12953575599) (lf 12953575599)) (node (lf 132506789388457) (lf 135805525622892) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403094675) (lf 3260747) (lf 9445804907121590779930) (lf 10403094675)) (node (lf 103915728511141) (lf 1008892088639291416) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 122057804283998) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 1153009474664923168) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120407194837147) (lf 13087653934) (lf 15570698288) (lf 120407194837147)) (node (lf 1466419) (lf 1026937273742819412) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 12013699092) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8117288045344570212364) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 1080971125838446656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622825) (lf 9150548925446248644652) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 1112511164757819428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634747966) (lf 6493974567954688507918) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543626759) (lf 3277083) (lf 129752305074196) (lf 1543626759)) (node (lf 128104984289447) (lf 102266661453876) (lf 128104984289447) (lf 128104984289447)) (node (lf 35737953509409) (lf 9150593984532266614870) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040943843) (lf 990868892963012620) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136283283) (lf 3359079) (lf 1044938478380875808) (lf 117110136283283)) (node (lf 11879702695) (lf 9371900836136794882072) (lf 11879702695) (lf 11879702695)) (node (lf 16107962574) (lf 1112477078286237708) (lf 16107962574) (lf 16107962574)) (node (lf 16175177961) (lf 990895281242079292) (lf 16175177961) (lf 16175177961))) (node (node (lf 103914386186381) (lf 954870333587488792) (lf 120958896275516) (lf 103914386186381)) (node (lf 101716973625493) (lf 1144052854287220860) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 990876586591281178) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 8117360102938608271372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454623) (lf 1035951072684589152) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026797) (lf 7084387489496965791790) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 1071953475719815216) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808625) (lf 8117360104038119899150) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 106507) (lf 3211569) (lf 9445453626350655242266) (lf 106507)) (node (lf 15772016813) (lf 123159530176596) (lf 15772016813) (lf 15772016813)) (node (lf 141300197695649) (lf 135802302988339) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091627) (lf 1062927586512699406) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893319) (lf 3482023) (lf 9445804910420125663264) (lf 10268893319)) (node (lf 1450033) (lf 783720903631814700) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 1153019920293822476) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056437) (lf 1062971566977810526) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615939724) (lf 1008913530189774888) (lf 130856782774366) (lf 8117414157133615939724)) (node (lf 1515699) (lf 9297996775047603634216) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 1112492472791433248) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 1044956069225005068) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15235080355) (lf 94568200896536) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187757) (lf 9371810779537410097204) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852630117) (lf 14898937907) (lf 7852630117) (lf 7852630117)) (node (lf 116061638510497148122693696) (lf 8707854072781503954958) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 9961593097067773902854) (lf 3309885) (lf 122056126218266) (lf 9961593097067773902854)) (node (lf 59927477755949) (lf 136354743648356) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679555) (lf 135800692998180) (lf 1679555) (lf 1679555)) (node (lf 69826572574767) (lf 792718205939744794) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094446217) (lf 3391869) (lf 140748495257636) (lf 101715094446217)) (node (lf 97318524526761) (lf 1135002774078980142) (lf 97318524526761) (lf 97318524526761)) (node (lf 794711) (lf 1112510063769780238) (lf 794711) (lf 794711)) (node (lf 8121131109) (lf 8707529812508821061644) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606352326811) (lf 954870335466537012) (lf 1062977070307311710) (lf 122606352326811)) (node (lf 4362543157) (lf 9297969755648862617644) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 792723697793630244) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719037) (lf 6936642382528994508814) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413499013) (lf 15033663584) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100905971869) (lf 8855446067257749012544) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611172) (lf 127558113525811) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141303956250817) (lf 8117261028144852451348) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 155655) (lf 9482770506746634698944) (lf 6493974571253223391252) (lf 155655)) (node (lf 8412490009117514285188) (lf 17046929534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 9371981922920320254016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777063) (lf 1062970466325332060) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113811198828687) (lf 3440961) (lf 1044956070164529178) (lf 113811198828687)) (node (lf 59927477723149) (lf 139654083887216) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 103366106611772) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332299202606) (lf 127553684701210) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 828746454143238280) (lf 3408255) (lf 9445723847825856102436) (lf 828746454143238280)) (node (lf 132504104607919) (lf 1144013271868620852) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120885273) (lf 1071955127135223822) (lf 8120885273) (lf 8120885273)) (node (lf 8389566517) (lf 6936669403027247153164) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 1144021519816441908) (lf 1153051262549229676) (lf 122608365609119)) (node (lf 4362543129) (lf 8412580083304722071596) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 846766897885577252) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527037) (lf 8781316789903305113614) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 106501) (lf 3260687) (lf 96766955749396) (lf 106501)) (node (lf 8486285992611741450374) (lf 136350985551916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 9371954912317672259668) (lf 17114325179) (lf 17114325179)) (node (lf 1080992019110461608) (lf 1112519965682810988) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1220629) (lf 3195229) (lf 8191093047033168429088) (lf 1220629)) (node (lf 130304007577741) (lf 7895981166252251250712) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958095) (lf 15570370679) (lf 1958095) (lf 1958095)) (node (lf 70926084186161) (lf 999889286357303332) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 981871590655615122) (lf 14362894422) (lf 1044956071640924208) (lf 981871590655615122)) (node (lf 1482931) (lf 1144031963566293078) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 1062930883906732052) (lf 6376087635) (lf 6376087635)) (node (lf 2040055) (lf 6493992581253686394892) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293657) (lf 1008922877850550356) (lf 53330676293657) (lf 53330676293657)) (node (lf 11585104750433446281242) (lf 9150611975841031946284) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8657838175) (lf 846775148047990832) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 8707583856803861233678) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3211553) (lf 8707854076080038838292) (lf 10134610055)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691421857) (lf 9372063005305799114848) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 1152998479548645388) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3178861) (lf 130852622024736) (lf 117110136348821)) (node (lf 131403519221927) (lf 9150666008041444212760) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 12013633548) (lf 14698602707) (lf 14698602707)) (node (lf 17248952553) (lf 14899282014) (lf 17248952553) (lf 17248952553))) (node (node (lf 121506840682645) (lf 1144021517937393688) (lf 140750105870396) (lf 121506840682645)) (node (lf 134702322458773) (lf 8855392005370522796062) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 1071955127940530202) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 103363488743436) (lf 8389615707) (lf 8389615707))) (node (node (lf 864779649745649816) (lf 1080989267981631588) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221977645) (lf 8265096203806836424750) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564941984) (lf 16577429564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 103363622961166) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1206988890263601156) (lf 3473717) (lf 8191093043734633545754) (lf 1206988890263601156)) (node (lf 15772115107) (lf 139652204838996) (lf 15772115107) (lf 15772115107)) (node (lf 9445602264933595480224) (lf 98415821258766) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091565) (lf 738671711876317204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429708439) (lf 3539315) (lf 8707655926492527198244) (lf 14429708439)) (node (lf 62125695688745) (lf 963864888726962220) (lf 62125695688745) (lf 62125695688745)) (node (lf 134154714497172) (lf 738668407637180430) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023651) (lf 140753058726016) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165851) (lf 878307491996762156) (lf 130857722298476) (lf 52229017165851)) (node (lf 1564851) (lf 8265096200508301541416) (lf 1564851) (lf 1564851)) (node (lf 139103053652125) (lf 990879885126164512) (lf 139103053652125) (lf 139103053652125)) (node (lf 68726792364093) (lf 8781650055176219508748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894308389) (lf 123155503644696) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 9150449853951027707962) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474425509) (lf 15839158380) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002305) (lf 8781650056275731136526) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1044923084412551188) (lf 1335429)) (node (lf 3154452519) (lf 123155906297886) (lf 3154452519) (lf 3154452519)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846502) (lf 1153057309057876060) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 113261375897743) (lf 3227973) (lf 8707863086577828479002) (lf 113261375897743)) (node (lf 15906250925) (lf 711654513232298008) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 1114231) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203907735727) (lf 738678308946083872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404224882845061103626) (lf 3277185) (lf 1071984265669754916) (lf 10404224882845061103626)) (node (lf 132504104607913) (lf 1080966175620202554) (lf 132504104607913) (lf 132504104607913)) (node (lf 991317) (lf 738671706172063764) (lf 991317) (lf 991317)) (node (lf 16712114389) (lf 8707556834106585333772) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 1080971125435793466) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622761) (lf 9371810775139363586092) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 16577232932) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 6936669404126758780942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 8707655917696434176020) (lf 9463472261)) (node (lf 10920724719606218145828) (lf 102266258800686) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1581121) (lf 9371972926716181774420) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 666609719791747084) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645284720658) (lf 3342685) (lf 96767761055776) (lf 10182981059645284720658)) (node (lf 130304812884109) (lf 7822284261949826400280) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714383) (lf 130851011412019) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363561) (lf 11812274224) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88521223397525) (lf 16107724912) (lf 1044957171152568368) (lf 88521223397525)) (node (lf 1482805) (lf 1144037461124431968) (lf 1482805) (lf 1482805)) (node (lf 8255135771) (lf 738675004706947098) (lf 8255135771) (lf 8255135771)) (node (lf 2039929) (lf 8191093036038052151308) (lf 2039929) (lf 2039929))) (node (node (lf 1297089473536073758) (lf 1135023667417153620) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 16845873339) (lf 9298276000423524368428) (lf 16845873339) (lf 16845873339)) (node (lf 6510321697) (lf 990888681219186736) (lf 6510321697) (lf 6510321697)) (node (lf 9445881518900173848766) (lf 90169483231246) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92919001325701) (lf 3309861) (lf 8781650059574266019860) (lf 92919001325701)) (node (lf 128104984289417) (lf 123158187999296) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197744801) (lf 9298276037806919712880) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129722662957) (lf 738668413341433870) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 8781641058972081029152) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 1080950782457413662) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 999897532962947084) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 17180983424) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 103914386137229) (lf 125357413072996) (lf 122060555403356) (lf 103914386137229)) (node (lf 9002839869819446395028) (lf 7084333443002902364200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1567320846489067610) (lf 806234503990509600) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599019) (lf 120955675049996) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079192) (lf 1135039060579942512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11658630518499585720364) (lf 9298194936729743179822) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15772459235) (lf 127555966754876) (lf 15772459235) (lf 15772459235)) (node (lf 70926889525345) (lf 120955809267726) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 94568470126724) (lf 3522871) (lf 96767358402586) (lf 94568470126724)) (node (lf 128655344107682) (lf 139652339056726) (lf 128655344107682) (lf 128655344107682)) (node (lf 1859779) (lf 84671523119130) (lf 1859779) (lf 1859779)) (node (lf 8855504637150434525356) (lf 990873291009523732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214797333) (lf 3424633) (lf 1044938478649311268) (lf 2214797333)) (node (lf 62126769446957) (lf 1135001674567352364) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 846754799298174990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 78074720927756) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 8781650099156684619868) (lf 52228882915343)) (node (lf 1564823) (lf 8264925065921484406828) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 135805256597536) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768237) (lf 1153049057351958540) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 95119098552483) (lf 11544002604) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557138605) (lf 7896161332227578953792) (lf 106115557138605) (lf 106115557138605)) (node (lf 134705812644005) (lf 16577839214) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224751857) (lf 1153049057486176270) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 6493992585651732906004) (lf 1597575)) (node (lf 11745435815) (lf 116559507521576) (lf 11745435815) (lf 11745435815)) (node (lf 8523341871) (lf 8412679184486756958292) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404841) (lf 1071978769118249054) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812111379) (lf 3162443) (lf 1071984264998666266) (lf 1812111379)) (node (lf 12684992653) (lf 864776900563173400) (lf 12684992653) (lf 12684992653)) (node (lf 15906611405) (lf 120955406835804) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017742) (lf 990879888079290400) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590957989897410068490) (lf 13087522846) (lf 8707709976285125509168) (lf 85232590957989897410068490)) (node (lf 1080969475564880044) (lf 1135012669683630144) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 794649) (lf 1112485874916261908) (lf 794649) (lf 794649)) (node (lf 16980549813) (lf 6493974566855176880140) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 963877535526600768) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526425) (lf 8855392013067104190508) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 999889283538378788) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872510601273245884) (lf 8781343811501069385742) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 120956211920916) (lf 11074117765)) (node (lf 92919941079177) (lf 125356003328046) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738221944865) (lf 9298276022413756923988) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 792710509358350348) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516071190675) (lf 3342687) (lf 8707655924293503942688) (lf 99516071190675)) (node (lf 34637904994319) (lf 8855392002071987912728) (lf 34637904994319) (lf 34637904994319)) (node (lf 15034073292) (lf 140749501956224) (lf 15034073292) (lf 15034073292)) (node (lf 141303419363505) (lf 1062946278210371632) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86322065875085) (lf 878294296514854936) (lf 1062977067220303920) (lf 86322065875085)) (node (lf 93091568007182266614972436) (lf 1144046257217454192) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846135515) (lf 846761396367941658) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 9445471633052583362572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863954589) (lf 1135024766928781398) (lf 123705863954589) (lf 123705863954589)) (node (lf 9224227824150620029082) (lf 7084360467899201519662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025212065) (lf 127555362750512) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841393) (lf 8781388847497343172622) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 756688309476966532) (lf 3457321) (lf 8781713109969049321492) (lf 756688309476966532)) (node (lf 8560118009301034123400) (lf 138551351017536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197728417) (lf 135799215906830) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788193594314407980) (lf 990869992474640398) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5838675991) (lf 3285391) (lf 1062977066146562080) (lf 5838675991)) (node (lf 131403384938639) (lf 783718704608559144) (lf 131403384938639) (lf 131403384938639)) (node (lf 958549) (lf 1062947927746248716) (lf 958549) (lf 958549)) (node (lf 1007667) (lf 1071977666720940124) (lf 1007667) (lf 1007667))) (node (node (lf 6936696433977169445004) (lf 1008913529518686238) (lf 140752253354076) (lf 6936696433977169445004)) (node (lf 417831) (lf 7084360464600666636328) (lf 417831) (lf 417831)) (node (lf 139103322218715) (lf 846764694902824992) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 130851279847436) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 11658900734477227950124) (lf 8265006135112823734324) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876069) (lf 14765416540) (lf 1876069) (lf 1876069)) (node (lf 70926621089857) (lf 130851414065166) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 918828892453707908) (lf 3522875) (lf 8117414153830718210074) (lf 918828892453707908)) (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 90169080700964) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 1071938084302340116) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 3187075) (lf 15570599972) (lf 88520954929289)) (node (lf 11216124835161333678124) (lf 864786796436258862) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 712789) (lf 16577052686) (lf 712789) (lf 712789)) (node (lf 1728691) (lf 81373255860236) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615255) (lf 1080971124630487086) (lf 8781713149551467921500) (lf 88521357615255)) (node (lf 2023575) (lf 7084360466799689891884) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 1112519960582537248) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180221) (lf 5682263785514463297550) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413531813) (lf 12886179904) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 9298113881832055013440) (lf 139101174472877) (lf 139101174472877)) (node (lf 1062977070778040484) (lf 17181892736) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304224686273) (lf 6051225691885624573972) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 8191093040436098662420) (lf 873787397950718084)) (node (lf 15503515811) (lf 116559775957036) (lf 15503515811) (lf 15503515811)) (node (lf 12953575583) (lf 8412724220483030745172) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899561) (lf 130857454428270) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3293515) (lf 6493992592248802672672) (lf 14161191059)) (node (lf 97318390243469) (lf 1116978479696379928) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 122054918463582) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 792723703497883684) (lf 1974385) (lf 1974385))) (node (node (lf 120409073885339) (lf 13087703092) (lf 129754184122416) (lf 120409073885339)) (node (lf 434227) (lf 1080980469271363668) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 9933086740) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 1044923083875680268) (lf 991351) (lf 991351))) (node (node (lf 8191210140077751713934) (lf 1116999922857476160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622809) (lf 8412724198492798189612) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1062947929356861476) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 6936696425724523053070) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617368583) (lf 3326235) (lf 130851816718356) (lf 2617368583)) (node (lf 128104447402121) (lf 105565196386356) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862469153) (lf 9371954913417183887446) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 999876092217769996) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339658901) (lf 3408231) (lf 120957017227296) (lf 99516339658901)) (node (lf 12819243183) (lf 8265105198911463276568) (lf 12819243183) (lf 12819243183)) (node (lf 16107962572) (lf 806234502648332300) (lf 16107962572) (lf 16107962572)) (node (lf 132507057856689) (lf 999902480496836668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 121506572230797) (lf 1008913529116033048) (lf 122058407919676) (lf 121506572230797)) (node (lf 134702591025317) (lf 7084324430306089467934) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070875) (lf 1112510064575086618) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 8191147079233580695564) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 106113677893785) (lf 1080987068958376032) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311931) (lf 9150422825756193669166) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 1071955129416925232) (lf 17248821469) (lf 17248821469)) (node (lf 70927023808609) (lf 8191147080333092323342) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 122891) (lf 3260721) (lf 6493992588950267789338) (lf 122891)) (node (lf 12550774947) (lf 125358553464916) (lf 12550774947) (lf 12550774947)) (node (lf 141300197630113) (lf 2023475) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639781) (lf 1071934785767456782) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429659287) (lf 3359091) (lf 6936768495413189017636) (lf 14429659287)) (node (lf 26941189365801) (lf 810742501396086828) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 1153057303689166860) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007267) (lf 1071978766232567902) (lf 2007267) (lf 2007267))) (node (node (lf 8117414155484147122316) (lf 1026927928699289640) (lf 140752387571806) (lf 8117414155484147122316)) (node (lf 1564857) (lf 9150449844055423057960) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 10737836064) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8707854071681992327180) (lf 2072701) (lf 2072701))) (node (node (lf 1859747) (lf 95667712540696) (lf 1859747) (lf 1859747)) (node (lf 106115557187741) (lf 7896161325630509187124) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 1900595) (lf 7315693605) (lf 7315693605)) (node (lf 116061638501487749844697152) (lf 8781641049076476379150) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 9961593105863866925062) (lf 3326269) (lf 15570518042) (lf 9961593105863866925062)) (node (lf 59926672416781) (lf 138553766936676) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794253) (lf 96766150467632) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 846761401468289050) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 3416479) (lf 8191345250811324891172) (lf 101715631349897)) (node (lf 106114751783085) (lf 837768497206870068) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967255) (lf 999877188910473230) (lf 8120967255) (lf 8120967255)) (node (lf 8121131093) (lf 8781316788803793485836) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357582479) (lf 963877534721294388) (lf 1153049062854885470) (lf 88521357582479)) (node (lf 3825639465) (lf 7084387488397454164012) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 806241101328810020) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 81373390077966) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 15302099044) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905906333) (lf 9150593972437638709312) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 127558114238556) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 1044919785877618708) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 9482770504547611443392) (lf 6936696429023057936404) (lf 9518673074317735018500)) (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 9150666030031676768320) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365787996386) (lf 1112518865097424988) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 95668115988614) (lf 3547567) (lf 8707854079378573721626) (lf 95668115988614)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (node (lf 1794243) (lf 103363220791356) (lf 1794243) (lf 1794243)) (node (lf 140203907735787) (lf 1062934183582466074) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 828750302635278472) (lf 3441023) (lf 8707863092075386617892) (lf 828750302635278472)) (node (lf 106114751766697) (lf 864793393506025530) (lf 106114751766697) (lf 106114751766697)) (node (lf 794709) (lf 1152999578522771470) (lf 794709) (lf 794709)) (node (lf 7852564533) (lf 84671790792716) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 954870335869190202) (lf 9445804952201567518828) (lf 87421577519247)) (node (lf 8120705081) (lf 8855301941074556616748) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195679) (lf 11006271524) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664395965) (lf 9445399576558056931342) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3293455) (lf 8117360107336654782484) (lf 2483200005)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 8855464092651374805076) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129425576) (lf 1153051258992459884) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46732801155093) (lf 3244381) (lf 1044925284241145888) (lf 46732801155093)) (node (lf 103915460010125) (lf 8264916047727113371672) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695887) (lf 16577790088) (lf 1695887) (lf 1695887)) (node (lf 1657395039200723052) (lf 1062939681140604964) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 981886983952629915) (lf 15033983072) (lf 8707854091473201627184) (lf 981886983952629915)) (node (lf 1532083) (lf 1080987066341130336) (lf 1532083) (lf 1532083)) (node (lf 8255168603) (lf 1071955127537877012) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 6936714439023520940044) (lf 2089207) (lf 2089207))) (node (node (lf 1297071879269629976) (lf 1026937276360065108) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12819341499) (lf 9371972904725949218860) (lf 12819341499) (lf 12819341499)) (node (lf 6510338081) (lf 11811577904) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106334) (lf 8781370833098833657870) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 8781641052375011262484) (lf 11208351879)) (node (lf 128104447385737) (lf 138550948364346) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744829) (lf 9372081019704308629600) (lf 141300197744829) (lf 141300197744829)) (node (lf 68726792478821) (lf 666610819303374862) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 140748226822176) (lf 6641530511650192507012)) (node (lf 131404458762415) (lf 774706007795662878) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 16577036300) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 1900680) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 103914654638221) (lf 107213927710764) (lf 1044956072446230588) (lf 103914654638221)) (node (lf 6936804533563976614036) (lf 8855446048566051340318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057749) (lf 1112519960179884058) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 8117414146134136815628) (lf 8389615675) (lf 8389615675))) (node (node (lf 1008894837821505688) (lf 1135032463510175844) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723839311925) (lf 9150539919346505515054) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913040483) (lf 990895278289027123) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590897) (lf 8117414147233648443406) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 147337511018506) (lf 3359031) (lf 8707601877799440515098) (lf 147337511018506)) (node (lf 102266259734690) (lf 123159664394326) (lf 102266259734690) (lf 102266259734690)) (node (lf 9445602264933327044768) (lf 98416223911956) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127590605) (lf 792714907404861460) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642887) (lf 3252619) (lf 8781442902787499622436) (lf 14429642887)) (node (lf 62126769446959) (lf 1008900885000749100) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 806234502782550030) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 1071986462813962348) (lf 2023635) (lf 2023635))) (node (node (lf 18144022421519) (lf 954870334929666092) (lf 140753327095916) (lf 18144022421519)) (node (lf 1466535) (lf 8265105207707556298792) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 1112510064977739808) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 9445732841830971326476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528894341157) (lf 125354526933016) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399599773) (lf 9298023806540972556346) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497681061) (lf 16577822828) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969585) (lf 9445732842930482954254) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 8707583860102396117012) (lf 1597573)) (node (lf 6912548903) (lf 139648580960286) (lf 6912548903) (lf 6912548903)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 136904835916005) (lf 127558247759923) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837191354310790) (lf 3260741) (lf 8781650062872800903194) (lf 927837191354310790)) (node (lf 12684992677) (lf 774704908015599640) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 2023560) (lf 1810637) (lf 1810637)) (node (lf 140203773485231) (lf 792721504474628128) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404368998033136959498) (lf 3309953) (lf 1153049058962571300) (lf 10404368998033136959498)) (node (lf 864788446912544936) (lf 1135009371148746810) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 696345) (lf 806234503185203220) (lf 696345) (lf 696345)) (node (lf 16712114357) (lf 8781343810401557757964) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 1135014320964337722) (lf 122606218043535) (lf 122606218043535)) (node (lf 12416622745) (lf 7896161321232462676012) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 990882084149420068) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345000124) (lf 84671925010446) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3227925) (lf 103364025614356) (lf 10000343173)) (node (lf 1333096278779019300) (lf 105564793733166) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 35738356162593) (lf 9150666041026793046100) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449976939) (lf 693631317556019212) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 3162463) (lf 8117360113933724549152) (lf 10182981059645083369476)) (node (lf 8707709976289488437388) (lf 8265006119719660945432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079631) (lf 130853897306222) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 990888684172312624) (lf 16175194345) (lf 16175194345))) (node (node (lf 88521223397517) (lf 16644595832) (lf 8707863098672456384560) (lf 88521223397517)) (node (lf 33538661720085) (lf 1117018062383415396) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 806234503587856410) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 1044925282898968588) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1297089473536073752) (lf 1144030866671910996) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 138001394393243) (lf 9372062976718496792620) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 1112510066051481648) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 8117306060842591354894) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 756688309476966532) (lf 3375401) (lf 1062977065341255700) (lf 756688309476966532)) (node (lf 128105521160329) (lf 126456722931776) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115557171361) (lf 9372063014101892137072) (lf 106115557171361) (lf 106115557171361)) (node (lf 68726792429613) (lf 792711608869978126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 9445723845626832846880) (lf 7822230220957683957892)) (node (lf 12819226767) (lf 1116979579476443166) (lf 12819226767) (lf 12819226767)) (node (lf 696403) (lf 1112511163147206668) (lf 696403) (lf 696403)) (node (lf 1007733) (lf 999920072682881116) (lf 1007733) (lf 1007733))) (node (node (lf 121506572181645) (lf 131954482839664) (lf 15571058780) (lf 121506572181645)) (node (lf 9002857884217955877012) (lf 9150368779262130241576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1567320846287716436) (lf 1112479278651703328) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599003) (lf 122055186694156) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880453062808) (lf 1144046259834699888) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 95509714830349899919687724) (lf 9298276001523035996206) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15369789603) (lf 135805256826940) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525313) (lf 122055320911886) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 112160656171140) (lf 3359035) (lf 8117360110635189665818) (lf 112160656171140)) (node (lf 128655344124066) (lf 125359358771296) (lf 128655344124066) (lf 128655344124066)) (node (lf 827477) (lf 135800021909530) (lf 827477) (lf 827477)) (node (lf 9298240007368015970476) (lf 999880490264281108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825475609) (lf 3449251) (lf 8707709969688055742500) (lf 3825475609)) (node (lf 62126769446953) (lf 1144008873822109740) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254360342678) (lf 846775145766289422) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056371) (lf 8117206980551277395980) (lf 2056371) (lf 2056371))) (node (node (lf 52228882882575) (lf 1008913530592428078) (lf 1062977070173093980) (lf 52228882882575)) (node (lf 2023615) (lf 8412499018511429255212) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 1062947929088426016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768221) (lf 8781713105571002810380) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517145063587) (lf 11678220334) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138589) (lf 8265096213702441074752) (lf 106115557138589) (lf 106115557138589)) (node (lf 134706081079461) (lf 17180917811) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751841) (lf 8781713106670514438158) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 6936714443421567451156) (lf 1335443)) (node (lf 11342766215) (lf 131952670539816) (lf 11342766215) (lf 11342766215)) (node (lf 8523341855) (lf 9150548947436481200212) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915945) (lf 1153057309192093790) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570207763) (lf 3195211) (lf 1153049058291482650) (lf 5570207763)) (node (lf 15906349229) (lf 954848893110747160) (lf 15906349229) (lf 15906349229)) (node (lf 14832738445) (lf 135804451094620) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 999887087334047776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87421711769747) (lf 13087604776) (lf 120958090969136) (lf 87421711769747)) (node (lf 1080969475564880040) (lf 963886878959517780) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967193) (lf 1112492471986126868) (lf 8120967193) (lf 8120967193)) (node (lf 16443547861) (lf 6936696424625011425292) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 1008913531800387648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 999897534573559844) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 9445426598155821203470) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 122055723565076) (lf 11074183301)) (node (lf 128104447402149) (lf 131953073193006) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862567473) (lf 9372062998708729348180) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 846753704886894604) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339626131) (lf 3514795) (lf 103364830920736) (lf 99516339626131)) (node (lf 61026184060943) (lf 9150539907251877609496) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107815116) (lf 1112467182681440268) (lf 16107815116) (lf 16107815116)) (node (lf 16175194289) (lf 1071953477465129008) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914386186389) (lf 878296495538143256) (lf 1071984266475061296) (lf 103914386186389)) (node (lf 103916265447589) (lf 1135043456009207928) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 846761400327438362) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 6936768482219049484300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 106113677910169) (lf 1144031966183538774) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548349) (lf 9150395804158429397038) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 1062947930162167856) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841377) (lf 9445471634152094990350) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 92369178402950) (lf 3522857) (lf 9445804903823055896596) (lf 92369178402950)) (node (lf 11745468579) (lf 139650862661696) (lf 11745468579) (lf 11745468579)) (node (lf 106115288670369) (lf 135800423866400) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788191944845590572) (lf 999877191729397774) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893331) (lf 3309935) (lf 1153049058694135840) (lf 10268893331)) (node (lf 131404458745999) (lf 864783497901375528) (lf 131404458745999) (lf 131404458745999)) (node (lf 696341) (lf 1112518859728715788) (lf 696341) (lf 696341)) (node (lf 111830139851395718072385586) (lf 1153042460013756508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8117288054694580748428) (lf 1080971123556745246) (lf 15571075166) (lf 8117288054694580748428)) (node (lf 417815) (lf 9297969753449839362088) (lf 417815) (lf 417815)) (node (lf 123709890977949) (lf 846775146974248992) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816699) (lf 140746884644876) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 10470227992) (lf 15235063971) (lf 15235063971)) (node (lf 11658900736126696718380) (lf 9150449850652492824628) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 7315693667) (lf 14764925020) (lf 7315693667) (lf 7315693667)) (node (lf 70926620958785) (lf 140747018862606) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1171471) (lf 3195197) (lf 8781496940485470027802) (lf 1171471)) (node (lf 59926672416805) (lf 126459138850916) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486246157188972554) (lf 98417297653796) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 62129856929839) (lf 1153002877595156500) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954912905) (lf 3219847) (lf 129753378816036) (lf 88520954912905)) (node (lf 11216124835161333678120) (lf 954858788983832622) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120885333) (lf 990869989521514510) (lf 8120885333) (lf 8120885333)) (node (lf 9224480056518695862450) (lf 8117234002149041668108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357615247) (lf 1144021519413788718) (lf 9445795936206219739228) (lf 88521357615247)) (node (lf 9076653869361316282518) (lf 8264952087519248678956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 1153009474127421472) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067049149) (lf 5903624714399380570126) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 95119098552453) (lf 14228357204) (lf 95119098552453) (lf 95119098552453)) (node (lf 103915996946589) (lf 9371900858127027437632) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099005867797004452) (lf 999920075568562268) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304224555201) (lf 6493947549655459119124) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 8707601874500905631764) (lf 1089541)) (node (lf 11745419399) (lf 123156845821996) (lf 11745419399) (lf 11745419399)) (node (lf 17114341567) (lf 8855446078252865290324) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803241) (lf 135805659840622) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403111059) (lf 3342667) (lf 6936714450018637217824) (lf 10403111059)) (node (lf 130304007577765) (lf 6420241640352802766872) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989263) (lf 135804585312350) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202605) (lf 846766899026427940) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 102815008776339) (lf 13087752250) (lf 130853695766576) (lf 102815008776339)) (node (lf 483379) (lf 1117009266290393172) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 990890334245060628) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 8707583855704349605900) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 1153019921904435236) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 87970459942926) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 140747421515796) (lf 9597689991)) (node (lf 97318121808009) (lf 116560312827956) (lf 97318121808009) (lf 97318121808009)) (node (lf 96716463925156082222497824) (lf 9150666042126304673878) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1958123) (lf 127552745177100) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 3424615) (lf 122056528871456) (lf 117108525703317)) (node (lf 11879702671) (lf 8855401009271242670104) (lf 11879702671) (lf 11879702671)) (node (lf 14430150867) (lf 806241099718197260) (lf 14430150867) (lf 14430150867)) (node (lf 17248952557) (lf 127555966402620) (lf 17248952557) (lf 17248952557))) (node (node (lf 121508719730843) (lf 1026927927625547800) (lf 15570796604) (lf 121508719730843)) (node (lf 103915996881045) (lf 8264916051025648255006) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569883) (lf 999897533902471194) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 1044931879968833548) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123705863938201) (lf 1135030264486920288) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 9297996778346138517550) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101304993) (lf 1112519961656279088) (lf 15101304993) (lf 15101304993)) (node (lf 70927023808577) (lf 1044931880103051278) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 221195) (lf 3309873) (lf 6936714446720102334490) (lf 221195)) (node (lf 15772115117) (lf 126458065109076) (lf 15772115117) (lf 15772115117)) (node (lf 7121298999747529801888) (lf 98415687041036) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639725) (lf 1152999579060273166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 3424627) (lf 96768029491236) (lf 10671546515)) (node (lf 35737416622125) (lf 837764099160358956) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184283858) (lf 666610813599121422) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 1153043559525384286) (lf 2007251) (lf 2007251))) (node (node (lf 8117414157133615890572) (lf 1080971124227833896) (lf 15839592556) (lf 8117414157133615890572)) (node (lf 1515687) (lf 9298023796645367906344) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 12013797408) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492573) (lf 8781641047976964751372) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 8265096207105371308084) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 1900723) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002361) (lf 9445723835731228196878) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9961593105864873598986) (lf 3350935) (lf 129752707727386) (lf 9961593105864873598986)) (node (lf 33538124849165) (lf 139653278580836) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925325) (lf 98418102960176) (lf 1925325) (lf 1925325)) (node (lf 110621361578709332567834702) (lf 10335879194) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 1044956070835617828) (lf 6789122479188201341064)) (node (lf 132503030849709) (lf 864790094971142196) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272537) (lf 127552878698510) (lf 6510272537) (lf 6510272537)) (node (lf 8121131061) (lf 9445399575458545303564) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606352326807) (lf 1008913530995081268) (lf 8781713150650979549278) (lf 122606352326807)) (node (lf 3825639449) (lf 9297996777246626889772) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 1112485875990003748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 8117234003248553295886) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 16107405424) (lf 125906229436549) (lf 125906229436549)) (node (lf 7084401006900703232156) (lf 9298167925027583557696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208400242012121219110) (lf 135805257089116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141303419248833) (lf 8707556838504631844884) (lf 141303419248833) (lf 141303419248833)))))))
set_option maxRecDepth 524288 in
private def p34818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c7e2d6854aa63b16c40d6531b81b249fa953c18b254d4b3e40292cf0d3120b647b882ca6330db422f53178d5e457a900c0d924014c5640c9313909206ba988c0ed01554c3e35784b2a617205447b884526154c36057882f91ce20ba41ac83511ea2222985c1a70a2a4be2984c1d5040d4c1e236864109194c1632193038c821bda980c6c509654bfe41a88f510854bf616992b8a4e314c4938484b90fe212a929c72b24a54bee31e863b0ded4be621a81aca5ef09bc009808ea5eb0abc50d52f382f64a92611c5ab18454bc629e81268ef7077413745bb8b761dea977c7a50b2d4bb601880fd04860162975c5c325d31acc25d52e7891e16fc25a52e58d664b8e3d08698a5c31c243c952bf806a4afa96fc46d0ded4b760ea8266a5b7075410052d58b6e12ca5adc12f25aa01ba43bc8f710ed2d5e5ad83b916ad4b661ca845ea5af16842a652d588fa0492969c5c324e94b462dc84b4a59f0ac421682f4a59b002c09452cb8b4e06b2964c59d09694b1e1489206a56700d40ea92b2a58b00fc8cd487991aa21e2961c27b04f23d4a40ec87f10394b06009808aa57f0a4403a479f8d5a1e7c34c484991aa212295ec85b05e94a5631f826f252a09aa95dc8f711494ae631f8698917f22fc4778906a56f002404452b58c7e1232959c29104014ac6169863f23dd4abe389878ca55b026c3ca52ab807e0222954c63f04dd4a9e04d92a58a7a0492951c497029201ba950c47d08f24a7e39587270b214a760ea801c8c130d9c3798608a5370b2404552998756049a94bd281012a495a41dc8d510754a560ea82aea527075413752918306165a3bdc7a10b2d1dc63b8877b0ded4a3e147928d83aa0812942d28500c94a2e32a92898b3222aa22dc44d08b60dda943c32b06520072942d19f0ca94a0e169808a90bf22cc42f51d7892a475a940c05b0042018a93fc05300a20e6408148cd82fa06041bb4599916623322cac59909061652345c4850916164a343c68b0d0e123293ec0e109d9488e393842524451eae39387aaa4f70fa43a8878ca4f31d0c38f87b50cf61e6a93bc325017a0e3c1a552758d6612e2939c36106ba0672938c5b50ad9227e44f8476a4df0fb40634901899a159a46dc8db120149b6410926b91ee231a8dec725237949a61ce91bca4cf187c9305265883e1fa4233526386c20d740c9490392062402912d22508814986392839b0e71497e294816d021d49761b68466a4b707042325259a4a20192445c8f71115495e0879255a346204a929c4bf09dd494640e887f1125493e1b8819290df240c437524d8c2a492e10c860aa493178c37b524783320cca910c72507364882922c7250c3a1ce2921c7110cc21e2a920c72507361c2430f8738a47f10a434b523d8726107c1868460a4771c541a64333863a0cca91cc7270e961e9a46dc90311d1203e40788710745215646d88548ccb19943c85237910a23b647788eca46b1c443c7434f864a0d3a919c32507160d2a0ccc86311d506560ca836d033148c60d4922f902a48b647b8844a4571c543c748c191b62302914c7250e16489c1af873891bb1c9438783910e71204640888dd0dad489e2e5860aa44b220c431c8fd10c5488e3ab87aa90cf2044433835890a723bc42948bb920622ea910c7090e71236646d88d8a43f1bbc1bb521d8e320d3221fc881087d486e39384290f561eb43779219858a0dda90bc3270e4e1d5c37b52158e42171c3004349864a0d221a6c3250699484e3a383a3863e0e8a908c74b0f51483e31c91eea3eb05140e751ef83aa09a27bfc0ab189f223c418c8d51061313625f84e48f2b14dc0924347864a0d1a3c8c7950db61e422fdc7250e1647d22fac72523dd11a62fa86dd0bf5042626884d71efd0406084836102011196234835d08c9301e6038c4d0f72313a906c17b2417026c09252098fd6107c3d55207806a4672902c107020a05060a09203806601ba900c395036e041a22cc45908960dda8ffc2ab093200d403851fd91922236473888ca3f7125c019814f00dd1cfe392839b0e7d13a61c983990399138627086df09d147e636d86ed09bd47de14e8070a3eb0e6c39e51eda3da2adc56084f3158547ce06184e4a3e30e7439f51ef873a1cf28f6d1eb157a13dc55951eb89fa142455851e98e161cda8f3c02304ea01948f2c2f323c7205447b885aa3c30b0434b51df8716118a8eec81923b7235445451d9843a086c34b51d78c7212328eac2990cd9474e07b80c6a3a31b0c25c51cf83d62244426c8b31099473629c86f6a3970ea40bc8122a3931aac319866ca38f0adc03e51c5894e12da8e1c53d0919470625286af096d019602d8064a37f1aec33651bd8e121cea03ec05d00f946ee145919ca3730afc04551b7802600348dac24d00a546ce02980510732094a8d8c6a10ca546be11f8052a35b091c02951ab89221aac8d4c4a5096d469e409881f91ea207a8d2c0f506ed468e47a8834a34320dc47b8820a33f2334459881aa33b124c038519b894e022a25ec47f090a12d225dc4bb08f212f2381c5470e061daa8ccc72904320dda8cbc4250eae0ed28cac4ad011d15961f5856502bd464e1ca81bd02051a46393869123230884306518f843218228c6c37b063a079c1e28330a3170374276423b849608ec1bb518986f60ee422041f7891207b60f681f70039) (ReplayFast.packedGroup 6 0x50a63be866ea84f207444f542585a609baa11c895116150862a083b30251507e146866ca7130e4439d40d1a7120d2a065c0d10016032aa0ec2930409506e29a85372681506629f86f6a5df4bbc16482d5030205f4466823b08ae0c5aa0bc1772785505614c8070a827205403254118492013aa07c4950efa19a2a06c7af1009502e4098064a8132024403874b0f5d501e21287570f5d49262f49248a80b11e4242866c86b323041ac5403811201141bb5401897e13b29fad3f50cdd4ffe41d8476a7fb175433653f58d7a4fd29fdc2bf241d4fe62918112a7ef14742a551a581fa46929e9c51d27a54fd62fb8670a7e7224c9f8c81d00c54fbe4098062a7db1af42f5866ca7d710849a053e98b56154241ac83527b501b601a829d00d94f9e123804ea79700a49e553e58f4216429f1c75907694f861bb93df81be038c00e53dd9076209403d53db812a043a9ecc75f0d4a19629ebc6470a9d20d641a93a8a7ab004402851c38952470a9e9c59f0a954f46051801ca79f1d7c3528654a79300d49e453cda706013a9e5c65323fa4ea29e4c29100d94f1e41988cea78b0b0418b460383ae180a9e1c12d24154f0612693bf81ee015a9dec6ed09dd4eee15e8376a77313442384883849a0c5a438c87111054ede01f9396a76b147444f53b3804201929d8c4d10a914ebe23a854ca5a704b496953ad801a09a29d5c53d0b754ea626c8470a74f03d412453a589a6152a9d1c523271702540895361806208fc027534d8a4621a29a4c44927154d1e07b934ca64b14a403452fd84fa019a97bc0f101f20dda301c5e50c06174a977c2c9095a0232972c48504d14b4e04d80c8a52f1814112527d904249e640a8066a4bf05b447091f3800a01ea8f5c62f056e1a0a8c4c2710631243e02b8249847209241bb490d89ae11c245ec8bd11aa1daa47ec39f095a4bda47dc327264923de371934691eb017c94b4069804201a2477c4a525a5239e25493488f3f18f43cf48e589524b922ddc4a90b75238e25492ee91c3017c92f48df8e3647ca397c51723d5180639086008bff1c842ff43a1863e0e8238ec71d0e5d1e7638f879c8f371c7c3cd43a5863e0e9208ac05f0229043602f810c8227017c089411180be0442087c05f021d01fe02e807e86630c741984335863a0cd203cc05d00f1020602e808080f7017403d48b788164622031c05b00c5019e02d8066913712b497e488789564d8243ac88710e9215e443885690ff23bc44d487d90fe21f241ec87f107920ce43f8832905321fc414489591ee2252297c8b70a5d235647e88fa917323f445c487191fa21c2459c8b3121d21ee459887a91a32354486400791ce001a434c8f510d1202e47a880a915f23d446848a191ea22ba36bc8e50dad227647186d69137237c36b489991c21b5a297c8a10a5d11de44d8476912f226423b4895912e11da435c89d08ed21a644a847686b321ac1ac480d90d20d62003c80d000d202e4058006a4d31c94934524d882a49e2925c72924954916394924ca47b131c93e52118e4e4842914c39b2489183e3079228a44f1ca491352098fd248f28f8c727241147a639291f0a3231c948f447a78e4e1e9a3d7c7270f5d1ea639387a8899711ac265473d8e4a1cf239cc7250e711cde39287368f5b1c9c3d640a38656028a39dc7250e750d2e192834a8c171ca4305518f8e524642306c7290c19181e3948606a31b1c1c8c6518b8e52463a2e9c46d0ba51ba6395918a89d71cac27544ed8e5613b2278c72b09e10b5625682d48c131ba43045257894e4aaa920c7ed2481483e149920e8bf718742fd406980b6025492b8068a743005c12e8128a35f00c48d7539f850e47ba9cec287040948ce100871924654dd629a9374a7374944238539980624a729cbc0f7005e01429cac5cf00394e4e23c84830ad10b0e161837691af22cc46b5391850e080a9c7c7990d054a6e256929aa71b0af49c1538b88ae4e0a9c4c03704094e1e3a8826ca70701049c1538588920b1c18b538380860dda9c0c49702924dfe016806ea6fb04cc3ca4059849a015e02b800900b14dee31f82c104d14de624785bd0971082e3b2854c8407082c006820285ab011c16a808aa6ef061c1bb53758a661bda9b9c15b13d94dc61278376a5c30e74403486d86b2221c436522d900a4b84403483791ee20da3bdc6410ef5229691688a4a6df18ac31485cb0c194db6018824726114b3e23f92cea6c314f40c59360902b23dc40a536b892612da9b4c75f14a94d9e2d984b4a32f0c9c8cb48a99152235444753658a6215a29b1c46103994d86092935f802202229aec7550f554d6e3b28654a6b3170c25d535789a602aa9aad1e305e94d4e1678376a6a316e425d534f807e4d36017804ea6971cac02284f0a64b15b42b487510e264c9299dc41d2676066a1dac32708460ed28cac2d323294d262db9274a68f1bac31e860b0d354d1652b8a4d0f7a294a9a1c5af0a994d0619383b4a67f0b4c99ec63f04d14cee1b0845ea6731d843b28fde89df1cac27752fb8dee4bec236848ca66f4b1c83453359092069a999c43505e94cc632186f6a65f097c246532d886e0f4a995c1d504d9218643f8860a65312fc37b53278026081297bc2d30c7e4bda95ec7ff15d1210645b8840918f231c47b92bca64b136c991d3070ded4c860d385150359)) (q (ReplayFast.packedGroup 6 0x192ad2c9f708de27f2537ca5b08de29baad1c497029201caad0c1510195567e2ad87130f1556762c6959b88561eb2accc49702a601d2acbc4ed23d9561e0e984870062010c00e557b95be2b741dc8ae09e930254010957b02252dfeac38f4896fb43bc7a04b7b829610125bacb7517162dec1dc8b7e96eb565c5be83c116e9565e1de83c716e556568cb8698ab2703640ce5571818655c2ac8cfd102da41f2ac7c0db01ae0072ac6d3830039562e16682d106ed56263c0856aab0f09f48775585943a276c2888a24a733121c9cc525fa346207c24f925eab07178c9ba558181c20072abfc4eb157955f619481dd26e955ee41d881900c955c638d834ca22b55c479b50dd850a0a0c86e50efa1de445413f90e4a1df09e413a90ee9e9355e47a48f2f84e63cc2561cf2f0bba3da2560c42708464aa255ecac32af62af42898ac0aaf7146428a8c3a958713ec2808503158555e613e827704f63c9aa60c6ff298155de24584832aeb1ca43938694aae7122c23e8075001a09b2ab8c2811e4955be01b80c6a34351148d088e0a3db47b4397850b8a1613fc27c8c208a17305c2858c3a8e5f14443978505182549d62529274aadb134cab0556b826254c2ab4c18b24ad559e13e86a10ca9532ea658818aacb14540555563a3e6043aab0d2810ae347742a5456b8ad611f42b8555f892601baaaec48b024209baaadc0e301b20142aacc8490351555e8ed8550aaab00b4a5a5553894e12d2aa8c7990b01553e0a982a100e55536005806eaa974e0c02955498eca153aaa3c52327b5551614c95438c7209b2aa0c4d327a554fe454854eaa7b21f4456553b907a22b2a9cc0f908ae073aa08c0f7005e1124228845728664e0c04c9410aa6f05dc044553582ee495aa99c0fb0672031aa98c47f08fa0eaca97c1292a5b005c13653d7a7ae11c2a95c09b2a530eac09454b5893252d2a93c201040a186446e46738f5a1e9c1ae86db0e7519ae335847f0ce554963a5858923e1548e2c491f10dda1ba23a7c01d250e086c1bb474d8e9a1d3c2464415882a1e6a16bc2d703020232a90c63f273d547e24785bf0971547620c93408fc31f84214868d2421546e38a875126820d74210920f0691546634487ac8d0f1a1c3d455178db21b9c272551587f649daa89c1190769544635d950f892212ca96bc51d25ad543629884a90919542e011828300c923fe14381d5091614dc29a91ef04da0af49a0429d853a01d2429c85311fd542621587aeaa0f00e404455058c5a1d743375503827a01caa1ac4cb286954062b485710a361d74a5bc869118a19528fbc03523ed1a2e242868b0b2210ac3d4486590aa2192428d4b72415178611688510bc14bbe35892eea9ff122c33648b9826614dc2b4485191722142a7ec48b0ad111660228458a9f71c7491b8440a9f300cc0a78074a9ef14f409a920aa7cb12a49f254f58a46152aa79c47729e3476c2a4520d825a4832a77c7250c4553b60038816a9d712ac0c18088a95f4f4c28e94ae90831df42e0856d091619a20b8c84102e153a622e8318a9cf058c03d54e5a4d6194aa71d19f00c95386a1f86f6a9bf207c42c54dd80220152a6dc53d033553663198698a9931c64a6454258c7e5092a6bc7512681535613b94d4a82b1264a0a54d58c5e533ca5054d38516534a0c7c18f0111534e15f8071011611fca68c01304d1529e29d94a6a99f166443554cd8056177423854cba3b64c7aa3ec81128f953260fe8348a98f0adc03f54a5805a52928e3c4a1238d531624b813d00dd530e3af85af0aa153061c0871ca97f17749ec485390a608c2a5ec8a1114552ee2b685690e261d3437b54b9812a51e2212c757084a1ea2a5bc423025152d61528070a96705840d454b182d6168ca3554afa3b611daa56c82124d646c2a55d3f728c652a641488aca94f190c246531ba6360142a52c28b00e1528e291931f89a24c7aa50c5dd2361527e24a866ca93b0ddc07d934ea937039427851b18c5e46c2a4cc03f23714dc611e9370a92f207494054959032524e0128062a9231274434548f812a521e010948725010b0e04482c3011552361c7834aa91720cc456548988de2662a43c817105e519aa0ec1d528394d4e1659352a90b13e40d442c3884e0b0a263c4c709dd4fde2d193f6a90704e4a40c09b025151fe2988566a8fb23e43b441f383e60072a3dc35d032d51e60b294778a52043a9bbc045008e0dda0c4c18926ed4bfe2918163021e4bfc0d453dd8a46058c9ee810ea8eb03ec9c154738026081a427c867109e08c2988c4d3262151c6283850f035151be0b0807aa8db05ac2d3946ba8c606a4a34c8491049519e26b9310a8c7127ca315465812a02aaa31c16b00f5518603d91a700c54e760ea939ca8bf0e3c08351c38c7e470aa2ec26904da085421082d8a8b716842a4545989325162155c499055600d403a5459853201d2a2bc499054a01caa2ad2512751514e031945190622062a27c82f1071513613a80648ba707742e953898e1e4e22a25c16d00d14f9e01893e6a8930e4c1295447857609a2a22c49f02da01faa21c09b018e51060f7801ca87f031c38d80c8a87b060c25592aaa50712b4941543b8b8215b2a1cc38d069150dea098820a86b18dc31a86f6a867031c06494318e360d22a17c719069d50b60ee85f6a857080410285ef0695) (q (ReplayFast.packedGroup 6 0x146c0868161103621ec18e930d28a6133407585670eba0f4421681ccae270c8c18f8d5d02c64956a49925502195c4629b81330ad95c3e0bc9298a61b0094191831d261a524a41dc83b29295c3621e82f4ae17106c16c57098716119ab83c789274d5c1631c87890ce15c0e3508680a89b513413a970190362134b7356fd848e015ab7dc51d0afd5bce64496fb2de601746ae9397007253b2b79d3f91a72532c28d805d29da00e4a49881b10f63224b7d802f1bba5bf4b7956ff82c204aaa65d4cb29255bf6b6d952b1b855beeb748d18adf31d7ca7956f7875654b409156f58b425542b79d1b51b4d4ee62ea93b8adb709e4b6d56f18e3217c2b77c2c106294fe6a49925527f15856017939701ee04b448793492c294b4e01780f725a54fe6191831f27f153b61918321004a53b4a49523fa47e1a52b41c0312d0559fe02c86c9049a59fc25d56ed806201428c5c5cb0c22462ab1ec09b2c795bae29885b50ad15ba60128323063a4a0426c930cac1700dcb055455804a515494056e786420c7401181eaa61b4c3440b56e58c721afc33756e3905e211ab70c4d929994ab609c92acadbf0c8418e802303d15b6e18f831d2db55b763f79268adb710d41e6545386460c740109452a94309dca5053a78a6e04fc2b751cb8262472a487c90f00a24e9c029490f808601048d2890eadb30a241d382bd04cd5b5e1568070aac3168c28e9560adab0014422882d015523ee24784a30b6623eab69c4910d8612dab68c4d729995b3e24784b6ad9b00c412381d50bd60812b65c2b723cd5b260af89ecad8f1cecb62c6dd0e165b0e3068624ad830e7439d488b9116234a8d0c2b723415afe14c961aad7b04942418088a3a312448e856bb89a24f4ab5cc0b500395ade2aa848ca93f18e4a4f56b58a3a1532b59c491053e18e49f64811902223e43b556b1891a4b7e23592dead5f1294987532f827a14dc24984a72abe01cc005800f265e04a239bc70d0e6d478631f86b123c15ab635b91a8ad5716343d5520d8a7a4832b54c51d0a9d5a9e31c8268a7c704849f156a589260a2c03956a3894612e2b50c5b309655a7e36484baad3b12fc275569b83720142b4cc51d292151ae0b5946aad1b23dc9a04199ad1a0664a6052b7aabe129c95b56978136048a349c5c309711a3e34786930919548616095208ed31c043a3864b0ed15a5638d80c329195a4e1c4871ca42721bc90954fb87061bfc3ea94faad23083411643338e0a0ccab47c61f0e7d5a3637f8330ad170e2cb44c71506915a1e3f8839723795a1605e8154ad0708fc10256818e121cdab3fc1c3063159f621487acacf71ee43cec7430f3949660129258acf3148c087925500cd59de1c6871903f20d32b39c70f2ce559d61c8834aace70e4439e567187221c3c1a4566f80ca0f5443cc879103159b635b951eacd70ac418b56698efe19bab33c7890cdd514ea2980a8912f223444b566588d656e2493c9270039598e0bb812f16b601bc00884790111556e213805100a6556c98d80fb042a0ddab30c47d0969597e38685f4acbb088416c565b89c2296ab2cd1e90e7e015ab2bc8291169595616992c4aca70fcc23254df80fe537c17a5651886e1d8c3ed564f80620cdc1218200ac9b0bcc1c182f4ab330a54acc564b84e64ccab24c1532c55591e09e8074ac8b008ca2655298a6e54a2b21c7870ded58de29884a32c6d4a6629b813f253159061bb9353074e099ab1fd1970b2958f61d58122aa5704dca95563bab9e044ab1cc337048a0802b1bc5b30b2d58d609a9202a5a3128c9685633a9be0bcab18c29500e558ae01a962aac5f054c24b8033052a01d2b16c49302811a6e244869aac570a9c03a5617886e585a1a3c38f068d58a631f869aac4f03b40d456258762099ab11c0eb035d588623f826ca5cb122400e416785164b9203dc03b02ce01ea9e1c09b278614fc3ca943f09be0322993c009264d587e018939cac3b00b48dd561b805a4672b0cd1e500cd585e3b183d2ac2b05e40e25613892e04f49bf561182c606b44228843106e207c03f807908e6583e002810e82eb027c0ba8124ac1b0e341a3560b867e0802b04c28f23dd581e11a81d3040158168ee8066ac0708fc18c5601855218e4af355ff8bde179c37b54ff88fa53faafec7650c5e4a12afdc38f01860412afcc20f242957de1d5826aabeb1aecaf9c491096d534e24887890b7e052c338856d0bde179c9ba53ad85264caa972c2bf275a01c4004800d25ca022a9d6c2bf08f211fc9d694d2abe3081410181d706821bdaaf7c499055a01ca8fbc49323ed57b6291810eabd7168c28e820aabd300b414a919cabcf07541d5826cabcb09f403255bd887a56f2af1d3750acd57864548548abbf22442cc8650abbb177403288172bb722349dc55d981ca13b2aebc54d2bab4fc4456525985064964a6655d3892216dc35f84b2aba315c403255cfa4aa018aae6c57100cd572e249937eab932b040cd4bef97de14342838bfcab8f0cbc1398adc97df2fbc2898bf2ab8b1b2431555c3908a570640a9492ab7f075410455bd8b6206ba19ac86506692a4e1978a92ab770e5423155b981ba13baadbc36d06ba041aadaca0113ee13dc4fc5473801251caad9ca010a1227eaad8c4d7152d56be00b8206ab5b51cc02755ab89ae02baad4c6e10db2233492b55a784fe) (ReplayFast.packedGroup 6 0x5cac689813102ee026c04491cb0012004c02396e725ee113c0e243d189220c6c18f831d004a1b5463e83d118b6175469c80631036205c43d888d120211c42f785e7099a1d9c13c96db079a0f5462b84370eba4dd46bb85bd0acd1d9e2ea8d390ecd316e1e88c7d0daa1244253831f063a0094a4f86bf00c6206c43d8c5b04f25b6c1e684371aed316e01280631026468c191831b063e316c31c86710ee61e0c96f848d0a3614dc0898d3498fb1b5457880251aca0f440318817111a4ee40128063103621ec18f8c7d1aaa09e4b3796170eba35dc35f866a98fb0094031881923b6206c43d84912db618e433686710d7e1d748a285af19e524066c096db1a950f4657886d51b463544a49881b10f618e43688491063e0c7433686710d7e1d741e88dc08dab124457880251b7617546d6878918fa34e469989010bd6018c40988172346223423886d51ad234862668323063e51e4089851b0ade159c0a885b309ae3482480c0251a9634b492a806302ca205c6ca888d0b6614c448084709a67175469c87890922009429b93a7099a11c4449881d2c024a04a958d0c98fb1e242488db11a6649540b0925718f936c629b93a7099a54ac9864dad9b7617545788dad1a7220fc6dd85d515e236b469c97052c025ba46dd85d51a720c7c6868137075627ca6d6cdad2e56344ca49813710324a9c8ed96bb1b6136ee6dd87891b8d36ee6dd97132e364fe4b7497231a595c4e6dd94931032476cb899704ae3734ec92a816124ae3242b89d6012dd212446a58d0d026e4a9c6ca851d0b4615343ae9728ae03026c09b9700ae0b58046c75701806e0cfc0674dbb9b762dce18f831d04ea371ca4883eb07f62dcaa48c31f063a2b741f28adea5575c5c6b44dc789225ca26ddc49115e23544b82849115e2016c6d6972b1a26524c09b92a7102620646d891db0a3a168c2a6875d0cd619c4355862d292236ea6bdc541283120fe36a93f92e251d9e6c085eb1b951b5669685eb1a811b462ea8da31b665c042f58d7a86af09b49f5826886a7316c18d96451b02483c1048205071a4d4a0b9c19f03920d5c19186d506a61b4418f831d0c8a00946e3827900ca206c409887b23464aac69d810d02260f541e68529086e05cc3b388d5107d4aae0128dc704f2019440d887b063e0c740bb83d50eba5c6c9558c909a174fe4b748d0aae5b04c40bb96f78c725bda689cd132dd236b2b95cd3327f236b2b94c6390ce14c369868d12ae4f11f42458670acdf0c7c18e802504f259ba6b2c0251b8e36b46b2972584f25b6c43c8064ae47342cadfc037067e56fab90d1db19e713442a84af195e207246798c62ae3f12ac0c1808ca4ab0c8c18f9254ae3b026c095571b88f2121433856e786ee4fec022809909020072a77c7190691500e36d86eb0bed4fee4669402995b1cac0728376960b100408c840896031ca4a7743d188720f42578caf119e63282578c639057e09a4009826b27f60c7435e8cad0cea021c045831508f212acb73866f280e1d44a299513160a2c0433d8af0995b18e415f8269002633cc94d8caca71f18e413693ad2859383e24e938e9bf737ec28e8e0eae331e645d55717894e57d29a7c0f3269d33ce0e48cf32e2b129ca4c57139b1e17ac6fd56f381b2040ab73c639057e19bc13583df06295b5e2ea875d0cd55b3619f8202a78704b49e155fd850a57f241ac0291069510e01b9442a69b017c9a654fb85de53eaa25c5292895210624a8840a8cf00a4a3351eb8d4247aa0ccc38103311a4e2498692a1bb09f486e472f81d61cbaa99c02f2a655a2e3659378a7db0a7c9f653a980524ea2b3dc2932d99599e24c96d6ac0f00c4b035649882259eaae9c4a32ba5579e14795e6aa9f125caa75571892601caa8dc3e52a350b5e25682d6a75705ec9d554f9892e53e2a8ac4972c91514e1f8968aa75b18e49d645d38c82174aa26c38f2ae148f638a9514a453037492946038c76180a6e1c72b2479369e385922898bb121433741c99bba072414b863918ba12543c486bb0cdd34e6012944c90a71b0c33748239512295c3e58a8a86ab0aec15e91a486a31254b3341e988a20c620e4cddd03923222068c0d10405072631c8c5d1046370c0e486452de60094a2982710526019440d884d10f607a41388d391b4e361c6ae81332dce175435d8495063e0c7433488412e2507a61a886d506aa1b4418f8321063a5b6c1ea83cd1af610e40f488530ecd514eb66863918ba12544118dc3004a514c032881b109a21eca29831f063a369c6c396e70baa19b433886b92e271d746f78437079d514e13c827f1af53176b798dd29047514c650828d03920094b89823f0062483c0ea9521056208146f484a1104600e431c93ad03aa0c6c69c8c5d076657fc23580a10039208e02e83230642001c411807cae275c4c6c38639092a370cb8085d50d8619b2b89d4532de637eaa29c28d1b86514cb8984950d7a18e49f6866d0baa5c046c35713ade63242a29c28d28a55c06012827f2e020192a29c4910d7a093402b95f506260c6425d967f090a106cadd87f70cdd474606c819a9bb7128c8e845b5894616e48e841c986460c7ca4988132346044c28d810d02c2497c40d887b2e265bcc18e8dc31ba632246ed84950b6a514c68c80f7028a07242b6842d0eba0f42a29c323063e524c40991a30226)))) (q (q (ReplayFast.packedGroup 6 0x49d624785bd24e95d860b28d64aebf134476b53d788ea20648ed8817111a4f5a9a1c75f2685402e268900aaebb1c7c390867eaeb714dc09f856caeb339d426c8ed4aeaf00bcaad4cff867e33faaadc03f258a556c92b5301891e16f49804d4182723502998c26f0ef64cc2a3fc48f0b6651fabaac5d5290b091c947540b8636502a279c4f329095ad62d196b4aea700fc8d657518baa4952ac4c1512b115d3e26c95498a3a5522ba6c1450ad55d2e00480ccae931d7c942570d887a06ba0ebc46d03ae0072318c6a52e19149e318852710d15d1e29b812a91b7236c3cd51e5a3ca5792ba2d2b11d395d0e0a5856aae8309d487b573f8c8609a2b9ec1772e755af61c58376a35b00c48d648358a4620d2b31d6bd2cc50c6e24e831a9b8312746e0573babce0eac098848b024d54eeb99953b2a8d5ce69448658ae6f1b6c1ab56bd8012002c0bb812f2d795cd60448011018e0e2c0e257338a464e92b98c4ef0b355cbe3b88402ae5b1cac3938594ae570b4cb8f5725a6e2469402b57238fca4842b8ec40904b2100a91ec48308f25a5491e8566ae375a541a587150ad55c4e10a8252ae0b106c23056e98c5e5a62b73c7651b95203e35287610fb52036407880cadcb0eb437b56df89ae519247ec16111f95b6e3ff8464acdf03b40d7564784f61d946e0485d90922172b1dca51150a58a620f87acaaaf555c4475617a6a609a2af1c43d0f321f6aadfc39f07a555ce3178654a51b00d4148928c8c8f191c2a45481826a520219bc1d5051e0cdc10455318f26200aa83c4ad0e4e1ca41699628a6bf03ec9af43f787ee081a1f9c41d07e6117a853c5dd214d53b61e38198a9d7027c00e54d3864a0ca410354b7800657b2a48c32506521b8437994838be2081aa3cc02f01e60264064541f86d6065a9ffc243046a0dda9fcc13702514ee606c8376a6bf0cecab7533384f64cca966c1d525994d6e00e809926a54c36079809901d1021e0458481090a12ac00e826f010e31f606f8c7ca59b0a3cb0552ab82ca4be2953c1510ad14a2e14792b09a7300c41218d38a4ab0a3cadf51cf867e56828e5c27b26b537ee255818b26be04aa6e5c1af114a15426e3c8ab0b324f626e0c62f0d4252da43ec87d119d36ee24b8db3829e4afa6d8c4971b5b04f495f4da38eca53ca6c7c0d9013e1e526bbc4972c8d35a60ec92969acb10f42d481ac9a77075469d4d51813e04aa6a5c13d1a8314dc2b74d3b87560a3c1334d3986760802699c5990cad348602f852927fe52e268fd5eb0eca4a2a689c295075604eca989573259a01d2685d26b10b5302e3cc8c0a99ff026c09b956e99fb13649fb431b80be0c6a67bc53d2e3933b61d5840499d317b437b4ce58bba09dc3294ce3a9761232670d26b2941337e20e845e98fb108c08f819698c7168caf588a525f1317645788c498b714dca414c598b5e315e21c81ac98ab00fc018928683e707fc0f94b7382be5c740ad4af1804a2b74572d1dd00c9063e022818e95bb148c2a64ac788fa122c33742c3808e0b0a480c4bf09bd202e291851d1d05092e22b824b06311b4626884d71a3d0f5631c941e879f11e462e431b8a5221a20e4c32b064e04a20b9c0df01b255ba003c1c902e6001c18d829319c90c6e0038271004a019440d884d02e6072431c8491079e34e4b6f85d519fe318c11386bb0c5619a425d96dd00ad05ce253817325ce0c6a190c6390cd105ce253800704e20c8c190802500b60194409880b00720f3c18d94eb011205840bb829312025c5c0b9431b879e0c6c9558ac72e2e372a1e7c31b000e09c40128065103621ec248831f063a18e41468da307aa1d743688db30d7619a218dc297000f2b7400381c916e633dc2df849115e233a45728ced04f2315418d80250c72019440d881710f622341e786710baa34e42388ce5099a17bc2f395e2879f0c7c18e875d0efa0f3c21b8d0696e7124457881c9000e33a45728ced04f20c7c18e802500ca206c43d961707aa341c3ae96e495cb2b7457881c9000e33a462a831b06420c740128ae519ee12543c4814b0b7e15b42b5848b099a534c3388ce50baa09d48e7847095cb07240038add15e233a41918321004a016c9fc96e919c2337c57280651026202c01c939718c52b7657881c9000e33a4191831d004a338c5638ced15ba33dc24a878916e6338492a806302ca204c40b8cfd234620bc2d985311a4202bc2b6815119bd2dce0e4800719c62bc46748ac719da2b7467b87891a66371a56ec1c9000e2bc46748ce3158e33b418e93f92dd2338466f813715ca524456e833f19ca34e42ea8dc695cb09d4b008ce4958f0094b9248798a6e54aa41fc06510f20f323b3c1d506ad1b565638ae50afa2bba1e8c81906a7476cb5d417386460c7c012827500ca37ec6a0881323460452003c4a707a24b9c1e884a715e22dcc00385d51a7220fc02d8766800f2bc425383d10daa2dcc2488007011205dc31c867102e61d749fc966f1a69001e36a83230642009402d8009002600e40228007102e019413c835296e7016cb95876782ee541ca7646d587a2129c97383d1094e2bc436a8b730baa34e43b3883e96e72bc425383d10daa1244191831f004a2dcc3b389010c7219c462b848d0a3656fc685963b1a75315e18f831d123a0f9448f49019b1e4fe46964767ae5a0f4236ac31b18b2) (ReplayFast.packedGroup 6 0xaf4ac65475805e014ca3a8056af030e740815763a7121cec3858206aebf0a1c15e8312ae3f0ddc16283172e33107c34c537b944a142450f42c5858a4deab5ec13724155a862db84baacdb1b8439d55738e521c94314553186ea0d8c0815529864a0ca410054998956062c04453d788a61b1a9e2c2bd08860c3a9bdc2c706ed4bbe09f9528a21b0a2488652b9a37a1cec386856ea4a3123cb50523d864a5af290dc2c12551486625196a0a3c314dc47d517d8f42443e16092b8a21b54ac24595f69d7b3af49bd50ff8f6606626a3c76108720f5a1aac797268a1efc3e28a70846708cc6a392c506aa5dbc76650ed8db21b8c39395309d7b0b24954889b05121d5c1da4da38db21b9439285f90c413526193832904dd1b1e12086c706310d5611984a729320d547634d47857e08ca32cc7612ae50d563d882331a8e1b2432c8355097616e4762979f1d950d5636484a706a9351e11984a70d921964a8f8ec2921f0afc9cf435586aa11fc8e0435585925c7c16b957506aa1a6232cc6c924ae016422bc1b909750d5697786ef0f55092e9d9881923b655048be42338466092cbb79162862b17748874233849608ccbb786450d9212ecbb3859d0b7e0c5425296ad08fe55d48aa8ecd2cfe486411f91af00b20a6c0189385002206e40df9145121e04943b28af11a910c5636484bb0b7216fc2ce824b2ede016c18a835504825e34bb58eeb1cbe5d7c76f91450c5e128428e8da286ab5dbc119824b0d9212ec2dc83150b7e00941aa967f00b24f0412680fd037e138422b8659110657748114883a76649449d446598baa11bc325862b237a2c8222bc02508ae5d8c82b95fd0512451222bc46f16390d5602d8eeb2ebe3b7c755862f299a5a6444443158d9212ec2df824b2ede4552125c3152a420c5435b84bb0b3a092c1198c4b06aa1d7c87a84d12ee65334bc0865686ab092c18a966d229d0c5612583550466092c18a84571106453a22bc5bf08ae1a7425d4457846616fc9738ec7006208fc8d792ed00ae03dc22b85d5004a458481c862f09ae194c8fe847088af004c1039327053648f4b8d431584960c541aac69f22c10c561258355097608cc2df84570ebe312431783152ee6196222bd0ff22e21774317869f08ad0d5612582330d3a0d54441c8831891312e2ee90f498931d7cbbf43558d3a08cc125835521fe17748b8862f08af5dcc3294355a5ce0d540a58457110718bc8b04457804a019440d8599250a194c3b085dd21d90d5624197930eba5dcc32c9573062b1774886424b8496548436484bb0b7e092c120976b0b72167411980252f1a220c1aa424b8d9212ec2dc85bf2ede191412584a52d5a486423f95751d861d7c75085dd2f061e4416091e10d32181491192a9002e004c19483150892115c0e181bb23e20ddc37684eb01d10c569e286110c2e312460187d51895092e36484bb0b7216fc2ce97670466009412583150ebe2bc4441967f00b2093407a80fd038606e40df8317057a0aec12c81271a8e18bc75e4d479a8a351c1bb4ebd8ebe1a7c94248838ebe009402d97a711063b74268849f0a3a53cc9eb80649107009434f95fd2f3e3af218ac24b0d9212ec2df8233004a0d5402c81c306290d5676a862f2e310c5636484bb0b7e0c543178e0b1c123b5402c835511050c5636484bb0b7216fc119976f004a5c6402c93c1110603d407e84e105620af415d921b2f460c547058e0923495e8e6fc8df723495c6676a8ebb0d3e5dea18ac69f0f32383c61988d308de5392125c4510d9212ec2dc85bf0b3a5d9c119976f0512092cb3f8315057a1eb4bd397190ebe2bc4bd183ab2a5604c4bd4c40524760ffabd1ce892f463a0ab8cced51d9e1a7cb8c57a79cba395c72a979f893a5e7abd2c75f2ae55bbe144937aadb317e4313434180265bba119c285050609c411983412db15bbe0068050adb3548487a4341868259fca908e9e86831144b774233850a0a0c1388233068243b40ea8ebf006208fcb0f8057040203dc38c948c86830a14bb7914504e21b24b3f84bb0b7e16e47608e511d765e8c75e423388a25e94bd3827108a219140ea82332db20d0476357a7850643d2bd2c28304e25dbc364967f09760c642df85b904823a8c7528e4d1d523aacbd1c49f2f3d11de23b97a1a3b6153abcfc75f0c5e016c2d0851d2d3253cc462846f2f295e76376878aaf371c443c543e587ca09b2bb6c2412599587e11f961e868300c411f968304020c941a09775006208fcbb65799994e328c1bb579781d602c2119c23305760c3a9a4d34926c15e56317869f0ca15e4e2df848f0ad959b6252966caf231d7c5415767890611f425b5219894a1b2412684bb00ae5ab407a80fd038611fc441957524321b8439d9766af1f13448aa578d850e59fabc5c51d1d795e262689034af0f0a1c13657858d3e18bcbbd578388a20a24b775781911e11d4a7856ef8d625bbabbfc025250955ce34f9572aefb17549ce56cd85365b32bbdc76125095dae228976aaef34e249c8577780ca469c04057758dca17c2bb6d64f2ed95dce01294e2aee35dc40e75219a70a4862bb8c0d903955dbe3659358900b1e5c4024d7b9af604aa8fac0f723e95db68d293ccaed70a6c18c5769aece1c4431557678c5618a42e585f8aecb177432b40798562058403c5763804a13649e593d72765)) (q (ReplayFast.packedGroup 6 0x6276c4d80570606085416c943d24ae00fc0be84f100a200c4b89839b1579626e20d84270399625616c8c51884209b2603cc51312a301ac4ccc091045625662898949813625c6038c511811625e3dd87c30f6a3032c4ac7cf18a531463ea87bf18a130263dd87b3181131463e58c50849745cc829824b1ed9624e2138cacb1231ecc3de8bfeb11f0da437a84ecb11b015c0e2988b860262261c9970497572ea45d58b990a1a2eba5d5c7bb0f862e225d4cb8717521ee45d557a986ba111421097a8a73700949cd8064b10f09f4b0c53f3804a4fcc2384f699ed23d6c7858ef9189620d2b19d63300f9621610a82fb04a60abc1ae84912356554c16c571386065c4ab13c5a72c4d620ea5c8095107220bca3357f1afe24a02c40c4a725cd5cd6044808d0012087c97b973527f561fe29b81390ad14fc69fb94ab115a00049f843af8a820ebac3ec43529bd50ee3be943aa6ff04bc9bf587b96e64bc2c3cc03328b161de40f91c6b0eb009402d852330e94a9e2d992a6b0eb21a49f758738c7219042f9563182a658c2c38c1472c6161be0a69202b0db0964046586b8c5e1a848e5536789464d9a9bec17b26f961a60c58596a2fb12a48be586780e200341ab57918d4a5e42c32c02d2ccd4d0e13e8067103620642cc91db279e11d49a14d0b9a1618c2c31c6ab09714aae2d392aab0c304ecb1545d1843a174430553af80ce206c40c859923b64ebc32b535b83aa4d6ac2fc21d003961761cb870b0ffa1ceaa76c7cb29d9616e1988865045d616630c9190b0af138404d935f2f0655ec8fc80312706615c06180f306ee4ffc0e98207003a1c5c96f585789c2026cbc1957b23f250fc96f929caf071b64bc1557b8dea1b8426f4b07aaf62c1c57e83bb15fd2c1e1e283bf160d615601b833f0411036e06c80db0111614e3d98a54b0a30d5453a584f86e20d7c082584d8116109c044584b806256b2c24c7490745611e0188205071a4ffc9c194eab08b124cb51570d8b5e5c3214ec0350539285e25384b894271c3439d4a11942e284c1738a10b087107c20c875ab0831e2c20057af805e5ebac1fc327065605dc0968122af5f0c9419580f72f5d60f637086f5064a0cac26f80cea3a700bc8e952e389524b8ac1dc1472bdd60e60999814b06f18cc24a950cb06b0ca41939424b0670ca41959831809a012c00e582f864e0c9458a8afeb05b09c4aa1582b852e550e19483272a8560a621a8920b04f136450e4965886a2592c12c36706ca0ca4193826704da18fc16c4a43864e0c9451eca3d14860f0452a554586520c9caa2582388ea153aa52c4972949486e19483272435536e1b28369064e0cac09194db03912de632286f30dc20c940ef832f050217742fc8b78b0430ca4193828d2a85607e14397eab03b0ac495457eb847e5faac0dc13d302937ee29e8dfa962b2c541e08b06b03304fcc0a5817820e031ac0ac53703915e2ebc58ebaa7f3210c0d443af81360ebc9fc58138eba4a12c08c2850cb1603e051929cb01b50042b7433d867a17b4101580ba3ba1542c04c39f16e5560e2f4958291a3062c04647db8ec219643ed88d111955c6e1c7971aa92f1d7c2d78551292e22b29ebc29b27ad5f6624a97d8b00f0eac20057e982ca52e429497e8b00b0eacafb8267090a4b02c01c39f025560060b29324afff062c67b57fd81364fe2bfdc52326855e563af9794aff30eac0af422d871208b2bfbc7650aa15fd638a834eafe74eccbf8d1dd2a81569e01195a6916b15841e7483d907a22d2bf7d34d11455fb6376878c973b009cbf64b4996ee2d240f28b9cafdb0cbc0544d4781ba13c243ec87d1a8d063e255818eafd700c4a9457e9906e22c42c04d21893a3482bf3c3dd02be049277bc4d11ded5f961a38056afc70364a1957e1960a055abe9c55d01995276be993930dda1b6c27245c188ba17040e7534fa69e5272befd21d0801402e26b900aafbb03640cb57db812a0432becc7892eb5590e3c0975a8eef1ddcb2143dd825604941ee83e70631363e09f8d8eafaf1c9439486d90dca5b62beac28904d1487e371921eafa7120c23c9393255e15b2be8c3950205376e2db8ddaaf9f136c04e80c8af2f10e498e5625a9b604a29b0c4d72c4948ce11f803103aa48ccb0f4c238f221d8c6115327847e4c9c1019361065a5e5ab12c4d1208957b615e9624a3e7058c8f995ecaf9b0f7409557b18a46153aab5d56b2f6219b2be5c799140950161b8835f02051af635e8313280a0f3c2f196dd231e18a2be4c0a102515f1e3a7821f06ed4c0e1d5812a96f714dc0a583ab16f604a43bb8787002e0284981826caf6318e4bd85387a70e0d5abe2d2692d0e073abe1c09b025a04a2be0c28d0cdd5efe12686bd054607a2bdec5bf09750f5636183d4af730e7c67b4ae5804a2b94bdc57bb828611440e757b98ec64b5a1eac49107a95ede2d98dda987b16943cc8c3caf6b122c2b7534981ee4d24a0856c7897655cc24785bd23825b1c9b757b38ec61542b8fd5752e3d5ec61d5866f0f0a4e3a9b2c5b326c95ebe09680c6a9c3077406c94e0af5b058caf657ab8a7a54aabd3c0f3279953fea7f853f24915e8e24a83d4af1b1e2424a8670af071b9c26f54058d7a5012aa8c4a10a5205b4aa8558d850e08fc01895292c3e07541008d390e3217c4372846d0dd617341ab82690136) (q (ReplayFast.packedGroup 6 0x2d945c084d709a21b548204b81972a2e645c087c318411eb607e80f50e4e10a43d687ab0dde562a5d5c21517561c9c21492230f561bbc8d28341187609b402096ed055d2eaec448c29008203d40288341006230241578b650f222eac6104c29b11213c46148341037e30948f48247055e2d94bc48ae2985313c4c448c09184b1e446038c2098130854b2c8617048e1a541579894980f30246034c21a07e45548a2915d18525fca471cc190bea12c42dc85c30b3a1244247849308fe03dc9cb802f0682015c0088041184a13c44718c210382050c09687911a2a30ec6959155228a459c841876518522bc2695d897180d34569e08b42980f301c5fccc0f0a022fe261dc7270852488c3d5826d0dde4ffc1574c21802200bc07b80c701920e346104c29850a09e489c4c198bea12c42dc85c30922123c2498c291a2a03dc60c805702860bec61d82ae9a2b167477b8f511eae3d3c7a68f531dea1d7c28e8549114e2234b6893a91e52175401892ed048e44ccbb1862a985317d425885c30922123c2498c2909c23bdc6958d1514c134aeb3f8f509a2f070c02b4c29891e124c23f80f7272e00bc1a08057002230a41c68c2125a603240a18c3b2e6e0d2268acf391eae1a947a94c3b848e3d42610c32501ee5e0c0628c20985300bc07b80cd018e47e40a1812d06ad30969c4839b14260332610d3830836109c0e24c1d89b215c49d94c19891e03dc9cb802f307a306402b80110192109c0639783071a4e0a60cc5f50b8603dc9cb802f038a6234008926e97df495c01f969a94df0e9c911869505b1238e537850111c529be9cb804109e203dc4718519157d238e07b9397158a010428184f1187d17d60ae84ba89d3008c03242ff85120c620aec15d060613a4025822714de17d4018848f01ee138407a80eb0922124c23e847905620bfc21384290b2e13c45f780170122238c60985fb2ce60824138914f18323d4401280651032476cb5d9036983300a40558831103201947a848e38d3a135c26888e3204d2fbe23d929c91c73bdcc43936085ff13a423d815d30660c0c10a804b0bea00c407a80f7234a1b9c17f86b305b254d4c0742ff89d203dc0ae830308f660cc10a91a5091e1384392872b1826306437380f501fa012c2fa803111c62fbc17f847f08f60754af393d097df0edc21b970517dd306626b8d1491c7135c69542ff89ae345a0aeca6f0bea00c424784e901ee138407e80f50922124c23f847d292244cc5ef8053007e010c17f815d0d665964471938318321b64372948d2905238e21388e3183713c45838c12983300c4a4893830db21b942f8928e97bb09f4a2543f787ee081217fc5f50062014c8998a6f0922524427480fd05fe5a0c10087190be21b949c64b078a0e13d42868c3a94df17d427480f7091e124c23f847d048e46b436497530d5e44cc5ef804302bb0b6420d84270842072c136812b051e05722fac4e901fa124423e8479160e29bc2fa86c50d5e306439d8bdd231e5b625eec6f10dd62f7260cc6df0db62f76adc8b630b2117d653784e901ea03dc248848f08d213842fa8b4189a2453a2facb4109de1b7c2fa8bdd182b312c8af4bdd9852144c60e4b638d1a10a43d44b4188fa11e42c88c130fce47a2537c4e9091e03dc270849314de3bdc7a886c50d5e59f47a78f571eaa1e645324a6f892229bc5a08b438466457a5a0c4e901ee123cbc4849114de13a407a84f1091e03dc27080fd092611f4609872523d259cc2fa87ed0dc22d8c5a193532b262d04ac8915696c70abc5b28bdd172129be27480f509e22c1c24780f709c2124423e86c50d921abcbeb97892cfa304c3098619271249a45378b629827308427d8513182d2f7e005801100a52d0e09883ab024e06dc2014a6f81ea13c407e86272cda03f45a18b4102f206c49c18053001604a412c83ab14de2d945eec4fb171d2d9686e90ee96c71b14357867309d249a49c48619160e1244beb80f509e2123c07b84e122565e24ac98b4116872d0c60e8c2516ca2f7c60981e50afa43ca5a1c4fb182a2d8c60d8bdd183215e40f287b722152d065a184fb1681564e2139592af13135cbc4513380260034029512b81fa1cec37080f526a5371613e9324960f13a407e80f501ee1244247849308fa11ec23c82b1044e012c10a8303009a60ccb8986c50c3e1abc58382d9084e10a42cb84f109c21a746e291332256627477b98851ec144ae813912b09ae6212c4ed619313709d413e9100b10b16946105133a1fa448c8f38f589b8b134461085ab0b3e3d9c89991e722153086609850118412c1e07e80f501ee1244247847b08f254d492b984d2b524fec0d881b7243e0d343c586e70146007412b826108122c1c6e244e980ae0854181989b09d2187c35782d9287a495c0be936389e22af27b4c5dd110513a6c4d805706060d04247847d08f26274359868d09d24e5c0178011007e01047b492ed31421644c4292d3019206740a19362b10b5e0cabd93fe9ed311f423c9713310a0e342c89253019913a602b989b0606089c248848f09260ac4c4f98a106c2090c27484f102c205ec7b4869d1ea2586488d4f699ed2446c13a90f49def135c77b58a18e56015cb89803100a201049c186f509dd627e02b989d0d665a3c55e5885b136124c23f971306c20e4c27481cf033a0464098988504d9) (ReplayFast.packedGroup 6 0x61164a58b2b2cda1d9410f920f1ec5174e1b98345064a482c24387590a7e6124b3686f703fa088c2e9563fa41a58fc9de951cac7f4834b1f56b9b08a0e7c216832d2d72009441f56b9ad2a06dc0de81fb2d720754138984924165474b9f821f122659b2c24c487091659b410f91eead731064aa5d23d267b1cac39295b4964b106419287272446465c3ab87e9267a48f496f825904be552cb364b2383f606f40db96b895a72b4c5928b230afa2cb2592c5790aee2c92569cacb159215d4569584583f603dc75c5833a55a5d343a8951cb01f151c4fb554b8022088c09284830a7a1a5ca0341fb871e0d2c36c83250832603c0fd81f52a960412c07c419071e0d2c36d86d92a3a1c640ea8325301e0064c238104b01f06dc0de838f0696106436c923d0db65474092958702095ea63b284d916415ae627686ed098a482ca8e5683871e0d2c07f87192d054cf620c838b064a1c9ca03923d03b2562c99e41f383e653bab36c0c12d71085e10b966ca7f3058c92f93f8af0f03b454b57418b561d7c56e57378ebe4b5ab6ac16b28da5b54b135705b02651fab7bc4a72a3d50de012943728c55bb635f9140ad6300b403855f182d62aea928c1f524a14ba650092e90df627f2974ca0125d257c2b4dca010a1a27dab36c21300394ba638c8a010e3a1be437e8a0313ee4ba4280851313f227ec25f855b09c557c6a6089f08df71bec38e52e9818614644eb4b2f8b6e4ba258dcb1b0a1a2cbaaeec7530f4d576e10a82d8a9fb11fca7e534ba696022295cc397257156a631c826aab271d641ab5567806646eaab0d0cf2289531e37886eb0a8552eebd088caa14f429c86a548d8db61bac2fc54838ffa171236ec6f10dba137aa1dc16b02c6422a30bc6172495463e33a918ea803236448453dd83ca43d2867c5b73089416eb168e9b092658b48fd963530de433c82d91450a461344b5f90d90eca153c453888d299a4b1c855529d826a4afa32dc7730cb61e0cb58526f894616e40c1818f011a12e4937929d09dd4f5634c86950442182a437d25f1871104e4378412a7a31074230530382c24c0a9e2c16b2c4d4e363898c4ca6cf124c9684d69892235a29a6c4d92ac14cd607694648ecf18e43b3532b802e04aa986c4c3098204a294ec6ed0a722d8c2cb526f8b26165429d8b62a4a30e34b444315862a4612923c215312548fe192838d06ed2f461e583c317a148de37f9247298147ae220923729812f4e1dd83c9078a2f4a79bd1412af22d9479b51398f7e6242895c495287535a6252986287e70a249e242cd859a35a20d9c1b307e51cbe14b96f68a171cbc28550ef894247aa86ec4932d59214604d88508827104cc245041891e4d9a19ec24506793da625192509b8b0754bc3490180824c32471c70d1201131e07288e281c3038426348fb8a6223ea695d4d32be1346e24594ba9a2b1d4c2464c3bab3a59f40464c399026524a61bc12f2abd30d62d695cc9867026c4289856985f16e4c224c2d893e01744344c298b6e44f2613c4a1269a204c031800100064f720c6c18d076233da5c0c4ad1701116694d82d508b130969c3867098431a5491f935c983300aca5085dd2bb6232260bc2912c35301e21e914497ef18bcab34bf589a2524c2d6980a97e30a0c5d5c0232bb92e6625292e6972b1294357951e97034a0c31f82d300260054246808d27c64aa255dc4a1298d2ade99a88249563039409548e38b16500236ac6c526b117d63af87652289071624784910bea16e460c88e3038a2d0c119967f049709c453741c5891e238c2708c190bea12c42dc85c30922124c23c81c52a6a495c01f984d02fa2fbc0b081b90062015c10a824b0daa5e245588ab7223636a46d59370956f1eb43528a6e95632ad428c8c2e94df456481d97f322a11eb613e97408dab420c81f912122ce37148ae424b873656a439d41c589c211fc23e847b08f21b541258b81038a0d741cd87ad00164f520e2c21509c207141b6804105b20144005803104a629bc3d6d7890f5929be30b873b0d2a1b6c3d547ad8f5a29bc28c8503185e305ca4d84eb02561b7c3768b950f161eac61a87b5186d29be55a8ab70a022ac4a4d84eb02561b7c3768b950f161f1c55c47ada4460eac5ca87ad0a322ad43dd8aba8f5b30bc61b87b50f5a0f7c61a41c5868208540e2841b05b229bcaba958b04e20a3c6c48de51baa3da468d41c5842a0714098821517320d042708bab237a5e245ca8bf117ea2fdc3e78c3897eb1ed43e18bf497e330c45f887b918652eae10a8b9909e22eac537c21504da60941d3919914dd2eae1fe8c07172907160e2842717552e0610a80f501fa06fc0e181b9009601345d58421024e2e04604c28f26552e0621097a904ae007405186df0dda1e2c1a684028497138423e805717be03d407e81bf038606e40928b8104965b749c4971c8497138461082210c5211a487a915f0506092c16697892cfa3022610c4e108fe11e45cc8bab06de5ea413882d12f124dbc234824b1813457c6258c270f5a30b25d5d21f05b255d4ac58325064e1b843c584029703015c07e80f5226600c4bb1805300862e545c08b998852487c3d54b95a10640fc8908fd722ce2f748ae4b81af12070c5328a610f5b1eec3e18bf28dab13845d58057226603f40df81c30372351c3d686d500625d8c61246d5855e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9e9ba8cb68d3701b41f783f10ad651341f783f107b21a6c2b6847f18111a6e2458c088ba708d4584445bae5a116a2bec031009651022bccad31c2115de1c780c30205132e0b6953a88b71c9439585771c2e116c50042c386e60b0a22dc9fb0f92280a226c32528ea040a20ac5ab0b3e3d9a209c47b091219c21e1d28128a202c20fdc509125d03fe2bc84170f3901b61e1806d01fe0e3c1b5845f037a070cb4a81fb13f50f0e1c7806d01fe0dac230845f0ff64d621a2c94d003907c6240869a81ff0e3c0f8871501fe1fc439d429d88f25a8a0fac67b082903fe03681f1068a0a742be80ff03ea5a544fd850913ed0d160e182e18fee119214ec57d01fe07d4594857d01fe07d4b4a81fb9c2627da0f8c3c303f62d6c7ac92010afa03fc14e82e1047201b4209834503e203dc15784650d7e20021a2c57d01fe07d4b4a82e124020e3c1a28102882715f407f81f52d2a48041c78107068b113490f41f1868a07c4b4a836f064a104c13793310916132a209c41d2b72351c2628597090a4a4a1e1c2e1071e1c3c39d87fb09750b8614e857d01fe07d47ac8b5b00da070c53684650f621ff44f7838f2d2a532458d89ff2d2a0b84502864b0cf6493448488d90d4d0b86590850d166d0a762be80ff03ea3d645ad806d03f62bcc2ea8413053a0b841e181c314da119433587b108b62bb4599864d0ba5116e22d864f0ba74b745be445b95de2ba433d924d0c96500435443c3ad2a174c2b58b0b0786151c22d850915f62baa22dc64f2b52449a1e1c50915f62cda170c1fb1eb215f407f81f500da2d6c5798413053a5a542e9845b04f609e417083c314da15ac58587690a8e280a3b4d5a91eb90f0e59983c31619116e2be80ff03ea27b2209d69515f63cdc5768ae315de2b7c57587470f66451420988f90e061da422d4f37ab524b7479b4ccf940628143d98a0095e715f407f81f51eb207ec5794afba5ba59c2579c38f199e27f222dd2bd15cd0a765798afb07862b6a0fac1bd2d0903fe22d8497053a49dc05e80ff0e320d1c01881f4a7930e24106822e853b116c14e81c323f65c6a14ec45b23f60a7299ec6e915a54a36249807488b701b4b4a845b08ca070c0de921f93ee4e24ad94e138a122802595c7c90f6e2ce222dc57d064a48041b7845b243e572c192920106de116ca2f4b0b9616384c595521f817a05622bed201083a07ec1c7857d0916049c0de80bd020507d60fa928c9417005c137457d9eb207ec50580bd0af907d60fa807094db070cb6d4a0b9eb207ec900841d2d2e15f6949834688f311e423e85968aef15f42bb8a0f0aea282a2bbc5770af229b2900c06d2d2a0e3c22f923d037a4cf27acc06d2d2a0e3c20d845f037a106caa54239871e02d411c4cc3836e330a709c3c315cd2cee3de8b3a965b2ca459587b316592cd667887c70f662cd207fc38f01fd333e96e94ee9647070c0814b0983a608121a4c50d0a022962036c38f161207ec036830b060a4b741a44b0980da1c6458480bd2d2a5692584c305061607ec96e834694cf11fcbda45d395c62c241e18b2085fb0c4c083406d85fa01b438c9695068e02f4ad24313849251d217ec06d0e320e3c1a284bb0386174a036c38f069207ec9d6838f0692333c1a5845d27120c4c93b806d089202d40608a670f22384c17e83011eb22c8c91e4f5983a6087c10281d70be1384e1c7834903f6386a533c38f0692333c0fd927703865a547094313848218ac31481fd164a0c4a2beca7514ce15f45064e1b850e4b72709d4fd1b8937e639d96870ffa15aa6e7c7250e4e20026b3c5eb0c5533c65998b370f762cea667cccf071e33c4add975f069133c6add841b03f60e3c1a4830725b9333e1c78349199e08fc0834ccf999e55cc6f14ccf871e0c94225834b28ea517a563c66f158e50d2661c41d15a132de265875b0ded2d6e393841f24792c9620d8729044248f2568c123032503fe0de80bd01fd0a761c7810282ab057cba3815484730d2c36f80a28247589409141fb883207ec1a3838f06921b6491e86db03b2547405e80b50182514ca77823908be11840db80f716b6482c243847d091659b410f8269055e19a435c8ec6847310641c781fb06921b6491e86db2a3a0d1cb3894ef064a0a749068107047251d214ed23d03b20aec05e80b501820c9414e81b72822482c243848b2cda085c13482230616188c763429d817a0e3c192810727065c54b36819b090e482a043c1d9008e021a0fdc38f083207ec22f81d5050e0a7490f82bb2e7d0a7620c81fb053a0e3cb4a845f15a24cf2591cdff19a6386c5928dce853b0e3c20c81fb08be07541439683068a2b4414e832525be59b49c1920095a30e3c93b80bd0e32174eb0f80fe853b0a741c7841903f6117c0ea828705765a0cb9f85d32a390a761c7841903f6117cadd81d501d648f490f86d92a3a0d2c93b92ad24160a1c0608483090e11f4245853d23de59b414e8305057e0c0401c939d0baa12e42ce87f7158e2c8c6678cbb1996330c65b8cd702d61d945684ccf999e359ca358cfa999f333ca358d71164a356a667cd0319e22c96142876515d92c8e89e8ccf1bf2384c1428765275d07ee20c81d5038606dc0de81fb068a5ae4b1f8b23164a2b4c7ac923d2792333a7acd13d2d2a070c0db9833037a174ca8e875127923d64c22980f1405) (ReplayFast.packedGroup 6 0xd6c12884930dde1b8404181b301861b143c684e90af20fbc8a28249036a554a2bcc327064a0b8c2e58c8489d3290c642406b80d6110c1ad84a70de61b8404492870bf206cc49484e90d8a030a274c4e90bba32a2274c6e10dde1e346ce8d831b3e10dc3b0899e8887124c37986ef0dc20d941ad9257007e5ac401695cb03664a1c14882950bf224a427490f50d8a01443d48d9f0f1a06c42be844289d313a42ee8e1889d31bbc37083650d8a01443d4878d036215f422185dd1c4d110e124899d133e1ecc4d041db83f21bcc37084e9088632fc2498c7f2d62551414882951b6e36d46be85f91b4a1b142ee81db224113a66de862f09d1110e34e84432ee6194c2744443888613a66db86bb1b69110e0248db518fe5d4c2214049809236a21e0d4e511a50126024836703f21bcc306404986ce0d941ad836900920f04362979887830d94024836706b60da4bcc81f918ca0f0415b8cae87830c9c194836706ca07e416c826f0c5a609435d869d195e32d465483c1052a0a3c62f8c7700464a14274881b10be235c17a87b921dd0f066548cb50dde1b841b2835b190a11843c68578809301241e08ddf0d761b1437986e12db215f6370835b0e75131625e8d48878301240fc8031098a54a4331857d078252422e5ca2b077228b21e0c1df06ce0d9416c86ef0dc20d6c19383250d8a1864230878d0b96173c5a68bb517762f045e1837d0e0a0f022e7c327064a174c1c1861517722efc5e78bcd07721bfc2e7461587060c9c192861517962ef45db820f077a1c14c2d4615864e0c943e594ed228a0ef45d945d396962d3ca768b508b97172c17183ef1ba20adc67745cb86ca1bbc3d48327064a172c6078bdb18222fa46028b6107121be41e0c3c10b9f083cc2d45cb8b9629541068327064a173c5eb8be506fa1c141e0985a8b9f1be49e487b310ae23ccb4945cb864e0c945aa8b5916ba2d7c1e090fe8afb0124018828f2a5101260248dde8af310dc3b08bc283ef0adc2509632809307e42bc861b0d8a1aec2be824706ce0d9416c836900920ca4193832b304a07dc137457d86ce0d9437787a905b237ac2be8de50bba36222beca77146a19f453f45798c2a1822262c03129a5116e0148470888f0c9419591d2888717746be43ef864e0c945ab8327064a0ef41e38b52849310dc21e8d5683f31abc0fc80c2816b32d405a8c8483f31abc0fc86b71b6907e635781f90d561accb0d82950dc21bbc3c682db06b60d942308e21016a37320ffc7bf125d07e635786b71b6a1a7435786ab0d6607e470c81ff06520c9c66892fd1036217c7108d6b303a18c20ffc4a51c32092411381ff1c42334497e881b0b324b9c6fe94bf21e9092670c8cd10492206c97e424986520c9c42f981d05e507fe018949083f31abc06141db8dde1b841b2835b064e0c941db876108c21e34082cc0317c60ee45f540c386ce0d941ad83692f31030652083b9148d02d621b8a4280db030c1c7810700da115422281b70186174c1f683ef07b20fc41c78105018202d412484c4818701b406185d303b6115407b838f243a07fcb3b8445036e0fbc1f8832500a6010c9c18b5b08b5076e036838f03f201b40ed844708a6174c2be80c30e320fb41ec83f1071e0c942bc84430026010c01f938316b61b9440085f70d5a0b64133457988da12242fb85f90d721ba2221c0c3071e487405a80c1003a173c38c85f701860e3c90e80b5018200742e9806d03b615f41f683d907e2110c400824916b5110e30d913283b70e3c03681db03f30cfc08141db83f244cc1c7806d07b2076c1f6862104cd0c4e3ad92de83b70e3c061921d016a0304a2681f90ba615f438c806d07da0f641f883250b96110c18986292ae648f40ed938330bd0c4e03683d907de0e3c061921d016a0fc41f687190afa174c0fc85cb2e2a330c221921d064a15e41b983128af30fbc5ad923d0e565cb42bc45cb88ce172cc3987688b9718a42e585f9079e543a0fcc0c3071e07e441585d3097523662b785c5094612da415c30d0c36119c1b582528dd311ec33785f885fb0bf408146a98f6a2ce2310c41b060a119a2e9c06d07de15f40e185772d35076eb3281da89c7107c3d541db88da11ec56385f881871884afd806d07da1884a2680c30e36076c1c783250ba6040c22291a50dce138a2e9c0310ba51a9e40f882a8d37134452e43c380420f0a310c06d07de56922bec70f0e4a01b41c783252ce61cec22a84470206041c91e823d28e9092612481d9043e099a262cb5b08b648f2226d89b1eba09dc7954343affa0ebca0c424983b24b9413641db80da0fbc1c783250d36070c2bb81db098a0d0c6fc82490ffe111c31591990c4109261c7869b038615dc35484c500da0fbc1a18df9016a092424381db07da0fc453383d9089a0934c18846706de55f2262c38f16461a6a226c627164a09aa124c06d07e21a6c0e1857707de123c2b741db80da0fb434d81c30aee0fc41f78a6707b254b434d806d07de0fc40ed85b3091e1ba4262980c83b7378c34d81c303b6107c354838f0fd6119c1928249071e11320edc06d0d36070c1c781db0686040a0edc06d07e20fbc34d81c30aee1aa453383ed07b20e3c19286a70afa0d3406081db0ed3106c13541db88da0c9491e938303b600722bec6eb08da1bc4018857d1a551aa634d81c328bd)) (q (ReplayFast.packedGroup 6 0x126415585eb0842156c338421b84360b62400c49f056e1e6434247ebb09a065a3c9c49123911da635c94288e7314749ec875f0b4253c446546f589264702379d58f02051ba63b295d68d5b1dd437b464d806e4d6a2afc55f2d6d06de0db96f28aef06e42bb4615872e1ce2304c3970ffa284a2f9c42727c1174e21393b88b9f1c141e383308b971c34b6045958e1e59d22bcc70f07220d32073c0e72b010cd6ac7806c845f1c1c0f28335045d156e1f594d68ab3054caf744e980160492262c4750b3e4ec2221c44300860104b92444380a2014c11e91a487df1d74aeb432984e20c162ea939a8607156c26f4267812a4bfa128cab50c9a2a8a0fcc0b51915076e54b8503162d041631784a1113d030e1208202816b377c0618da9304202d2061d81f1b5102d637986e10bf236a405a867500921bcc1b3824d2d8502d606180b51b52128cb698de4818702d40249351009202d46d48f690dea1b8426f835b06d20c9c192832b01860414bf5823f006209c414d97670976015c2ce80eb0206033c5b98161198a00940328819109206a46af41059b5202d437986e10c8a17e408280c300923da46688dfd03272fc487a410580921b841ad824d097657142db873a8187012405a84a326d502d66d480b51bd65ab40e280c2816b36a405a8da9020a331486e8dea820b36a41b4971506ca066c024832706565d9c095921b1a0a21bc6a240c3ad5a11fc252804909761bcc37783650d2e1a643d587eb062e093492540b5a4363852041c7a1245901ae3cc97e88093012404180b51b6a01ac6db80c31afa0a0c1408cbf2226124c08240c3810602d46da804904e20c940618203048e31fa061c083016a36d4024827106520c9430d8201006231fa05ac04904e2550c06180b5009209c41948327032609dc13d8cbd21ea360c136847f020b020c02482710dde1b841b2835b064e0c9436281048327030c05a8083009209c437786e106ca0d6c19383251c32367466a86c5092609cc8a0810580e6054c0a3878b08ce1002061c0b5009209f413a982d1b3902d602482712a8602d402480c304fa32a2061c0b5018601241388329064a064c30d81050411064e05a804904e20ca41928201020b00d462f40c381060124138836706b609540fc40b5809209c40189529048e01ac70c827d19a20124138961b0185020e02486c90d86076c0418cd105063862041c6c90d8601241388329064e020c1288d9c81071b2c36186ef0dc204143c5804904e21b0c3658105016a020c364835b0dc21ce41b286ef0d6e1ea41948369064e0c94c0c826706060c1415f81f907fe339c0c98d9f1a9a34bc2b0816306aa283a082c6c30d9201241388329064e0414128c25103f31bcc37083250be2080a082c1db009209c41948327064a0414200830504cd076e36491f721ea076c36586c30d92012413886ef0dc20ca4193832505023734133954f060a61020edc6c90d863862082c10505060a146c14105997a0a04660408388a2020a05ac6ef0dc21b0c365878c81071bbc3708327064a10041ff814b0f150126041804903f21bcc37786e106ca0d6c05a86c90d861b2c30487a90e720414bf585f31c3238846258ba3174e2e9433e87bf16de0c145c2410580921b243618e1900921b8436586c30dde0414144878c820b0124364810505123732082c0490d861b2437086f303b617cc18586cb064e0c9471090f50ec2177408242518606099a0edc287009102d602486c90185020e0fc80490d923872024c04900d71aec6ef40499bca01243628dde8093076c02481f90d3a1b3403580b5010638ac1f7862f0b3232d4ba98ce51b3d020e1ad836508ce1bbc3d486f306ce094421e8a5700ce206c42f863105624b143068083195d09466b9825107df206c03342518c5e0d6c1b28467064e0c942cc8bf730221d746ab8401051e33946a64249a5fa467c67241b38b465bea05ac0b51be1057625392c502ba12d205ac04900d607e40ed80b50b3a16e42df8dd50ebe06cc5fb88cb23b61534291851d193654d469f41b3995e385401f93972fe6349a05ac4c5009201ac0fc83650dde1ea425386e1016a554c23e848f25221e2c7048e150ebe168453940b5856201241b286ef03f21ea40ed84a70d3a18bc05a88d31c1e129c25a92e708fa4a446248df6816b18bc93593cf096a4b9c0e28c9280d707e41b286ef0f5201ac0ed8049094e1a7466c8cdb0c5e02d415881b3049209446668e0f11a649ac9e792e7199109460c184792aa5092631785b90b7e33346648e0f18ba5e920d9c06b06ca1bbc0fc87a919b633640ed86e106b6119c65c843d0366410439d8ccd311e1e645fc41b399b610f437786e119921e2c9b440b580d601249628c5e810719f4527406b83f201240ed844309261bcc37092c700d60a54c3780730bf2054c05a8083195102d637086f509ce343cc138d9081071b8437a84e70bba1b445c9406b83f201240ed8443258e01ac8ce8033190a32a463b8b7918cd01ae03581f903b601242218c850dc20d6c377836501861b143c68461196a10dcc17406b83f201240ed835b258e124c25386ef06ca1bd41b4806b002a020c046825b091a02d422f84612cc6170c0a487e90a8613bc2ca40b5836607e402481db0886030c36280b483671bbc37085590f25020e0fc804903b64b1c03583670886) (q (ReplayFast.packedGroup 6 0x223428b801b001e091cb058205207e17544864965801e00548da91628a2f2e148908309177a45142328964862b11ac497851709fa2444adc8924861302f47ab83091bea37c45de800f2ab63b32184c309224209c4033881b0b322f0c8b183150d5e1aec8b4916729420a3c87d4315979a0c5413880671032476c5e1847b1796457490c915509a24c7c291894f1356420c09b84e0979b2f0c5e6829722cd2f3634e831504e211ec5e5915d243245545fa84d10c964e6a5e5cfd7062a2f0c2438a6d10de40fca959082978745145de90c717860c26007801517721b2418480531dc92f0e23298292241266610c860c92f324ac33c8932817b02f47664315977a431a05ecbc32c36572c5de8bcb2242594cc1480bd090257d45de90d6817b586c14895cb177a586c5e59653224202f4c14905b202502f6ae58bbd2c362f2cb299121017a11a486b8315086a266205ed5cb2c362f2c8908bbd2ca62f3419783b7001e0054240936b00a2014c05e861b12f2260421a85dd21b12f36ae58bbd2c362f2cb299121305242aa5e5c00f23752f0eaf49144961324741dc891e88272c242094bc1828e557a5decbbd1d992efe38885f0977b244c5dd81bf001e00540284bbb88f6120425a41fb83f6249a5dcc47b090212da5bcc32516f25b940f94bb7808213ba58ac36124b92c3e58a83b9078e2c3a5dac6df2fd92c8e1608b22976718e41d58297265609b25d8c3ab052e54ba5d7c13102f64bc222dc4d708b52eb6422882d28ce0014a364ba7a8d24be25d2c5eb1ea1214e248829f10a52e8e2b380c50ad92e3624886bf17192e4e1af834b2c0d2e362e18a1697172d4491386949713136428e953f27512e168a2827922412de62369394962f45bca5091709417282c094408f895a0b4c04741f78d4209f40fb82b7000247921ccc399162d2dce1c9830d24c92dbe216869d05de2842433c1d5051e593a432c2430062015c899838f04011c1602094ea8b3721ec1e944c18a7a12acc34440f8982137a06ec3950836174c1bb80dd0b350cc620e841b01190b76069840f10cd078638281e10662219416e4b618ff6499a5afd4230b012d7690988e896b70e64b79430787f249420f3c393060e117a0ccc1e703310b7616e969096b314c42b646879a2a1a1a047d377011d2d5e38381e530b52d5647694c087db0e2c1f6846096a7498c66f4b518d2a088434c4b4f8542586a305d4a7264517462e8860b08da00725a6c40d041a0e0c4274b4b8b5e5eca59cc4db09ba4bea536c5a701da521c002946a949f29b45274b3389065982594c52305025ce42a64b238c7e4aa4bea91972d192c6e268939a962f08542e94b0d8d8612ea585c5350e9a15ba584c3ad2bfd210689586b92b062102182c4cd060905760ae84ba95f718bc4344af38d7612ea577c639052e0d42575d37519c52ba6119914095bf17ac53f4ad3abca2b1e8d391c6956b311462387cb180129fe24891be94ef0d841ae819a8ccf1974333848c94db29b45c587b3171129b63df87b91759293e5d88b8d0f962eba523c14d2c55290e20c841b2551290614a807088272904154841287030e0491b47798e26137a3b6c76d0ef24b7a520c7750f0a4b7a51ac51d0ebe516a516c1d905965a9a1a3c74d255d08b610682e5045902f605e8346945710740cd4a0f886e09cc17a49fd8a3a1274a7949f187ce5ca24f7c4d90a96228c4538869111a18b49fe93a8912b4aec44a95050a99267628e8c2c929b04f4b5249098ebe5ce4b9b48f98c5e3482479c5f51855231613e91b1118a233c40f881d238e0004af248eb827214dc95688510335227e13b91128fc34e1c33747939d3209c411a961b1e3d08d613a827d04f208d48a090a90fc21e4c018928f048e43523f0c27d046a09e48a08275215200942ea94931026205c4468471099a1f84807889f09a2432a44fd70120b20cfc9668037234635bc6b8848f02a2473c9b280cf0732434c00880190122497ca3b8fa502c2129c326808e8fc317540129493102e2234486479384fa08d474c4773a59a02649ff43ad8c860eb460446ad813a00dc0a8833f09b6033a336c03f273114e625185390919102692f88a2846b09c4204827904ea0b6c11a90a08cd7124435d85e90d5a19ba11ad1ab1d2618e48f793ad084217bc0ea9543006242dc6b183ad2c9e556c96f938305b2007411a8bde881309c431c88f304e209d413c87730812428c44f86390eba1dfc855866b2bee1e4a335c40904ea09c413c8773113e1dfc85587850eba428c6a795430c7219ac801866d0f27416429185ab004a575a336c3ab04da07741a1466b8efe42acaa18d4f0f0a1d7431c82db004219ac82c83ab04da005c0ee81d91af6109c031881923b64b5c852818b0f260b62335c0210a4616acaeb440984e209d413c8773113e18e403082db23de075492a93ad2c02055c47c820304120854018840907be19ac3f092410d7609541bc89fd13ea28044f88a05231a1efc43188eb25d119ae13884910cd9102610a866b08120e4c31086b904a923e6138827504f21dcc44f9601275a18e4a8d88f2913f18e484f889f11e71244338489f8922075444f820900623a4244fc6390cda4eb43a8922b0d7242ea3b9c4950c72550c338978d0ee61e0c84f8d5b25be07549d6938707623a440189847041120ae31c93ad241e) (ReplayFast.packedGroup 6 0xf6438c875b25be0dd4036837e841b078c06a820d13a608c428c894524520fde28089b6870b0e541bfc5191289083606981a103c608341ca8313925e1464488420da4ca319c20f86b72c521ea482091f883c708340f18bb905bb0b74633420d817a006c007801500320fdc0698397041a0dfc16e80490e4a034c0d080d50912121c11889850e1a0f64189437f81a6068431084890036107c93297d508c5083606983970342188416e80d5041a1334237823112e2107c9328b7308c60c2c4ae83b706fe25a2106c0d3072e068431082dd01aa08342e5823112da107c9328b7308c60c2c4ac83b712ce0dfe1be81e0841b034c1cb81a10c42012439280d506fe2d8496f820d0a2e251449c8935076e49941be81e1061624da1bfc2dd072e1c341c289a6841b0dfc06983970342188416e80490e4a035430a8b6125be184c28b83b7122e08344e4897124ca07841858968841b0dfc5ab820d041e25ca206c16d20b1068606981a117750fe6235870d09cd0fde49687cd124d034e06989208423084448d41a18382244a06ac1a101aa02f43d9892e87b30e2c20c83d908c50e46244848706de1064189434588d6237a0f8c00f002a0d1206ac1f1135a068406a89d0868b014c76341f1834214344e841a1817a0d140f8839103c60fdc1fc985d03410fe605e81f10722078c3da834530ba26821fbc9ad0f6a26aa1c8c3910f6a1edc4de4391939a1f044df41f185ba07c44e38345072e11bc50989ac83e30b7405e87b703e226e40f189a707225994602439185ba078c20641f1817a1edc1a2839708de07c450989a483e30d141cb87970036003c0f1938912f60e440e191e90c425a3cbb1861303e225b44ac89a90cfa079487c439183c60e5c4bd83858036003c00a968f2ec6256402a81e51d410d163cb80d3017a267c4cb87b503c6266c4c982dd2911034e05e842d01a61e5c3dc8997179a104c0f182dd135a068623789c681ab14640d0894281a7035406989d10a3214044a196651369068691485011369035606989d5017a11b423581a11b4e1c2c30782dd12c2485c4e587d9139a0e0c177820f131e1c842c496c1063e102c4da894301aa213a0d0c0d3017a271c0d087d903c611bc4d641e3801e11ac00c85cb0e1a284c2ae839117d5068606989d503c6272c4e3846d08d60d1430f896108de26b438692170342263a1a2c0d311ba271c00d800f08de26b43869267040e260a0f1c613170906862e58943070a0fe410783b916ad034e05e846d0fa2317c06981a1129627043ec869116c60b744dd86db0eae26e4933898912b6078c1de8383041e311c5ab897f072203141a583f7069906860698c5f0b8e06841a282310b122d8c36d96c1087e24ec28189a2887f11bc49f84f913610d160d080bd0f9e26820d0c0bd0f9e1c2cb6082dd082626ac4a0858917d1034e62f80bd0f9e034c0d085c7087e0d1420982dd04610d1605e87cf091212042c48bd72b3a317436d96c1068a183c16e8696868b268434485e108de25c44ae89c3127e26c41a2898a8bc325b44ac89a91276268c4c3834585c61c8406a8344887f369c1188c5d0db630b49304231939211bc4d741a1817a1f443ec896f2d1e02f43ec895b03c60e0c10682e30c2618644dd89b9242a230c42b823081a7317c05e87d103421f644b789552d1e256c06981e383c626e416ec66305b9034e17180bd0fb22704236846b0c2626ec3908c470b961c3449e921701a626241a2c31f1699078e2ea895b0036003c46e820727ba25fa0d0cc5f03425a3c62f85c703420d1413882dd079210fc30981e312e225741c181e1271226020f1c7010c9e11bc0f145c788d61c342ae895109bd078e4b6895913520b7c1c1820d03c6171c2f0443f98be003c00a91e900aa3b1a206c9a70a1e24fa16ecda70c3224320d0cc5f017a1f3c236846b129e104c4ba89570aba162420689ab13661c8c23789c51b4e1c2c4af96c1242e0e0c10682e3128226340d0831f077a0b7421f434598be006c007846b002a00646328951128e198c1a2846f17f22522632cc6518bd319e491846f125131962ae8919124611bc49486638cc617c22aec46b0aba2fe262fc0bd0f9624ba62ec42b2d55311e05e87d9134a186423789b8985b369c30f89a1938a11bc4d54997938226844cf87b7132d1f6661689cd0fb226fa616c7cf0fa226f25e6cbcd0f961efc4ea4c2b8e4e1d2c02492de8be311b438586190be1301627a89b087ef006c00786190c3e0fda2c4c46b0b11300e38c85f897f31c3426f49538e121d2c3c54951817a121c23d800f08d600644a9856f0f9625442e593890e1a2fae06384e497d313e44d94be58e2613921f8c3f123bd2f8e244848117b7106cb8c4bd78b1a488a5c2c46d1709260e4b089c727ba260a4e0c9c113aa1f144df49c18fa21ee44e043f9a712260a1f2c3f907c92f3e4d583038e260c0a5e6c9d30f7227425e5c42b24212f0e2308bbd87be0fd41364b858d12181a2c4c58909d5173e1bd85ce92cb622c90481f0921b11b400d800f2a4e1c2c2fb45178912121c1cb984308c5104e20987c30f9e2752209c9cf0f722732184c16b28c102f67668309017a3d5c4b29121082643ec13a891888272ef486380bd1eae259428b8df51be211ac486841322cd24368b18309017a3d5c5de90c712ca448401295e5102e)))) (q (q (ReplayFast.packedGroup 6 0x3fe21a931481a73f240a68f80818b45bc89286a122e102f61b0931880db1b14763401b86fa2d5a00cd3710c550056a6691fd19c9003e0078bb900320b7400a801980362eea00acc6701a6003c05e81ff177201b438880c4801f2eec007806d091211b423584810f621fcc3f787e301a600542fe869503320e1c07f83250e2a0684496893312f2104400c8441076e07943b686f70e821d443cd891f120e0eec47689190df60ba20f2c3631b7e387cb4482410d8e07f431140199102240c44288ed01a610440cc8387002a01b45dd87f30f621c7436786fd0f3619e400c41a181fe034c0368bbb0fe6003c0fa40ff977601b43f18933033200542fe80d3177601b43f187f30f6210440d080ff03f61d24496891d12f21a2a0d0c1990f62068448e81e516aa241a0f2c0d3082206641c380150bfa2eec03687e30fe61ec44968979123e1e6ca6091eb0da623a41e288bb123217fc12c82108343034c20881990f6224741c383b923d506665dd806d0fde24ba00acbbb00da1fbc497801500da2eec3f9892c802b00544958729034206640698bbb00da1f8c3d8846d08d624cc48e891708225304a7d88f1078a2c2442a8919064e1d4412c86f712361c440f2822c83330684175872901a62eec03687e30fe61ec4244846d08d612041c086110d3207e43b882fb123a24a448c83c503310bee069825905f62c2488942eb81a62eec03687e30fe61ec4007875b01fe0e040fd8933123a19d4205869083eb1d6c18380fe83432eec03687e301a61ca438a846d08d60c9437b875103421d043d882eb11d2240c49981f50f36463c48d42eb80da1ca438a846d08d60c9437b876f01a60e1c3d8871d0dfa47e44914015977601b43f187f3002a24aa174c723125107ee48f892d04b20b9c48d41a18822102c4c840ff92320bb449640d584f61e4a069c00f124103166158932801f003c489401b80da11ac181401988d62f3a007c06d001e11ac49187130ac6137a00ac46d0ba2181a007c0c500da11b400d800f08d6005400c80d3017a0354393874b083e068449381fb125a03fc3e986f70e1224ba0fdc06d0e961c9c236846b00921bdc3848314834301b406a80d3099a549449281fb125a0b740d041fb80da0354a928925083e034c3a58727018a11b423580ff0dee1c240d0c4f7125d03fe036835b03f20b6c175846107ea246206ac0d3017a01b449980d5125a1eecb43892e81ab133406982dd01a9034e036801b001e005400c87f70fe207ea062c4cd00da006c00780150032245c06984871266031449680ff0fee1fc430b40ff80da02f43dd892f2442187463340c580da0c343fa80c518cd034e48b806d091211b400d80d3248a1fd45de896481a7245c26684890902034c34a81a101ab143449740d397c6034c1c9806d0912006c3f28bc281a712242368481061a0c0434b924b0c22319a062c61b0cc21b32036c0d50d1201b45dc80d30036003c00a80190f62245c49887cd123618643fc87e70ff617c44938933124224a417483830e0224643da80ff120a23544318743018a244a07fc0ff0aea5922062c76b0e06151449183f9014a0314199891c8c33034c48b806d177224c43e6891b0c422484174891904b224bc37c86188f6b0ef43da46218c422ee23e6c01b001e005400c82e312421ffc3fd86168aeb15d448a47c19dc23afc3b28ed08d132ee435f80d488f7177489a406d977211ec498806d0d8a446a2bac5730aea1a24492472383fa1c8a3dac259123d079648b891d03ca24a22e8c489001e0054240801916a2174434a475b922e24b417789208e4711b4601461980da1ec430c89208e1b45045b28f2f16f9034e0698bb88d231d24345c8db29810e062368998868b23b438e40d39262034c235806d177616f42db84eb00da1fe4345892f00da1ffc03687b10a0214344ca89a3068a13844be80a5078e0e02345c00f002a0144763425586c20dc412a468988d6576233ec4212759198e10a970a81a7187c06980d50c431ffc00d800f002a006430b40d38d8a034a30cc92f123e0e1c38e840b077a2d7230bc315124d11ee498806d08f6120436584b6845f0df4117461589161a2a307c44726910fde14283f68bc30574aad45c78c722ec229cc46b0a711626148882a810f0b2c043415d97de05722bbc3c917a10dfe298837e8abb008418541e381da078a07fc7b701fd149e24b9630847303642bb41b7872a06da06bc0d70471145e253953689cf123c9b24487883e5c8a036c75d00d9118e0069414887f0084a054413b0722dea1fbc0212ef50e460109748871311fc68d4385aae64dba1bfc48f254d0c4e143923286170a14bc242318e4a43b2106c49d0a4d07c69db975683c700a4b6f41e1af5e58520d0c46d0c2d0356498806d817a078c036801b001e005400c892f0f92249a036c06d03c624ba036c0d3017a03540f1806d03421f1c0f095230a0226ca0f0c0bd0f8e14644a041a193a61f1c4e7406d83c6034c0d080d5090e11ac240806d07260c345b98b1508ce274c20e973109da0fda036c1e301a606840368313072a499436481f080db078c06981a101aa274c0368977070a1882036c0d5041a078c4b1806d130a274c1c4804901a606841bf83950462119c231830b076e07844b5423187221c5c28689ae80db03540f189d30092034c0d08489090e) (ReplayFast.packedGroup 6 0x1da633e95da88db120c2364761890630823acc27b0ec11c66149879a83eb14c40fa430d83060c3211dd507047519ae193875888d760ec2354663892a1da2174c72b05d10df6245837c811f60d404742c386ce0b0a180c3010cc5003e38c800e8bc7178c335495180ba2bea32dc0490cb51ed63da9340811f541c04748018d462002082c05d02090b0e1b882c28e5b1cb459a494f837e015a172c2e5145d252e018805310ca4e0a3d9ca25144e1ecc51447598eb2132437b47cb8716080a3e3c7cb0f8e1f3c3ea8a868f8f294c3e38a54929300a40128e2c86ab4d141aa98510fae2a224a3c03104860e3c02745778aee251c3ea87c31511251e54087bf15091f2e5418a810f9629424a2c0bd2fa1208e4118b1315b20b8c57c482390460b9c1728ad690472b541778af4877b2c3c57e8b03077a2bfa056c823015a614c5294943838e4f440e7442b885607ea42acb2d16562cec59b47bb956a44e462187b917f915de5288a530f76295a1e5c03710a9030651e80c1077a0f1c51d41ef83de00721e4c42b084e1a621dfc94316ea15dc5ec83bf17cd0f164a283c917c20f145ff43c987960f245ea494596ee2e841e38b82928710b45e98b749283026c01b8c33019d10e63b18c5908720584c0183d2927f438c13c913c922b05ac48a43ef8a360fba3f5c7eb011124f619784d301da0f0a0d9c81923b6212440988a102d6127c0d993f6927721144218837103e558a49cc00528c124de48d8376926b00bc47447d38fa60bc2499c16b25f124c601c9436925f058ca9d492d88ca2cf222fc35f08bd245e26c891728a906ce27981b292574ea445493a4925309e457247cd85621f32493c3b921c209e487543b984fe0ee2492d38311d10ee613a911282eb051407b80310a6e026c0ba885126be0ee2491d5a7124347749e9491f8a46574248ec03101ee4b4c09693c302f2615a48dc02f2f4d1db62a094fe88d7126414c82c5025e01ca162c4990ed903d612691b700b24e14ab980f501fa4694162846a923310dc3b192d72a7a1ad248bd6d70aa124562d48c5692271194504456f892a0d3c38d87830add2446195832506d20d6cc0b4315892a0a64a2c800d062910360b5840c860b125433483050acd243607384f0920f4dc4a3a4905813604b4a194903887a16bc0d648fd8262171a478d403298e150c36f85f691d3026c00e48df82b6033a46dc4c9014523562708ef713ed230e31f860703aa0df245dc4992d61227e142827d2225221619f81432add22060fe860c8ec31d8499648638baa49548a04857807200c442ac09b03aa00723b9c4952e0d0e9e0ea866081d30cfc01b81d50c7e0a3c60488672c12581c1d3958b0be64e0c3b9862101ce03a2427c52304152106149949e9057002cad742558412095491f47ff8c720a5cafb47fb9d525c547da47f9812a02ba3f8ce732a5645023f3c66103351f9619780028fc70a0c13f91408fc3146ca9547d98a523d2447e93248fa7089c177962300a90d2e0ea8291005a091c10292b30bda0d2c5c9835d05b25cfc9a092dc8d23010c16c4351800a4c4218ac63906a20c52041c69101050eeea5a800d054a18e41dd98668f9b0e7cad447b587d627c23cdc1d506291e4e26b8e6c8ee31df46e788408edf0a6431c846318491db614c863908c61f823b5c12f25e51d6e28d84868eaf548472e474f8c7e579a3a6c23f259a56323a5c3ab1bf51d2673098611cd11c7629b871c8e831754391c639052e5e3238ec13f0b8d18f629b86068ba312a4298929f092e174431e814f167253f238bc5310c0d1c1631f85d08e070dac1c246fd886a59ba37dc6c7224210e4889464d86be193237cc5310956121a35cc63f0952158c35c46f39c92344c72846eb9a263a7a36dc597195a1642369c00b29b91b3e24c863923a91b1e21a8c068d7312a4aba91cd090d1ad6139832f0ec60f5a358c77f0d7219ba348c4a90ac50b1e1638a43062d003e0078b788d1f003c3824667801e199a345c00f1615182e007860a8d13003c5754687801e1a1a1a3c00f068d157e007855e8cc3003c9ef45f3801e17ca326c00f2f8d0cd6007833481cf003c0734623801e1bca10bc00f042d1886007958e8c3b003cb3641f3801e07ca30cc00f0c99185e0078c548c23003c3474607801e4ad22ffc00f238517f600792868be3003c3a645d1801e54322bac00f0e9d158e00794a6891b003ca214489801e475a243c00f091907b600781ec803b003c00e448182be27fa135c3a7059e09aa236c58f03f511ae9c1929688c314f4be692a488b35834bf24411801e60da1fcc0170132585a1ddd3870db61bac9fa43b9a7fe4f321c1c6b522f90e06213924f05b10df6ac9826c843709b4213821a85931ae4a07423b859212b4046929b00262b0431f826f008a1ac411d910f1d7a0c5c3ab818b08b2138a199c29517010c5631c87e0861b05840c5954720b10c1e2919058860704b4b4b42fb8432184491342eb846a019a174c71726510b7629188f48423053ca7c8537042108b63b28b2884475fdc8894211801e026c019812510a2066c9d093de8163134426b9026815b1ee43df8a86800702c400180ac83ff29dcbf1819a83fb003c10e8223003907ee007935d1a2a1eaa0fac00f091e128c2d9848d260e4a7c1c441e5808608920d0c26923de50b20ccc281113d)) (q (ReplayFast.packedGroup 6 0x4b9c82086d51e9e250c7948247006246b4b7e92ed2266010c02080f71a8e5d8c5ab8b070296304ca8b84450396174cb0449439ea618bc2df84bb0d923ce434e8b330daa123c4a1814b12f615a24a1cf3916c2051407b8057049e250a5b0cf5313022d7626b8ef496af2c1c075949d02663bd401488e11e0d2d560e581cf2ee249cc9024b37966e164a5a6c4d711c3025447094648ff31fe4470d44f11c12cf68a790c11ea24e047634b3b8942169455f4b3989ce136c0fa465b891e14c42518f690cb649c259bcbcb0b212cd635f912b0906547a307c1450c1d22d636196d3116a12ea41ec531094612220bfc5b3091e128c29896370b2205fc92984ef107a2ed4a3f4b2d83aa187496d460f8c1e47d2224c14501ee5c548fa81c7089206721f1c3e30ed20802595c1612f711b0636094e89653148428f947c8623112c15e83109647313c3fc4b1384ea4bbc8334afb892e14dc57d4b0f834e5b8c0544b0b83364ab255fc529157d2c2614084d9139d2c0e01881d50596219c2f941a389b2068a580c4d32fed250609b89408bf31b6437285f9160119062ee864095ff55e488a4afdaa2a0d2e01682911aee0d2a57dc13d0ad92be688c93c520492bd60b181a895d740bc9e2913c935f04fc4d74ae99e723d1415b964a95cb61548c5960a95b328d48984ad7993a395c64c89c11cdd15ee40f857a866f394415b8ec0810f0754043828f066e590256ac53d090d03460ea82930c72125439186710f0603424b8c97128552b169998eba89d304f429b84e9298926d6008803928de4a923b7c43502dd0c0ea498163136904b60bb8303282e04b41d884832e691c8624c876e8e3f4eb490784890842506a342c71f0e421a1255fc05d0c5e508caa84ab595822c8a187d73f1c3654741874ab181da2a8a544ce3d04663b6a305cae91c6d137626d84dd0c152a1631c8486946f125451b46ad875a49543568ce8907b052cb75416d850a4eca087c09502da043c41e955095070a1474f4a81812a009c19788e1107220bcad54a3daa423a8a51dd3c7000528de3be86c113e128469ce96f125b5283e1b8941e93ff370c55884ec93ab370c276853f024926ee40a8837296e018a228c13108a20a241d589d507fe1c543c58643137527c631c97c093df077413449d5826233b24b5c28512d5274eaf3848b2a551ac614b86390d611e16c1582970c721ffc1d5826d002e07640ee82d92e160dbc1ae8427176635ec23e87852fbe19c24e8d4a124da2aea0d1c0950052148c49593a9106a068c7bf4941867e2502367c4990c720a64367866f0baa1d74aab847090c31a84c3582b7119e218499949cf8eca27362ee94cd139a224423a8d32939b54fca6649c78b46271a4e5c419083a33da4e4c53d30f5271e0b58ba72be126ae4d58fcc938b1d9440d88190b32476cc1191ca938745044e0c991131d15c62918571292526fe0b680952aa220f4a3b49bd84f209f48a049bbaa5a5082415c27d2735035e06b882a93734ce47e349aba2a25794409881f1036235c42f8dd3135645424dbc27d132201924dad1a71575103e961914104fa3d12064d43f081e03223b6c76d2889264640d8991102526ce2ea93f2936317744624969aaca5cca4abc43702dd221631c829728b91cfe8f493890e7e4644ad64417882e140c4b44641abbe4ea2209c75f27660e4440c84752f410e2607b888500224f9a0ddc28f029614dcb9d83ab12ae579c209864103760e224d7c537253205841d5807f0562282a33ec67d2cb926b614790209357375c4d54445889e11141bb49ab8076454a4d4c5d50641269e123984a934b20bcab249a389a211da4d0c63f2b2a4a524cfc5230a3a41ea4cdd7f12071266613889ee815f135c057479b8f3650724cbc095234126562668993827225f24c8c85f11ae207c01d4985827e14dc4c2498f84fa4eca4c6c1d50fcf1f9c956498b90e20e824c4c5a7130526164c292ac930f00940b58279086a019440c88492595261642891d119fd1f9e29b8037027221443f34983893e14a449d92f8930318bc00a491b86ea246a4bfc4d724b125f6905885128f2066a4bdc4cd002925e681d891d20fd25de26893f092eb497c45196ba922f245caf8457b8af625424b9ce7301da3a622bdd0ef0af62aea4b8c35f05b125bea4d934a92db1bf40109413108925aeb02820a82f305e41d4812692d31404562496782d6318a4b2c51d18691a2653b96f28d03595cb7d4309893e0c2220bcabf0a3230fa1acc16325f1083e26e84db0d1100ee13e86a10c5e0adc25088c503ee471c8778abb2c9a1a0410795f90076105c1ac496180424cd248bc8290209221607b8884922b524c8ee89169003570cbb04755abba1e9c3aa84868d07570c48a45c990de4202218d2bb121508aead391e3141d05be13c8960800f0adc351849d0f32001c13a96452d96206c409822b0452217c46b881f05ea20043418abb08621c842e4860102de0d624b1c751246925869aa806692bf3104b148bfa92bb44f483285c7852e18e42e3956a8fcb135cad394510fc902be19780ae92b71d8caeb4959894205b4aa896570101171e09885c68edb595caa845c78eda171a3e3c27f15c918d63e392390aed183631a860c92af04c4be441278262049a172ca1112ae2dbc172495794a20b8c51b49558c720a4c337479ba41e) (q (ReplayFast.packedGroup 6 0x4c345da937d280e117436585c12cbe201a1a7d0f5069e0c3c2a2814916860e021a7d0f50a8a05241a7905907025edc80690bb150243421c0d00d12fe43521a7c5bf161a2d0a19bc6f10bee5e8a18ac28500c9039ea5089811196143c2839312804f0424177828b033e22d4013813d0a6e039c1089481094616cc94f88fa81cf25340cf810101ce0c54689819f020204f424b834f066e39a421a8273070205840b587951cde02842d984e717ca2d621c0c2b709422744a6f8e730d46198a19bc13d15263ae218ace671a2604f41a78a932225039e5a9813d0cea3a7415b8d131d3a067c74f8435152a2a44b85841b08bd009e14588b5004e067c019814f12220c5419b9599033e00cc0a78911092e039c637838102d63a0c29884a309b90e064e898791d0d039e15b94f9033e00cc0a789112ace19d40b189d11576209442483811676039c07597ce870361e48a040e782c6067c21a92f9140e13fc1c08257159207d407384ec866f559c7564315aace053c01995991d3a39e40b18abb104a212474f88e125f203ac2d397cf03ea3a92013c3bb004e0cdc0a9819f02023ab45428e6102c6274418a8e72950b0adc0a9867501da2a1426b89811d0e0c5635d8314950b067c0b18a8d07022a4219bc4a11d3a399473c82b70d4d009e1dd8b4d094219d401391131cd239f419b86a6804f2d840768027167610d455b84d702d62604741883d1d0d009e197802701da39ec5a38a8515023ad437d95d31d612d867338e61056e09cc21a8b612c2216c4331c6390532198c73b4b4d96a6238674f8e9d167639e21ddc4970d923da4aa791bb0776007c5a68e6b01da23848a08b471cf9238619784d7000620c444796d11d0e238476d4b4d96a639947528b4d1cf10d3e24b834f0e2a1c6c6a54b61886a0adc25081631676537c07686a11ce52d4e0768e64952703b454948b58516067c33a95cb2c36584c22291fb2082054c14c88b492f7058c83848b592f622d48a0907f145f10d415b8b61167522d645a913d02d6245c4e8852920bd22d635082b7266622d4670885a92f7437c81284d712f5281e1db819f02c6281c5a98a2e96c31454b084b47ada2313c0f1428b85163f4460b91f7092e36b42508eb3056e3a143538dbb1ce12cee21a8163156f2adc55d4b0f82c661f2554c5a727f10a2e7e88ec7005a5054145961323f6128487a911b056e2aa45b0907c9553413c3539092950b058c04a8b0e92f7409488c906d01da25ea4cbc16b2be251a4b1348b5a1be4184879899720310a2e45a94a52a9e067cab3810121ea11a4ab3828b1dc239c475f8c4b01da0a045544a118d92090401891b7236a5bf425d80430b6e0e14bb187332d810fee29e8a8485df3d3408483fb05dd1e3635f93788c430584b1b43fb87f638e22fdd6730bf64b6a083c621020d0efec4c83bf22890fee7768f512cf63d441238031091e284415b8f530c5e1a841fd8f4f2be2209c42f88d72666383c7ab8f45122e16f43c085292eb63c1a277c5bd2c850fee33a84a3260216cc2518531091e07542b184870c2a039c27792530dbe51fc273878d07f60ff496d4a1194223ce2574c16b15d128465088ba507a9284633a8a11047e00c436491b52dfa010c49b4a1185b602d411f80312c3e0a1c372ca110dca17346e2939f0842252a585cf531eae3c1c59d8f4e85df0bbc71c4ae982c63c22404c6c91ed10bbe0848b0b1dda3d445b18f390d763da417793012a22167440486a31ead202679482b71e9e3d5caf8876d104e3c1c42f871d15d10bbe35d8f69090612145a386a31eae1aec7b4848f0b7a1df416485672d3a3d3c0b595f10b4e209442481ad035210b417788090bf6140c5b34b47856e1aec2508675168e3d3c7ab843d0f3258ea5a3c4850d76067c2de866304e23d3c0b585a7168e537c5e48381086a5f647a24b639e723d445b184a326023ca47a982b704ee3d5c68594a096c73ca47a982771e9e1774a5695f096c3058c4e84b3d8a6e264a585cb3d005e3d44364824d236a015c02180fb2d8d068618781a0932b14dc4ca42618b662d620d0d7b70d8600bc247828d07aa18e44f894030f0606849c782bd04c24d043478b0a8adb04e42b64b3d8212067c33a8f510d92093402b9405126f0e141ce96c6861f1b0c57742bb83aa0a1c69c830f057a0aec49b430f83aa0a1c18746a782c6078c353807e937f02f48c94109829242f459e8149137e2d849638b631f7658b47d7810913022dbc7ed4b63a58e2d8c7614b6f8d7611aa5b1d62d005a2d8c5b7941522a12dbe88b978913012d8e751962d09264dfc9b390e1203643f44cb906296c32cf40a489bf1d862d5e36495cb049a253c25d49bf9e9a052659e8149137d0d1e2d984e7068e2d62463c8c70d461a8486c48c79d320adc74d8e9101aa10dc463865896ab398c26b894293031a844c049bf9e3226fc7cf44dd89ba139a583c4e716b21c4c6268b36937f3a4c82091fb2c26416458384bb0b3a16f480490bf137e431a583c6c50d76430c85f8b3b218d25ee01388e092873a3474c89811d1d22d615288b52ae111163649567005a09348da80570397010c02097810709052659e81cb092e4e040a485bf2c5a4d9caaf95a325ce2ccc25d800b27265e4c36286bb0e2649eca4e812907ea2d520e5cb3d0b7e3bb45798b3d1c7216fc25d8049097a) (ReplayFast.packedGroup 6 0x16acb2d40afa3da038406640598292001c02c80af030a42f4850827f09220ef485f84d1124642b485b86b109b90ef60038e93015e09fc35d824d2ae60ef213fc1850292001c13f43bd800e052402c80af0d9212ec2e2824d00ae2f7cbb382db03f206148508023217a128433a90bf077a00bca3a91b5089600e418b83190562109c210827102561034bbb43bda80a0e142bc97810fde1ff406c831706320964138828902aa5fcc1de9006863b128402e862f063901660038149015e061413f90bd0d761244251950f0b3a13442b8805884ff428485e8bf12185073624884a307aa18e42b18539249106160038f18815f001c860405987f64162003c14900b206140e6827f082a001c26880af1d42591440c91db27a63b12057c00709a2009421882752c8a26044098819103e476c8e38039272e138450e93d32c8a204c40f91c7000a205c4179159052e40dc057913c88631b542688025086214742cf857108be1aecbb390fb20c223f44ad90e888bf362c87b8d87136d10c62688025056e36646ca8d971b36442c4db86a30b56441c4ab85710d762572003d0f10daa453401186751356001c8aa4415839a3ca471c82ef0daa105426889811e9e147436a82b7198a331c7a98f570d761a8c3cc845f1e0e171c7a287632ca210c42a4445f8996256477a8039272d09fe0a48059030a07e40e68f39222e1b5489090df22321f1c8898dab2f3e447435d827f0b8e41b213fc5ab09c90736763911b1ea2453c87a96451026207c8e38039272e266c8ab418580b205242dc84a304fe06140e684ed004a544422f44ed85de134471989812a2239020e6c2b7094616e425a81c51466141c28a8a3113ba03dc270418584fe01640a481f9030a38d47578e9d09a2128c2dc951124b23ad20c2c4a30b721b5425a91212542445c26885ab2cb600bc07b8443030a11e420f81cc895f06c458c427f84fe3d4487a80231bc237744db915f08a3124496842a394620714968427f80b2446a125c4af090d044635f9358821f3abc7698c95192226da02cc1490222043c364845100b2009411984d12ede12ecbb3859d049609fc24896d31d9a3b1475084850f8e147475c82a314fe19bc2ea875d2bc211c213fc2331db63ba475387c704fe1fc474384e5ad7652f4aa8424ba78259fc092824a80b3043c11991511d8643c49e097bf00b240d489d80eb0fc9114608781e18d924d42087c4a100ba043c261914f16861b0c24890f52ede12ec2ce8ec71bc6455c8b181e10a3a1f1c3cc9591227e160415188951161043e250805d0986453c08786c3092212ec2ce903922ae14744cc97f2821f453cbb790f5046645ec82791850a3a167c3e3810f2282114484944c38b6a2d0a1ddd2892f2909fe26983bb0a3a5fcc141827f1dd24504228810f1d0d0eee76d8edf05061a7c2094111822238e49e08f50822338e40888f51024b0a34b3f411182920bbc0888e3f0d925a7cbb793511c82167477b84a100ba18bc71e8e450a3a5be2088cef709c2044436486d5049a4d4425d976700b22f7c4a781b9024a2c2a088c46915862972040c81f234602043e68110863b225ca66417f8c720a34b5394472775052618e817f09ca0eec2a281492142130c85682eb1026207c55d8161255a103441e90be8987130c85644e58cea11741dd8e9288bb1b2401791b5049a010c49b8056877715140a4845d089216fc0a283bb0d7613b427f8c8b107a1dc42728ec489ff112475644ed9d3a31dc15b87711d562bbc35189571d3d0eee22483bb0046117e75684599d92323464489b6889316fc0a2848f005e03dc8fa86d500a25f3c59992b9176e2af20bfd0c1063a15140a4817f08923b1c2df8145005e03dcbe78b35066e55fc2df853109464a7c32d4449a1ea008c2248eb3194a32844db8ee0889316fc0a280f7038e058488d827524fa2aea1ddc025077505fe1c08ec70b7e0514a9c802f01ee183c2e097bb120a0dd4393817f08910cde46e873701950c7618e8e6b0a8a052422c831d066e00947508ead08be3b2413a84d72736175441e86391d8a0b24272c0071d99117eaf2881b1026235c40f84a121de15ec55d87970c422b5a22cc31d066e1174749431d866e15140a4845f063a40242df84bb0d76009422c902504ea019c68c8d1d132240ea22cd015203e344468689b6863b15140a4833708be123c18e90a108b21aec7b490ad046a135c26e939b0efa26a226ed0bf000e431a22cc459098726c4861445992fe42d218ec48f0b7e1b5425a8b3309761a7435d84c309ba008425083b9055e116427282b700ca286440d8813063a0cbc42f88d7103e4504342803a89cb4484889855d2239130e2df84bb0d762ccc24784b50daa008426184dd82965e4c9c987872f8a3134500850113f1130e5b280651036166487b90fb302243a222fc3370cea106e12686c9083511762df969e8837015c25d89370b7e50121ddce9d1d4e31e463a89b6870316fc586434f95063a9a19bc54502920cdc87a90c10b7e123c88d8275069e37846ee903900ce135c4c8939b0e82457a1a7c275069e4b4425d91570d7e001c8b1434f855e11a460a8a20866f0d3c19b871d0a8a05245a190c0866f0d3c87a8381218204cc24a85370b7e1b0cbc988b90f060cdc27243818a8a05241c08675026614dc2df848f2f2622e438984e50986)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc17f43f39e1216dc78843819852451215dc07705de151427084d109420174798862f295e3cb42db8f350d3e1d7c61892692ed102068d1960f01010a7e7a8961d1d8d092ea958e36843f128c1fd41f389a2171c87a41cb847e00dc14381d5259a0aecaf68d3912490616021838501a351d45ef802f01a20af4b388317290618244e588de82935fbca7a40d187e651d201dc6c9236a072cb7e4007830a07cc0cf807700c2001c01d81490cea02ec0c280d1043e167c0cf807700c2151427084d103e6001c01d81492fe219d49d6940714b60cec53285c30f3239da10fc19f00ee061403080d10a8a138426881f3000e00ec0a48675241e19f49d6940714ca297c33c8a610d760cec76c4201abaa4f4a0f9c03b033e01dc0c28061000e03442a2814903d25acc2688ed9004a1b0c24883d513e217543ae847111525aa205dc037092218e414993ad241e07543cd84210ed2179c2f585ef0bf60b64966820106e20dcc1af821f0c3a07cc474809d017619ac38c824b2b2d06160c2803b23fe061471c807700760a7c33a833b852615ea0c2c03b033e01dc0c28313b076124431c829908c611ac03996a704da1aec0978c512682500c390429f81a2151401d831323ee5acc71f81e9853e1b0c11f86c103d2196a189c03b0d86067c03b846b0309034606883131d8503462df8381033e01dc0848061000e00ec33a80d1028a00dc31c8293275a483c0ea945d08424b3496d82d90e3e0cec1b88373043e4e4c05d857481a3067c03b810900c2001c01d80d10d7617ac42040d18b7e0e04189819f00ee042403080070076052433a80d087030c4c03b819f02120184003803b2d660e0232dc6c309224eb41ea896312a90e061c08ed0862701dc0cf810900c2001c01d86750626198c33a803b033e01dc0848061000e0c4c018865b02090c4e14f86c3047e07a4b0193bf0625034631c8293275a483c0ea945d08420b641b8835f309e03442f7873d26c5198e31c8293275a483c0ea945d08421a449a3465b855215ee31c9543275a483c0ea945d08420b641b9894a820b18e414993ad241e0754a2e842112e100ee01d81051d9100ee03b819f0076018408484d10942017431794af0af513fe234854509fd15ee0a48ec5020b01dc0cf803b00c20424b168493029200b4b0d937f178204148a091590522115687b903b150241fa082c4d10942017431794af227a267c310403b80763b2401d819f00ee001c0a481050a8a134422a91590b3e5fc42b8897888ab00ec7a94105820a00ec0cf8077000e19d4084802508aa447415b915f0daa459c8d692ed135637946f386a312ae16943b6938322825c3c83f445582924562082c03b033e01dc00386750cb62d0c7a9403b82920174317803b020a15ec22a80250c165a6440995e51d59182e01286631d61115601d81050af6134431781490942017471e851d0b3e21aca7988d70eba1d7c3b28e451c6e38fc71a85c30d8a115440290ee8af7067c03b8109004a182c2bd8eac8c1701dc0cf8109004a05243058663993a32644db460b82923ac22bdd5e51036204c46b857a820b00ec317819f00ee001c02e82330212134408286c904825dac331859f13fa1d943054663807605245444105846638fc01dc62f033e01dc00381490942017401886630d5a151426886850daa091cb7e91ad25da44cc07b8d4700725d8c2708c130b3a1ac428e969913fa21ac08288590ebe235c4148f57224237bc6f9803a8d633d3c0128ad322311a163428f508d5b198c0cf8077000e00c40a484a10cea042401286ad0daa091c8d692ed226600e40219763070a1a740248ad3224244642d28abf0d62445c6d5906d2e1e4e0a358c62f113e5dec88946ad80ee067c08486630d0b105488d4663833e01dc003867504663d4432dc23f00621b548da91b70d924bb402197630709132e2cf84ca8c43128402e862f0eca268a2b1c39f18110d5e31c829908c60d5a0a4d367029113fe3c8862084ff61ac3b294ba8293052425185b904fe544476344598c72158c56a84fe854718bcb81427f833e01dc13f82a30292009422c42a3833e01dc13f85b902920a8cb4f8eac8bcb1ab42f29254829301dc0cf93670291188662588f2868f128c1a3457b894215ea307d6010f090736c1081cc82ff60840bf45e3806e2cb2096d83f0259171e14089ce8b8300c439f41bbb07206ea1dcc3b9127d15261b4891a8a2710dc35a444b8b52112a19bd1e9066d13fe149876689db0b6c5bf44e589161d8211dd8350475137625294d885870d7c16144c3894a1af222fc5e314fd112e35195e287f30cac1fc43bd89422542151ceb3046616d4770414984fe01640188149056e16e425182a3048e1b5497684b522665d8c0e28a390a2628ca151c2db09460adc33a84150896151426882a309c248341de915e889710548a7883d22bd10560128ddd1bc226da1dec49103aa0ef20a4c0590cea105422585450291112e33a84a314224b9c88b441584fe130c88d427f80b209fc20a8e38886318bc26884a100ba148c04a810510d220cc4518968882b0adc1778545006216e42518f51048e1b54b7e913325da12d4bb180f7038a3bdc2708bc50a262f1a1ded20f0526158c3b4960b0ecd09fe13f8e3f03c238d213fc2ef0a8a016433a8f510293091c2dc8a110daa015c89084d101ee) (ReplayFast.packedGroup 6 0x50320f5d49327e6206442481ea84970904bbc95c483d7135ca38816b1cdd07460b588191092589a031c1cd0076008c0c2829f1d8e0a1c01b82412eda5acc96d939d11fe175475c8ec9065a123c317828500c6019c40d85990cae1d745d185bd1d9907360e68007030a00ec0118ec303d60904a498817105e074426893f30baa4e441ea832d1ce625cc00141d1848200dc9ce85eb1d9107363178007030a0a7c01d802300c20a1c0e681d1006e0404270815704a2309c1258e6083a300ec0c28023053e07447688e810482524c0b1939d10321754424947127e50746011803b030a0a7c6138e8509a20904bbe93f2839b008c143862f00ee001c0c2829f007612840e6810104a20744a498d3b10260ac440f807d061e39aa128c4e11da239b436480ed09ae09449f941d189c20404030815f03a20a14734824b89a25e1a0e8ca8f0a1e2b8a0e6c03703423b1c120939d0baa3ae414280671036166432b87651d85068614483ab2a5604dc24594db04da00340d041cb814207d20d0c289013654ac88683af026e0eac245853f057a048cb4b826d06ea53820bfc6cb25a900ee011829f000e19d40d081cb0a8a16b416d80b5007600c411f828725b6587c0ea85fb22be18e436193ad10a60c64a8d83d907160cd434787f71bb605fc4f284f12f06142a0e5c1a1000e19d416d80b5039a00eeb3d81cb00750736018823f050e4b6c8a7915f0d864eb451b83d90631068600386750c8a0b6c05a823f00620a1cb0f81cb00761b920c9c4d127e502a6142977a80c70a1443e9810804706840c2829f000e12840c980a91d8616b40f586c9039a008c03188131032207c8d191db23e60f1c01180631032476c0f586c91d0e1344b5d931f03a23b6c28d80a50fe22d2cb508ee8839b31ec75381cd09a24fc475241eb9dc20f5426889b283a3008c031881923b621242d68e7312e6134c49e83c3035e15448a0832d085a1d7414498068153061414f8061000e128433a80a90b5a07440118063103221240f586c9049a015c5ef95732ece03ac06881a9035e13840b0842d2fce0c640ab828d26c227da0f5c02300c620648ed85ad03d6092c17f83c7892227c43ae8cf285ff5aec8bd424b804616b4251915f092227c41f7849107aa199c4f841eb8d86457a0e8c5ad00c243d4364824d2ece015c5ef957301d60344012845d02c624e497f40a9830a0a7c03080070cea43c48a786c9049a015c5ef957309765d9c06882ff01d6008c2508e011c0a411403180a91026207c12541938342061414f819308361b240e88bf10b5a1344a4993f127e6206475291db29865fdc2a88eab1d3e193c32585b705122e7a0e8c1a103260614317829f094201747518c951922008ca8582831036204c40b88190b32213444688490bba5b44a6688690a1e195c73684cf09aa141c28d874515ea0fcc740852f2a56227475d81d1035e0f1c0f5441b830a068487a8bf11da1064e3178645030a0a7c0308007094219d420d8c2703261b2412685f92ece015c5ef80eb01a22fc422e40d18d9212ec12682db016a034222ec5ad00c213840128063103221240d481612fce055c7fa842189ae27da0c9c185053e19d425080070326106e16d80b50c8a0184878950b1026206440f8849229e1b2412685f909765d9c02b8bdf0b3a03ac57a824b01a351d406887028497018412597e702c206dcb35807e849713840308157049627da1a7c09126050c3e002948683430d3c18781a087e70a7c0b58185094218bca8582830bba206c40983f327350c3e33a83dd030a0a7c20d8a37107a0c3c7668ec50d063ae220dc67507ba1b240c2829f09423b247b4862f2a160a0c2ee8ec51036204c9cd85a702d60fce2cc881f114213d403f86530cf6160a0d0c3f307aa17540c2800700ee3b1c0d093f309ae40e21f9c34f07e606121fdd40500ad0fce8af846918960a0c9cd90410a1e13d44f38d4714d10d3e33a834e87bb117420d434fa1ea0d3c22e8ea0869f106c75040a98942204c40f807b1032212440b882f2346008c0b1809529ce4f6c03f81a72fb62e74054803d0a5a0ae41bd880c863b474406442a18fc60d3a14fc18500c201dc02c8007053e124431c93ed21810a7e0c2806100ee016414f82db03f2001c74981cb847e072c3a6429f830a018403b8059000e19d4749803b2181092e26b8ffa830b06148fb8e39030a47dc125967b1ea1092e1258185047e0b6c0fc829f03971b24ab981ca853f092c3a68184849706148fb80070cea3d4401dc23f006200ea0c2c0070cea0a7c3648185088a092c26883dd0b5a0a84a5a801f0d9d0a867508ec90b5a13442a284a10c5e533418e81491122223c28e859923b60aecbfb83f3054255c409d8ec5219e3a2a1f9d5612f150f7633a8007088a3a4a15dc5dd2f29092e00381850cea0a7c2228077004e3b0a0c2c29f0576061403b805905de16b42688e33049639040158c6109a207341ea8e3d0baa4f4c45484708497128431794cd063a0524447851b1c5e476cbfb824a830b01dc17785450d920b6c0fc80070cea093401784bb2ae6061402942bb853e38e4364824d0976015c15d82ffada60a3426142bb849a015c36484bb00ee0bbc26880590b5a0aec7a9824d17be015c36497670976128431785dd299a0c740a48891111e14742cc91db2f2a5fdc1c083f307ba)) (q (ReplayFast.packedGroup 6 0x207c45786550cb246c48e382a321de175c01e879d117e1802073c063056e008c003867500ee043c07384e1206a061607684d707dd039e087807b00c61a8415b84a109260614b0d95cb04e204d40a680e7052207fa073c9d101ce058c21a907483ff418c58790ea830b1a8415b818513a22aec7518827148e217c562418582c2058c0b58e8129ee3b3a087c07b00c618bc15b8023000e128433a80770b5a134443081491302043c0c295e9258e07dc80b4185892606143a481f781da0fca0c2ce6516a60fca087c861021e586cae58135029a0a4482f410f8926043c523929d1cf9043e3758e7880f7018c350862f056e128403b807b0a8a0bbc01292fd118a09f40fb876f250a0a2440d85db054643bc42f95f90e8618c445e407b80c619d403b810f00f6138403182b70046001c33a807709a206140ff825114620c3cb7e8f5084a3018c0ff84d113023ca20ffc0630d4218bc250802504fa0a2420d975d1a3226da0c2c4d10b5a01ec2708063000e04041888a5b13c216dc0768e77268638b203dc0630cea01dc03d810f85de00944d5407b80f6018c31784a10b5a134443081491302043c0c281ff04a24b341238f0a84a35d4446241ff9e0234b46988250830b3c1469a8d3704a1043e031810f09a2260403d818503fe250428d853d077a204ca498f4e83ff5eac7968d991b2a09420c2c06309a2260443081851e8a009442b8ad2830b36047938d8504a1043e28e891680f7008c03b807b05de0094087407b8c5e018c25085ad09a2052403d8e2f18d631b4128407b80c60a1cbd5828709a226044e98e3305fe3a92031c023223a018c03080230cea01dc03d81850a8a0a2c0138afd00c601ec0c280230a8a018403b80272a2a0a2c73380ed03fe3ac42518db11cf6058c0f1882f108e4c0437d81a683ff135c0148342830b008c88b84a10b5a18bc03d80230162052403184e1000e0174a57818503fe586c13882a722260c7c88c41ff8b5a124c7588e7b0202399cc3080ed22262acc3b285b70f222ae20c2c05d0942008c058862f295e16b40a48007030a586c13883c70b8e0c7c87141858162138473d81011cce3a7407685dd152e04ec0c2407b80c6018403b81ff00f6134426a407b80c601ec15c95cb029a008c031961b04e2444c88b831f8c5e16b43b297f71156166432c865522421a7486742b980c601ec2518493006618bc01184a11d5e16b40a48e7b026a026c29e928d0252099612f848680f7018403b807b03ff15140ff407b804601ec268911680f7017425080230c5e01ecae5814d22264b1c01190df0b8e445a03dceb1295e3aba031c0632082008c03b80630a8a0bbc03d94931032212457c410da25a4f14815407b80f6008c88e407b8046018c1a78531091e128c243862f08b200bc03b854505de524c40d88130b32207c132807b099a0dfca3f889f0eba03be237865680f71284a498813103e01ec40c88490c5e017443491a31036235c01193f30bb6175c7b4869d2eba41b40b194e70a5614b403f8005007a0ae4086831f10fe1b5c439886d074603bc21981a684cb128462d8139013609944da801c869f001c011806300ee15141778459005e123c317846b069e2634261d11910de41b2235d4931032212440d85990bba0a0c92c8657099a141c28794710eba350457a816b20e10d3e6d4807721c621bc0e6905c80c7008c003807709861384058846b05de3bcc7a085ad005203b41ec84311e7a3c0c1a78f2500c634ec33a82b107e5018e0af91131632018cbd4434f804600a403b82ef08623c0c1ec8f3d0a7a18bc07685ad0bba5b440c2888f10622124988834f035111ae01191170046130c05885ad08d6133c88e44c38046130c79c44f380463ce2261c4c309ab008c88b44c388b2008c2d684d129264fcc2b8881923b6130c88e85ad09a2152c28d855129865fdc3259121222616dc26a8c4b128241ca26ac6c5164e04dc83644cfa92620648ed857127e6530cbfb9121222616dc01d84bd1896579c83944c389a211ae9f8802322311166011800700ee38d475a8c81004a116475784cf1cf611ac73384d70686130a267c0231d6a1164757886f09874104758446b90f204e40cc889f055e27b222cc02309a2524c9f88eb31032182c229d1db298600ec890441b80424a044098817103e20bc1a8c351238d0fce2a284d309c20fbe518830f13c10f6626980ed296200060008342878f57a4889438b85163aba1a1c0ed2da90c66076922f2e190c46250805d062239047168e3d0c5e134ca57431180ee0bfc56b8eda83a3437c88e911903a2542a187d40505b20db41ae810282df0adc13c816f00ce00e456342ff8b5a05acaf893f105fe209442484f285ff12840b586812be105be21a827902de019c40d881910be21243e9429f852a4a32146ced32b9604d40a69087145e4502144d27911a50a1e4308e371906321c128c27d1322019a125c16329ea52a455d4123813604dc1d594db06860dd41b7812283ff125c6d980268177124431c829301760754a2e84a32c1611620f5c4a315a9073643c92ad18b6026c09c83b1167207fa0ccc1d518b604e48f087e6830b444c0cc8765065e28ec32b40638b6e1e4201dc6c52d41008e0c2829f0076073403180230cea3b1c14382410d923da40f585d52b8a4e4412585950b7a0c442298781075a) (q (ReplayFast.packedGroup 6 0xe2c56f802680f7008c01e807b00c6020405884d7107a3fdc43790288103018c31c807b00ea00f401184a129264fcc40988190baa207c8d188490546073408687230592444c143912080f7008c01e80632926206442484910c7207ac57c4075807a018c01180070cea01dc2d684d100ea0adc125807b01020a64b0d81f71cc10206031807b093201d415b803d0046128433a80770c72183c14c81eb2c36039c89e82651cdd01ee268803d0a8a1384003807b02ae27da03dc06300ee001c011803d00ea0adc2d684d10922151427084a10cea18e430781eb02be2c6457b80e70b8a0c3c89e8a97086a146458887fd163d01d62d6803d00c6008c03a829900f6586c733892f1cf501ee03180750532126431c8023007a151427084d10b5a001c0f5961b0202399c01480ed0d9e2acc35f85c480eb13442d68063004601d40c28289010101d60318639004600f42a284e109a2001c33a80770c1e057c24881eb00ea2bdc1878a9701da3bcc9f8902880eb1514003803d0046018c03b86750c1e13440af84e10b5a2c6431c849103d6171435f8b1d0942017433b94af00f63cf201ec063007a00cca0a403d80ea01dc01e82ef0606018c12882a720f208bc57742a784a201d403b803d05de0c0c03180230cea02ec15385a702d657c44108825102a2124b2292f920bd0a9e181907b107a41e2128c063004619d403b821b00c618e403b803d05de01d40118675092202ec0f582512be20a36ae0882084a30ee40338813103e2aec0b092ad229900f612880750b5a13441258f0700c600f4011867500ee086e09b8639052e0eac3ff821b0e5d094601e80750b5a1344125806329262fd49f9881310321d742ea881f23b62aec98f81610a365af4128403d807a01d42d684d104963c1c2d684d10496018c5fa93f30eba1754128c4910c7219a4117c6bb20f900f60528075013600f411789c71e8908be03184910c7207ac7a7403d89a20adc031802529264fc440d881310324fcc42f881f23b6471c55d931f007a058428d812b073e08bc89e8491043d08be21a8279107e08bc178407580ee094417780750046018ca4988132346207c250828d0547128c2488639107a41bc243816329ce146cb07428d8046130a143d49310322124341897b2f2d0736837886f224501d603b802300c619d405d825100ea008c0178da9000e01dc0e6911681031284040425189a216b4031802309420944143828901033c0c0b1852329ea228c14b8080851313442d680230ae241b2143c4d10b5a018c01184a100f63c0c0b1852312ea24ec79e81ad2ba61bea128c18509e6524c40c91db0fc24c7a0c2c06309a216b4011807b09e5039e0b596bb295201fa03dd1130922524c9f988190baa476c2a88b4b0eba448435f832080eb008c7564063804619d403b80e700c201d42a2828b004e36ec57e800700c601ec07380750a8a018403b80272a2a45046dd8973167636c4743407580f6018c15b8023000e19d403b807509c209440c2904484a301ec03a936109c2039c03182b70046001c33a80770b5a092c1288d13030a3ffa132c4350b5a00a4b378845108620b440f835084a316b403d807526c2138403182b70046001c33a8077228210d44e3818514b6292411c904a80eb039c03d8063051a01d403185ad09a2092c073807b20fe04d4ae5407581ce01ec03185ad09a2092c7438d1301ce00cc03d80630b5a13441258e87026a124c03a9141138e3b6c087c53d09460994a4040e780f6018c03b80e70a8a0bbc087816f2075043e031807701ce1514177807b021e0944181907e84a34ab40b08abb1042205403389d31379043e031807701ce1514177830300f641fc956809b02c22aec410881500ce2c4c4de40e780f6018c03b810f01ce0bbc822816fa926521c409800530ed039e03d810f26c2138403182b70046001c33a80770b5a092c073828704a205bc0c28efa82df00c42d6807b00c6106c9f9816f209e1754a429140850f01ec0318fff08363c32128c0070046018c08784e100f64d8412885ad04960adc33a8077076e16b40c283ab1df63494691901f148a2fd49f982750e8e0e94ae687010bb221d428f86d684a3057c15784ed15c5039e087807b00c60adc01180070cea01dc4b983f301cd043e087806300ee0bbc01286751355043e05280e7005e01ec03185ad09a2092c08782511e1a4fcc0b7886284a3043c05280e700f6001c03b809b04a2450419f8941026e5c041d78cff2a6614f429f958729b65e0c36e86f701e61c4c1bb83a92d2e28ac20142518b5a00bc03d806302de3d4a11cc5b708c9043e03185ad09a2092c03d907f00f60294073810f228213442d68063056e001c03b813729b6026c017952b075614f429f80c92d2e03cc515819b06de109c5198a310ef6171411c972e821f13442d6802f00f6018c15b80230cea01dc1db8435138e0abc2769611021e60940b78cd71ec63c340ffc09b031a0b641b8864c821f2dac56d8b6d16d202fc3048a9f0a322dc2073c07b00c63904769830305fe524c2688e871db63b8440c853d0076476c3f88b4b1dd101ee011867500ee01ec03080e70a8a0a2c01395151b760d2c031807b00ee039c2a2810f00c2009c6dd9515092e0adc2508e690d4e36b473e410f8d4218bc15b84a1086a09ec99994df10b621640b5816924d6) (ReplayFast.packedGroup 6 0x17fc23f822309521e845a880dc849b3d341ec8f4e82d303b403a80271ea24a04a438a6d102620640028095103e21248ed91572b7a05a48c2823f847e239a0b4c16922c608fe23f80798d6616dc3d088e500f20a720b4c5ff02d1088e7ab843d0ebe372a06ec4a90d6616dc3d088e515660a742e980dd25c101d611f805900ea40dc77a886f1ff101d601484d706863d3ca43809520f5009e03a81d100ea088c03a80271e7101d603a824d000e3b2c003844522c101d61268075004e001c72180d11ed5093603a84a50d6e5b3a11fc48f0e0901d603a81d1004e01d479c82238dea446a03ac027044601d4b0e8f4c8447009c03a961d004e088c117c0071ea9088e01381f9044601d40318f508447088c01380750d6e12ec2e286b7097612947a8824d0582443c18b879f23e1088e0138f530ae6138426885ad0446057c58c85b702de1e445904223804e01d435b84bb0b6e3d5c77a84d10052530c453882f111a5b449d485d51e520a6c993407580ea38ec86e81a9800e3b5203ace39000e43742688ee723ee559c754810109c239d403d8b09168e3b04744813b152d018e03a806282df1d943af8380804f009c88e8027000e05bc2478ec901a25ab48c1416f804e457c76486c9049a12ec02b859d01d64544a4984d1032620640d985d51092476c8ac862b035e154401d85cb22ce1f3c53040d1891e47041ee402782de034401381a910de446c2478007223216ccb57911e835305bc06881a9004e001c89b84a5091e18f483941a982de034401381a9044649d435791211ed201dc836911914da1a0c81289852225088e06881d1800e447a0d4c16f01a2009c03b8007223e1abc7b490df20da074492c89952049009e01394931032476ca519116804f06a40ef906d222e16b4a4984d10366009c40c9119204a476c29e8941044506a688b8bf121bd03460b7800701a2123cb5683dd22c103460b7800701a2058ca4988191092476ca3894a327e6454c35b84bb0b3a06a40758057047e093462540d182de07e406884a50d6e5ab423f822f04a2077c11f91af00ae453c0218041004e5c7c07d903884a343d45a09258845f1adcbb391b7049a2f7c02b80eb045e00c48d780750c465e241c78865065251ca117c24d0d6e018cbc4925908ba43c2068c00722c2009400380d1142246bc8ad80390611034636484bb0b3a093402b957317be5d9c068908917e241a2068c0eb049a1b2403080d12fce05840db9189017505be003822f292621bc40c91db294605bc75b8eaf1d663ac4125c6af1ed105be117886f000e05bc12586b71ed23b12125cedd10123b8a0b7c22f02c6524c40c884928e249648ed94a3147a05ba117c185045e39fc02cc4a500b108be1178eaf292613440d988191d66114c758422f830a54840fbcec3039b2fc47504185800e3b2a0b7c0071d6e001c76a8ee30b5a524c268881927e649648ed85d51d52009cbfb82411cea5b3476041699ffa421484584d311ce530c84b410d88e623d481e4105800e3b7205dd23100cd01ee0768e7480eb1adc11f84a5235a5bf48e08043008203ec23f971e80c71adc12691b72fae0b1ca3a4059891e18f201ec8190a0e143caac40278b5a03b494084d30786206442491db035e06a458094c30aa20dec2e781692449008e2a285ad02be06a41f396fe800f01dc33a80070046009c031810900c2016405d8075007a01ec01882eb1026207c8e380390c720a4c90781d528ba0c3c02a40bb804e01dc031810900c201640118675017601d6013807700c60424003803d05d6430c6b08d5d1321018e03a807b2d7e018a073d3ad241e07541f1810480f7009c0038e9280c701d403d8c17000e009c03a807b2bd2430c0318007004e02068509009161242da03dc07500c615140138023000e128402e8e8f02023a64731862f09a601ec14884e1005252bc2188e9720b2344c74888c701aa16dc5518515172101ee00380271d32008c74786a100c62d5203ac02700ee01640318023000e19d40ea80750c720a4c9078c5128ba609418782d906e60d7c03d80770cea001c011802700c6016403a920f061e02042a2829309c238c47318235304d020690781d5052618e462882d906be0dccc12945d1d1e01ee01893cc80eb001c01390c3000e018c013807700b200f403a808100f63c6401884152eaa2312040c4d1004e001c86186a1138a0bac78c407ba00e3c5c6ac8d55138501d67188c7118e63a644e08e6280c7018c019941500c600f4013800709a201d4ae595e9026a4b1c82c852300f62604310909e80f7009c00390c280eb13440318493007a009c01180071d321a844a192bf148e04d474883070c41018e013807700b2008c33a80bb004e01dc02c803d000e128402e806320b2148c03a8f1f1c62591c78b92cd048e3c7203ac027000e1284c3a862f2185018e0ea803711d200e478c823524fa471a01ec007004e008c85640278102039c03d82b700ea00f403184a10532009cb0d8e6d0d4e3a02013c08101ce018403a806300ee0a2c2c480268103039c030808100c6126403d8075007a18e414c81eb2c363b3c4cb8e6c81cf01ec03a803d00ee0bbc181816f1ff201ec03a807705de05bc01e80630c7212440f5828d2be240da040c07500ee0bbc0318027027a0aaa03dc07500ee01ec1778063053218e4011961b1d5e)))) (q (q (ReplayFast.packedGroup 6 0x32401380e50d8e00e401380c90032082c03a80e50d8e0b6c0c6829f09da4bd214fc02f03aa1a3c14f8a530e4a17042be8906853f14042868a4b24a62922072c48f08fa1acc3d085b727ca11e491680e52779082e00c80c9004e0b6c105829d91ce1192105c29d00320324013829f0d8e082a14fc6b30b6e020a14ec70500310a4e526828d8b6216b476b420b8bfe00e60ad89f48033006401c820b1d8909363b284d11399082e00c80391d9205ac2d380190072032403a802700ee3ae44b389831d86084473f40198032009c16d80c9055e13b412691590192009c03b829d051a01640ca820a849b009c16d80c9055e13b41268293227a10d47a780671036206443d8849229a16b43b2829f12d64be41e9851b02c26022149c5a702d60adc128829322750ade7a689671e89093601382db01920abc27684a500ee123c02c8195041644f421a8f4f00ce206442491570d5e4c04b5784650b3a2e1c1ac86a52121082e16d85a702d62cfc2de86c7125900660648075094a082c00c4039892601d4ae5814f0499006606480392282009c00c8edb130e390200cc0c9004e00641469159053b103c1288f52851b450414e89bd1e99006603a803703aa243431f80270192450421a84a505b601dc24780590c0e0654480828d0d5e5abc98080190abe155c232982e851b424c074828d1ec50a768b58f5d0b4e05ac149d2f9245e019a01cc0750192129401c820b892606ce14881d5257e181c09a837c81d3058c4c440398192009c01c828901d2082c03381b304ce44f2105ce3d12ce38da074c027019200e41448075006e12940ea820b053a123c30380e90aae4c3c149428985b6227c13d8e36841701644748e3b12623b3a01cc075006e03240138077051215142d6840f05720adc0ea89350d1e00e4ae482c900ce206c40c81b310f6476c89e820b086a1d9428d980907a50b2626894ab1e9d0ade14482b90a8a01d403b82b68573009c16482b905250ade0ea80370d1e5724905847d04990a9e03381b322790a2614480c900ea009c20782a7053a3d3403381d5102624d440f803928c64532153c4a5091e016414996af0aae181a149c0270192103c7a88067102641f492f9156851301d401b80c9004e01dc15394db307a0a4c2078288854f01d401b80c9004e01dc20782a7053a026c9af914f0d5e091cab981d5126a1a3cae4938307625a5a153c05905260a2200cc6030c0e14cc29a957713421bdc168958b0e6617b400c429f85b610d43b28ae115da0b8457340c980ea032414dc14d00660a7a064c29b019201d415b82a72f5616b41608e7e854f032415b829b054e25dc76d42a781920adc14d802704fa019c0d982a71d060b1e2d682c0854f0adc064802704fa019c0d9829b00ea0a9c76c42b79c720a6e0648027056e0a6c16382b98d5e16b42528bf509a2064ca4982c10eba4fc483f864b103641ec13e934310be0ae484142c78b5a0b0483e429b80ea5eac03a80c9056e01dc16386af005e0a6a163d7ab09a24fc48ab42b78192009c16382c91ea63c1c0b194a3056e228c7ab881f2346239cbd6847f000a01e2164cf07294610247a742c780ea5eac7a886af00ea01dc01780c905371514252813707560a6cb4b42c189a215c215cc8e70f4216dc96742b7aff60a8e4528902849b129412684b4819303241518ec2854f1abcbb3952a854701d40a8805901d3123c71c91c11d0a328c4378b391db1032606491511ea60164151824b01d241fa151c059091e129438b828da12603a643791588193009c03a828d01923d3483c81631baa4bf440c88491bb203a4878947124b10a767a6914d10de41e2064c28d00ea5eac09b809b2a6601dca6d802f094a453c357829d2d2e5af41d4848b2aee03249c180f3126a47641bb429d80ee00bc14dc137013618fca9583c906390a36252848f051a1c5c149c48f0b3a5abc2d39156851b01d402c8151091e1294013828d04fa1c5c03a802f00ee065414d8ae91e0e2b2428193f91e9d0a3603a805902a2123c2528717051301d401784a5004e01dc0ca829b05121abc980829300ee0654783828d02d641ea14dc4eb1a8e5f3a149c16315922b3428186a527f24572146cac90a0602ea144c077032a01d4a1d8acb159216f419b8501159d0a1e50d8a1f05c2289a133c76517e9099642788a506b109460d98066849b171435991a88447123c273938d04c10376b5785530c0d01d606e822300e908feaf4815884471bd481c40dd89ae088c08080dd09c203b44f0422381ba01d401384e10052135cae583432c3603b44f0849305b6088c4739653149257a43634223ab9657a416d913d086a26fc5244169886a5b9a06ec0dd0dea01d206ec075092e1c1426b80290686455a03ac02700ea037477a82232076138411f90352f1216b45fa934303261abc3258169207d08fe81a84d127e240da111c4e1209e410c2d68bf509a24d0c0c993f120a6192c82486b302d316dc60f40dd80ea138407684d701ba04044f040dd89ae03b403a802702d20374940948727e629b440988171032001404a85d5103e20bc42491db000656f41968223049a08fc8b3424da4b2093423f807926da43ea126c8e70bfe420a111d159229a41ec92c85ad2fee43cc3a78aea81bb05a426b80ed00ea1384013824d1e9a33147a98cc70d5e16b41338f070a7a) (ReplayFast.packedGroup 6 0x4c048a540ff800e26f403388191092123c0f5862d094603fc21a966f004a4144980905702d31a9405440ff8a7a16cc24781eb206603b405d8aa702c2097c0958091290d02fe66c80bf02722ce205fcf4b086a128c77e80ed017e16c416440bf9ede3d2c13d85b309460b6c5538a9b155e0ae4b29406980020064013800700d202fc4de80ff02d245d4128917e82d3001c0418067103221248ed92f902d645b426897f681ff001c1539148817f3dbc0b68f5e80d30134000807700d200bc04d8139255a23ac59e80c714ee038ca18848d00a901a600c80070526000400c8027000e01a44de81f500ce03b440c9033209a212449940698002006401380071dfa3d2c7b280ed086a2eb4b37404d80020064013800701d601342d6806903fa02fc7b79141137a03fc03340bf8ae6026c2d680eb02d226f40339343017620640b08849254a06bc05f84350702134452d41698b5a3d2c268816883fb000400c8027000e07f40b68f6e83fb16b40008027137a019c1288819227a212421a81ae82db3d2c4b38f6480d316b42a280010032009c16d894502be01a44fd89f50b6e1b1a034c545000e01a41ec913d00ea45fa026c0eb0002006401382db000e01dc0b6802f013603cc07d82b71c123d7c705804d229210d40338819109206bc0d3808302c207fc67b83b106ee076410b81fd03c90ade09c88eb02df536c59c416d80020064003816d02be05bc823429fa30e4c048c142938b4e456a0fac0070176019c0b58819209a44f442486fc82db000400c8027000e05b482085a705b6251489e917f086a09ec50d82af03aa00c46a3862314960e7427e8a5282db41040008019004e001c03b8689002e05ac826913d1eca45fc21a966f245e05b200bc2db141a16f436389128003000414d80168247001c7214017802e006400391530b5a006400b8123000e454c11782c12101066ea518f0e8247344c00081370136006401382db00ee066ca9583ab09165a5c0fa877b04de048c006943e83eb109c568837105b1066e00097ab00ee066cadb8001026e4744b1e419b8002005c00c819b2f5607d2146d17524b23d7a0fac4cd000e08bc8a981cba7e2456a0cdc0012f56000409b80170032001c03b808312fa146c117804b032613445fa95cd0c9e4592025c00722a5000600c8007207a005c0768153002e000402595e90201038600c819a80970064003804b2079027e27095b08097055c0b740019a26000400b8019004e001c025904720aa3bf42d6934304fa415c2db904709c2134492c89ad172101368ba827d1ebd012e00b80ed02a6000429e84a3002e0064013800701d6012c82390551dfa16b49a1827d0176415c0b083ab0b6e04ac07085928097009c00c8017000201dc16d830f013e05bc29e84e109ae04045248a3105be0b8c50e8a1507ce0134025931b1aa249fa04fc1b72fa2027c230416f89c21082000cd130032005c013800102dd066e003915b07b2454a0b7c06901da054e27084d713c1000600c8017004e01a416d8077061e03b426b8153000251b20a9c00709ae45fc7b292591a764422041c5a70b5a45b2034c007208e415477e904d04fa094200bc0172c5e005c0a9848f003201a4251853102dd01a6034801702a6572c0808007003201ec03b819501922762034cd13002f01dc00c801700d2410400380c9032a05444f5406990f2005e00c8027000e005c216806901060a7c82a408380d20064003819b01063dba0cdc007003201a40768017085a07d40134069802e006401382db033601a40cd813f0a6e123c0e54069962a01dc5159298802f00640138007002e3dbc82a80690107523c84c40698336020c21e9186802f00640038017051a01a481e410da6024142034c027087a006400380ed056e0b4413e92810042204c40b881f105e0a4c0b1810d00d2519403f8475099a0b9cb8242938946001c14942d18946006400382c99ee60ae69808f6a856f001c00c82b714da523c84742b7800e03b47878aa91ec90a3600b8019004e001c146829fa0023bf40b192fd10322124990428d802e0064013800701da07d60fa84a3051a4a0440c8849053b56f40d381630527426c9809094851b001c0768f0f0417058c0d38845105a078a0fac0c9034e21144218815131e3c3c92f8f648193058c0b5908e802f123c00c8027000e14dc09f8017019210f40cd8f7314da46040e5c4a30b662c1a0cdc48f09dd005e09f8537303201dc694929907564bbc00b809f014207d40cd84270ef6282c998877714ce1c6c20140c981da03220b7c5b304c21e041118b36819304fcc0c807713be363c081929925de072c53b4083827e27d203ac5ad01da134c0b440198032032401382db0416124c14e820b0526006406480750ae6009c04186c723f61e4452a828d149a1f043578a5102de1a948a087631da505be774816f1dad020e01984930d6616dc041814f12221742149c493094a12d400c80c9004e0b6c24988e708ca1b1c37a85ff2cb241f452981630a0228242c58a4a84170064064802705b6082c14f8293165e1192149c48f01ca1b1c14986c7091e167471c89bd00ce206442481af0a1e14642818a4914a6238c525429f841611fc23e80190192129403a802705b600bc14f8465017a1acc3d085b727ca4b8c5ed869501c2494c59292d901990a7e105848f0032)) (q (ReplayFast.packedGroup 6 0x164007841100d2000482c8d6921a242cc2ce8019881a14a41758019102501a624784a52d1601a4303407f80b2123c25280170d5e034412593012d5e009c2ce8077032a000482c90ad217e430c86382eb093e103429486a510262284303857f0aa613d45a2402780023c6200bc0012181003e78e8001802e001c76580012d7e01fc00b800f0002124425180270d765b4ca8895d31ed216740418007013e4224a6586390eb5027ea4988191092001c0b182c1035a44a421e91788107001c7878f431ebe3dcc0b182a30335009e00780170106001c01394931032476c84a94a322e1020e000883d00ff000400b800700fe5afc765407f802e003c11780070b92456a03dc491238101a629a84a509221aac31980690cd215546b4406997161eac272836b244d003e00b818500025afc0074027800e3daa007c017030a005c003800f004e128c117804b09a2072a013c0010922087c00780170002009c117800701065b4c01294931032212403484d100e901a6894893322d9009e013800f002e08bc00080172da6001c03b821b00d101d6100915a80d300948a4913d009b134410040278002005c0078491043e001c01390471dfa25dc8264027800e135c014834300d23d92007c01700ee14dc00783b7004e013404d8139255a00bc42884a3056e29dc8e88375033250ca034c021000e135c1a1915a801f14dc00b8001000e01dc0138485009a026c09c8c5b255a00bc42884a3132623ac53b91d109b60dd407180c7001e450c1f0978c809b001c251822f22b6001c536903c804f14dc24480008033127c355881f114201fc2c082b10f2e137200bd1ab0003001c01380190002005c034810d009a06a477385ad000e0994744404d804e0064000804d002e01a40868007009645942d6961b04e20994003824d266d01a6026849300ea00cc09a928d021e01ec0138069002e006400381a91dce001c4b38edc80eb01ec00c80071cea006403d80071dce01a40138019002e01ec00380751da901ee0138069086a005c026800100320b6c00395cb026a01ec270809f208e16b42688a5b0472292204fc0ed09c2135c0a98945149101ee00b8019000e01ec8ba905507b245fa03dc0170032009c003807b208e259c826407b802e0382034c001000e00648a14017809a005c034807b0066053c4888b3880f7009c00c8017017a000404f8435000e01ec0038e89041639d2034c0bd002e00640138069000e3a240748edc817b005c0268493000200640138007027a02f41308347017e01ec080809f086a2a543fa8f68817f04f4c0d8b38817b005c02680010032009c16d800700ee084403d810100d210d409e8a9508ca02f499d85bd13aa2bec54d8a992d0e13f454e4069800e005c00c80011d81005e82080270032000402696132b96053c086843505b6001c03b81950192282400b89450b4e2764076904c809b000400c802705b6013405f8069137a03fc0ad81a9013e16b4128843513f6041411c803881ff01a401380190002013404f89bd00ce20644249041004e10d405f804d0032001c06480ff035902fe0268019000e3b9c01380190002013405f8069013e10d400389bd00ce2064424812302aa16b476a415580ce2064424881b10f606b40b081551da9048e0038083035a05ac76e40bfa08201a401380190002013404f8435137a001c0338819109202fc07fc5a71db902fe0d681af02c24ab403d409f800e3b02034c04d0032048a026c0010032009c003804d00d2027c05f80ff22ea42642d68163137621141ac40ff804e001c00c8001009a01a404f89bd017e019c40c884902de001c1ac8267211102fe8a482c720ed027e0038f6f1ebe3c3c7a585ad04c901a602680010032009c0038069094608bc4de809f22ca10d425180bf0a2a019c40c8849103622cc21a84a3000e0d640d6909502c24c04b1b909b0f2e203a05fc06710322124003829c813f001c83b914102c64bf440c914b10924c04363931d228901a602680010032009c00380c900d226f404f84352616019a04fd07710de44f2034c0071e1e3d2c0748f64809b000400c802705b6001c0268069094614f405f809f005e026c07f89bd02da45d47128e23228216b403384351036206443d884908724be48c381610b6e33dc2c9839f031a0ecc1e983cd0eba0cb406684bf176e24d40ec81d504ba077488883c505d22d2405e9371289105b600380ff137a019c40d881910f62124086843502da05840d6816f8b5a454a0b6c09b005e14f4251800719ee0e7c3ac83d3079a1d941969179019a16dc2668593097e2edc49a81d5051a440a086c007228503fe7b78f5f1e9616b43b2827b19e610d445588ad10f6212c1e98b2b25f1027e07f89bd013e45d482a91410b5a25b204fc15f0ae6019c40d881910f62124086816d0b5a411c076809e82db10d437e92f9208e05840aac7652b7e2722086d149206616b49a180ed07022a6a07fcf6f1ebe3d2c03a8efc817f01a403b80bf027205ba05fc0270002001c00c804d00d202fc4de84a301fe4154076802100ca206442495bd053d03fe00380010032009c0268069017e26f424781eb0a7a03fc2d884a302aa043482b4155894605b421a8067103221242d980ed034e05842c9822300ce206442480ed034e0584b1b948701223da40aa84250fd2097c550416da28a) (q (ReplayFast.packedGroup 6 0x78ca4594a280ef02544d2883880eb09dc6e394c280c704ecae5405d9dca3acc9a18ed0809b2bfc386400784fa001a025c60503c9003e02c9058800f1a942094005a3fe0c4a000c00f000e3b2c031804b00ba00bc000804d000a124496884d100020014007800700ea4584afa915b1bd637b422184830b3e248c160914302f2420203ac00f000e43e2031c00100ba58b403c405d8096013405f805d004a0004002849109a24b44007800700e901760078007207a0004002849125a2044402e800f000e01e40e890f922d2456cc32891922850176002800f0002001c0929160809b012c00780071d9600040028545001e01dc0f4833a8097003c0039153000216fc002800f000e2bcc8b04005801e001c8b2804b000a003c000800700ba58b49638081009901760078001000e00b461b962d26ce42048a9903d0996456a026ced51cea3aa45848ec0809700140009381017d001604f807901c2012c3ae8005000e000400780631dce3b5475b84d125fa204c40c91db009a3b7490697b11d1100160038001001e018c0128de9033e5d6405e8e7501923b54658882b131e5fc413e85db0bae204c40b881900ba207c41791db0a2a153c05584730a3e148c29080050126518403e889d056a05c2025c00f000e45940038001001e01e404180e101ea0004003800f00f2038403f91610d3a1b549a8804a81c302fc0008079013e003c003808301fe0384082916481c316fc070410580f2001c000800f010616fc8b0904125ce12f436a911f207a456c24d92fd04fa512c4099081103e04cc4d7949c81ff5ef400040e1a3ea11243fa86cc813f003c003809f22c902f6003800f1dcd027e03c80bd0d3a027c0078001000e08cc070807f1d9603d68b080e9223e454c3d68bab21f103a607b96fc80ff0004119800f000e458436a911f22a65e2481e807f22d1039626b904681c30004119800f000e123cb8880bf22c24104224911f2102456c5ee903c8193003c0038eb6817f001c0078eca817b12ec04fc001013e16fc2dc85c300f2003c000800701061b34765804b800e00040078083009645942688025001e000400380bd299a43e48ad96fd2fe203dc81e409f8002170c2df8079013e003c003804b22ca003c003911f2f2245a205ec00f000e223c44991db103a579456c91208097003c025409f8002003c00380838466459203cc00f045d018e1198ee6801f46ac007800126ce01e40078493000223bc04f8063017a020c8a080012c5a02fc75a8ee91ce63b6c48c8ea6817f124c000937f2c5a11548ac406380f2003c000962d013e02fc040914100c64114880916b210e4d840148095065e1fe205fc00f0926000404f937f00b23b4a05ed0dd001d027e00784932382027c2a2800f0926000447780832c5a138403c84d109fd027e007849300c647048a74083801e0004040c49330e101e6963800e805700ac59196d080bb134cc0593b2804f1b7cbce400f801e009c764805d001e009c03c809f03ed01e600780271d8d017600780271c710136262899c804f1294000805d004e018c8af86d50d5e47040349767097611fc0e2859d0d32488c02691510f5a0b0453797c320fd013600081f9009a4472013c05d004a000425280790daa1abc8e08b9500d25d9c25d847f038a167434b86992446009caf2881923b60204041846f0bba43c48798a3521f5020e53c882b0d4a5e3a040d48d05f6138c1724027800208cc89090df222e009c141875f2f862bc48364079800208cc62580632236453c13e8b1a80bb3d4c000807900ba00042528f291ea23d3c9738f4d0bba09dc36a84d10e723d5a03cc0691ea1017600081f91e723d44026c6b701e9003e0268ec9009a003c01280010c7e020c2dc808104fa57944098819103e476c02e8ec71d865abc268847d00f23b343af93e880f34eac2dd80791cfe058400296788107009404095e5102620648ed80bd1d8a020c76140bd9d8e027e5ca8000810713442cf851d133a191c4154081800208cc756405d800216e424796af1d8d01360078001009a017498b935080bb018c000805d01ee5bf48af405da2a240ecbf89158809b003c03180012a42009402e80f7123a5bf40268b2f2236579440c91db20fa453cba09162809b00948a7804d22ad0176000952109c25e2402e93510d3a1acc3579163229e446c81c807f84fa104a02ed78903aa00c4000890d004e09f44158a59069228742ea850309f6298c14789e114b616542e1936d23d1009e02e9025222e009c88c40698d5e4d42031cb990001009e24f807e801f38e40ea9521000200c479c8f51198a1abc12391c12ae6110c25d81c51486253c41140018002001c86291ab001d005e52381b2801f01a40078001002e1bd4af492c7219243540f990ba802f000404084d100c6005c01392592141018e00090c2802f00c4000800f00c602042688083002e1abc12386031e32357c11a82eb1056206c40c85d510f6476c984928f0c560cb485b870f27121d94aa483d7217e10b407286b8810700048564081801e000485e4063a18642f490d95212182018c8db96ef010101fe28e859f09a224ac60e8649295d003e0038001218a000400786f52181003e0038001218a003c034c0011d25006629b8486801f0164252807f001e5b4ca88824b0b3a009c0009059215a006485f400f80fe) (ReplayFast.packedGroup 6 0x5e45528b9b0a222e3a0bcc179154614145cb417989f213dc555416d9492294c27b8a4a82d705ac52c8a6b0a22278a0b5c16b14c614144f0416b89f213dc4f4415d8f3212742d497e8822b52cc3ca408faa0e60d40c4808e818f004400480c6822712ac0c5986d2ffd0366009942481af19d421e87990b52257a05fc27d017d0306020801f0d3a030425d40b58efa02d2062c0011fad030635180010b7a3f5a00fc041003e01aa05ac48509060f3c1388304813b20bc99a406b80023ee200fcdab091e554c2de9121094e12dc34e92c505624b9c82080b50bc207c4005801f005a00c404e80c500d642c484e80c12169031681690291de640543178093050617741e0406b891e554c2de9121258a0ac4820806b1e7a3c947a080c18126222cb68406b894e123caa990410b7a448425b869d258a0ac488e862f07ee444c03580651036205c46b888d01265b44871406b8506438c977849d00d6417204ed71722350106000801b1d8601047dd809d224e5c5c892409d80023eec6d780b50bc207c4016803101623cec92c90e08083000476197151f99006e761801b0d42044c04e80412ea6305c7ad8041013a00c401f81d5003a4b1415886a100ce586440d82270b32013c8d885d5251e081c06b89470c3a54d4311409d8002010401886a10c5e19d467c8cfb182e07547778171048e009403392851036166442f91b10baa4a3c1038fc713720cb406c86c505ea18ac31282b10e62165441f839f0ef64cc404e8880808319d435080c50082030401f84a724ae4b14c2682b1059605746c98d911e560094032881b0b32217c8d882f305ea17541138057234a174c8518115087a44120aec6a10c5e260467288cf103a4bf46648ccb03e23bda060c0010d4218bc7d782491ddd010600082db018233e467d8faf2c3657a4ae58fc702d6004c021804101b205b4362866502ba4ce402b8a55037a11920b6d5cb2bd24dac25d8a51090a070423287fd070a05b49b840d9800210dc21a80d882db1064180826e82d70004ae58fc72c3600b40298051044e03ac0ae84bb0b3a06fc7d0843505f221740d7415d80023f1c36286650c364ce42ee8a7c818300b401f85fd094e4b14b0d936b2bd2613412c85e102ba014c362866503ce1b646e494390181031600086450cea3f646ff8dfd21ea2c5c467881d0bc24bf40168f5a80373b0c0628113003645bc0b886752d7e18e40b6982b052e09ac51684a724ae4b1424880ff090e11b40bc93ad02d62c0c1ef87250f6638320bccf5b0922129c243925702f2146c0b0904311ea27b408d908482f300fc16d802f236505b631c817102f205b49d6417982e25afc01f80c5094e4b14c2682b1059605e46ff8dfd1eb6451c8f3822b044e45cc9a78b8d0d7e12020bccf2b21d6019c40d885f05ea10dc21a9105171a428a0b8c0011fb1006e00d815481b33f7c36a8fa080373b0c062811324ae4b14b8b97530562380c70381f10bc24404822802d1eba59148f3881b102e089c114885f105e015c07580d926a603f486593612c964e6c00d8002818b1a7425d8001018a05c4b5f8fda82e31a740b740c58b3a1a8c16d867502aa05c47ae80c51c06381c8bb92572ea61b540b081f1089a432c82280ed017505c634e84a72be505be253936a82c7129c24984b882a7095c00e41158d8a1cd43154113822a058c0a98ed302263a8c13a82731c763aecc1d80ff1d2a10f476b41138002054c7698e55094e324c64b8271240e38ec13c81131d7628b431c80ff04d63b5c21e823527f60914768416384e205540b181552e2e453a0b6c4a724ae12449f1848682d7219c1d69601006200fc0ea801d241e4eb431c8617094e495c24880ff090e17cc2128e0d0992150c2c3872506a905560008fcc822b00040aa8fcd04e204540b1d61b24ae4b14226861702c626f413e8e071605058e138961b089a185c96292571eba332c13d8b031e8d04560b18275007e09c416d84a724ae124408a816b0062013c06d863903aa4eb42f18487003a048446d416ba4ae058401f84a7309a1244138982d1b26249c516863901fe4d3c243846d220a406c28d816b11ea418a0b5d49902365f2c87e4115a58a0ac401f84a7309a124492b971702c609d413882db044e085417b86392a86216c2438837022a249c129944901fe0e6c236910514ae0d543cc858721f9045625384910c72121c28d92c5042a495c0b08031048607549d6866d0be60e7c0908091022a34f20b1c27111765c5c7ad415584e2054c769815502d60bdc113811302c638ea089c00102a63b4c2488e55094e09e413a8ebb1d4658049668639275a3a047368487073e025428d883b022505ae0a98ed304e2216c40a8163292638ea0b1ced1233a1aec01984e10f2629820aac00102a63b4c72a84a704e20ac496096a682a709c413e82771c76481c751402b865e00aa091c123090d04e6145810882671e642d48c00825f0eeca6141238c2a04342c8410f847e572a086c53b0ea6121a073c0e70555030e06182412712571207fc4910d7e03fa082c6a3181503fe31c82972cd1024e317809281c3533c07040f5a60a27bc37b40e185025d92064c12f2a9a1daa05fc067233e2fda05ed22f120502ae28e96f480d716a4035409f80424d5a049c69f1c1d020e0008fe880ff5fdc944986a80fb0f9c6fd815680f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1477040c9800e01b4b31880b076e58b42498765161239bc7308b8100be39d4317849d01c101b6b168007092607ec0ff81f111de24640d9406981de1542003c45100da0784035800700da07da003c06d045201a4149920d0b7205c400386d5037a0b8c26c854509c216ac58c813118464502034c4930191001e114920d02e201b409386d500d2090411784d9000d049e012827d02e219d431786a12bfa1b542dc853d094605ec2cb920d02e201b42128127175e0e44168422982e201b411482510556134414f80690daa091415b82f90526260400382a301d20b82122c06d185e018c35782b6845301b4114962d0526091413e81710a460094268806524b220648ed854f0eca0a0411181f707120702122c06d05e508a6036822905e5027e28a809e845305c40368229048a4d4403486d526ce1a7412082e5052618bc3af827d2efd08a60b8806d045208ce01484d3012a09f448f80650a2a205c04fc82f013d08a69b38292824f4514212812683c316e425184b503c216d40368493052608cc0414171a08201b40b8806d008201a41144183808208a2036c18f0b7201b4b958183095649bc23e84790b264ef4039406da87a01b49ac42618e121e2a12ac255040909268908639000a0a4c2668299038a09843ae878904910a66002829309220aa414c86712f1a1d74124cbf504910a66266800513660a4a130c0050526124413a939b0baa19a435d81e483f3129c062415d8a8a07ec0fc815d265e39fa0aed04123f63b147668ecb02ba39aa0fdc1a900c60bd20fcc6b30036123c2de955283c719140e7cec70d763b220d4c00505ed050e227814325ee06a42e181ce8353113c253814325ee0ce40e780cb018e47e4045959f2e39064616984a711a20b0a0c2c2d3250602340098045158255740cb40738f5206440394163894e30ea0a6c2f300c60b2209ec59f094e128c10b413b800a018c0fe4139885207ea019c005093200cc31b8139094e121c2a08721006618dc24c80050272129c243854123fe500c35d82c4827318dc37786ed0dc6126415687750ce247fc22f9402806700140198559265e0d5a073d5090f5e01ce214808c806b134481840338c72001424c84a7090e00cc36f86f10a7214fc01a800523fe126415695ef2cce00240068073000a60ec156849902c619bc3bf85c480e7129cc2686bb0bee1ed41364033893200142538487006600d624c8005094e121c14c846304da0d5c08e80728067001425384992bde599c09d80090a8602242c395528037010476a4005800a1bd40734005800a5afc17a4005800a559caaa81f1000a1b0c24c89f128ae52d400682a50c7209b413482bd0ab607acaaa81ff000a0f542ea86c3093227c43ae9457296a0034152863904da0fac13482bd0ab61d44a8984e92aaa2e24137400585320014019919c800b0a64b0d801b000a098200dc2992c3607c4014814d092600d400d84d903ce1aec03c82ab0c721b3c0f585a303fd00d609c82990cea00d435d814d0532586c0d4826703e209940c2813d058906a614c961b03e2053407386bb307609840d48aef003506a61db82992c3601e417f40e78532586c0f34035806a039a0a7c4d71559053614c961b05d104e62a28061027104d61268266821308444c081a880ff169c2d881f880c70a04b0d82710cea18bc084804100fe053c031828d27524f2c44886a10b32195c3b29113043e2d5c2224063ac3609c4ae58063028e2d3c146862f27524f2c44786a110620ad40f1825c80ff042402095cb2c5a053409a956709a201fc10d905904ba148c13f407f8b5a134403f94a311561664111986b00d501fe15a807f05710a2e02f94ae829f177460b81c08213586c13895cb005a01842a292a3029e042414580d1003e0c242ea830f0bba0702187c2472dfa46b48998623071e51ca184d1b11192223422d828c857747f415d4307abaa4fda182c27d300104560769493290e2064048884902290216c0a853707564a649828a0b010a0062161c4ad057e0b0c8dc823b011a004c55a4303892e540a000c0010ff50c06000875685ff000437940d38002034a17dc0011a050be60008f9685ef000472d42f580023972179c0011fa50bbe0008fc085d700047d242e98002393a173c00119d50b960008f8685c700047c142e180023dd216fc0011eed0b660008f7885a300047bd42c980023f52163c0011f950ae60008f8c856f00047ca42b580023e2a155c0011c910a9e0008f8e854700047c4429f80023e4214ec0011f7d0a5e0008d0085270004776428d80023df2140c0011ca509ee0008cf484e700047d5426f80023952133c0011ca109960008e4c84c30004725425f80023ea212ec0011f3509460008f92849300047ef424580023e02120c0011f0908fe0008fe4847300047e1422f80023fca115c0011f4d08a60008fdc844700047e2421f80023f2210dc0011f39085e0008fce842300047de420b80023f820ffc0011cad07f60008fe283f300047f341f780023f420fac0011f3d07ce0008fee83e3000472341e980023faa0f3c0011cb107960008fec83bb00047d141d980023ed20e8c0011f65072e0008f98838b00047db41c180023eb20dec0011fe106ce0008e5e835300047d8419b800234220ccc0011a0d063613c85a712d906160ef95c70ade5fd4a17972682f3) (ReplayFast.packedGroup 6 0x123c253805d02a21a2c07a85bf2dee5d0ca7e85690092323c29987872afa0f94ad080f901e2037207ac149019103769a980dd07d203d20a4c05d02923a4c43c8e7f00423b140008ead10023b320a4c5bd2b110376299957d26a64cc202ec05d0192059c74980331d920374765862f00423b1424e827d0d420a042538c8d1912016c0a484cd25fa20ac40d88130bb6175c42f88d7041a21a476385252602226476688c10f3218c433f82b32429059e14098810293037400d805d099a0084019801502923b9c76e8e43004a09f449080648293008401981491db6037400d80151c82009426682008293138431784cd00ba260406e801b004200540b78e3d1c66147424e827f1c6e0524749829301ba006c01080151c7a3184266812d051638ba0a4c021002a38f424e85a30292059a0b7c05d0d4213344c080dd00360084012827d029e57f49cd8ea52ea244f20b3c9d31c5d057601080011d6212740198eb50c5e00540008e3500b60084a578eb0829f147424e862f00b600949da96e908ee207444480650c9e11c2095d4b91ce103760958e930192048c266802101ba3b144b28ec281bb3b1c24784a501b904ae975828105ae008476386af172a47e43d5889a82470004019827102460bdc75a92b104ea3a9a091c271000209f4141974505d104862118121032d008600a80211c7102760ea8047046e0b2c112402180d2008413e805d80023ab2010c021007601a40038e930002017417481b320824d0c137405d80d2001c749800100ba123c012809d22423abc032881923b604aa04ec0071d2601740348ecd2686123c761405d80420174357869d00d20004766809d1d6e18bc0918c490035048e03380071d2616cc034862f0002206c40b8599105e1954c08875d222651fc5ac81512eb6133473389611cfd027601080071d261abc024869d00d2128c9a1801b0b6614c437c8123029e18b404e881b0b3219543ae925328fd01760038e9300d23b34033881923b60174095c4d1298501767b48ec2804341040108b2f00d2001c749800100b900860008eb300423b8a04ed2fd00d100860348021119e207497e402180d21a8431786530baa329c0f3815d000e3a4c000802100364d0c77285b7013a3a1429e818b09821e8c62583ab1a760754147812b0596002c12a409d800e3a4c033881923b6528a010c0690d4218bc32a875d02ba001c749848f0b665d6c5ac947f1cfe054426680671ce2205c010809c82bb410400d80671036166475f806930d63b8a0a7c36106da0dc434386da80d300cc764400180663b2476380691d8a053c36480c9097616740128ec30a3a1ba40a780c900023b0c26892591d724f5c7504001802a38e40ae814f0d920a048e2847f094e01a411d82bf23724e7c00d8eeb1dba004c00097d50f8e3b020aec281029e1b248e2847f004a016c25380690c5e010415f91b9002609a4bea82710bea019494288130d3e5ba48ae414f82ba0a0424791c48187167c3744069802a001c749814f02ce0a4c17a862f02de09bca49881b103216648ed80c304ce1d9414285ad00d1030e0b381e7002a0a4c0b7826f0186524c40991a3094605fc23f817117e209920b8cdc52eda579c1cf81f1274639fa061c167018609bc0b7c1671ed21b240f340c3829e059c17a81b30d3e18bc00a8293000e3a4c3af85af02de09c4142828304ce09940b886510baa030c0f34171800e005414988cb119e476c40e8add1cfe068494081f082df1d7c00a82930d3e18bcbbf416782ba032476384bb0b3a471423f803b029e3da400d84a300660afc8dc890f011a004c766818b2faa1d7c73f82a115e105763648ec6829f06440a780071d2619d400a82932d5a123c137875f0b5e0c0413282830bba4eba0a7c191070606ca0a3c79914ad04d63b18279026902ae24e80aa82630f44032403383c600cc09841358b5e58142a64131892247140f34127894e121a077c6330c19038628e94ca8193005471c4033ae2e0a0200ac015019204c40198eb48193049c07080c9094e124c25b988102ba3a4a070c01502623abc0938eb70c5e032425384930c8a12dc34e92c71d3a17740708e670c821d7c077912081c3005409880c9258e3a742ee84932aa6167425384b70d3a0a6cb1a80e1045a39ea098c1670191049e064849300d903860b391128193005417490dd03f5005696380151d4101d6076814e802b005424b807503f647040f34075802a05bcc408e9302ba1abc763401589260054137801b00db0b4c941863f0666534200ac0150352073c0b740158bba124c070986f0192129c0368e930066077c0b784b50d3a167407780750d5e005426c8e70802b177413b94cd002a224423a859912564f6473b40ef8d8a1384234869a80eb1774077975900ea3baa077c5dd04ee18bca5093cb119639dc68991db2ff639fa070c0c9092603845c08c191d81038613b824c819309dc09a806d1d26124c1db986f03e217740d182fe80db124c03680c901c261c413340e1ac5a124c01984a72cc603847398e872282051c95b8161259254ea070c007094e09dc040913d01c2451435285dd1211038634986c51d7d0326036849330e23aea036c493076e01b41378b81003501b61db962d000e124c019806d01923b6c7398b811dce038477485130b421e64351887712165942070c4a70d26)) (q (ReplayFast.packedGroup 6 0x66c05f85d7041a1bf440840cd800a053200fc01f0471032618c928080d316f425d404b891e16f435f80b50965010e025835f047a010c35d86250c5217a439d93010b7a02d2021c23d0a8a010c034801f059a08e2034c2f3047a01a4025835f25fa206c2cc80c9105649642ea81c10c4a189c01881d30d8a5d8a064c27d08de46c4164824b00b249d410b82a701872004062406980d207d4050c05d014216fc02192e7051a07dc03584a509ae2bcc8d682c905e626040e040a18b7e001c021836b06e2051407b9347038e084c49a819c811f05540fa8007051a0216bf8821680d3055401284d10402085c00381f4809707dc025821904425a7c36480691a2e0c5a025c0a1011e010c10c808505260874110804b03ea001c9cb8057235a032435d84d1018603343d6806a8187030c11f40cdafe60a32064c4bb037e070c411806a8143023c10e82210432012c0c1809d0142087411082190096060c047861303ea0dc400385bf1835028610e82210432012c0c180d1011e010c1b58371099a494c05086bb0d8a184c0fa800725ce16fca8c91ad0592001c0fc80c30b4a1e6461e85011889030e08481fc8143087411082190096060c047809daf7a07d2047c219033e0dac1b3837306e2241c1fd4085805a014a034c36b06be0d9c1b9837105fa015a02ec001006703440fb402184460a342ae80c48037167409e9510800300041404015a28a5d8489e4001819202147618069039a0054945808500360a3c012806900661344047973d1d260404100805d004200047588e6f04fa2ac2047c001011e3adc74482331ce9023e2688021029e057473782331d0500ce00a928b051e075425392cd15ca495401b8ec72c72027430d8033181209ac193808f191e4fea047c01500ba49549668ec70c3600cc14781d5006e58e419f8107019a323c1fc403388fe471200ac085011e3b0c0108001006600540508e4118c238f471a8e370c5e147424e82890d4261acb238d1f1196017c74991db1c5e5d3c0968e2c814302140478ec300b6028401280c300ca0084000881b10261664b748eb130d644f2061c025014202147618021006604c476d408f810a129c02e8021000200cc00a808f1c823ad476d8ed31dce4504091851d05a6037494a8e93004a524c1cf85a3086a04d440c8c1d107e3ba44248e73065a1acc97c81af13420584075809b2e964652047c08500020054061808f04e2048c9588afe811f0054019800101ba3a4c1699295073e0214010808f1c7a38d471d8e370eca57ac21a859b1155023e0788021000200cc00a82d3252a1abc44d9223094e26841d8863f0d2e1814047873506c20174278808d023256d2078c033004a021400a800101ba3a4c032881923b600840198ed10f825ad476c40dd85a64a5425382d5011a05dc4d09197076a1abc47b40c38042005400d8edd1d82390c28e802501850216c4080848143000401989bd113e3ad2042c0a1010a129c01080010066005474980dd0b3a16f40b186fb08ca03c407a8e411c6a390c7228e3705121a843cc87da81eb16f4078848f000200cc01280f51d823b9c75b8eeb10021a940548e7f0c5a006207ac001006603d475a91130616448207ac0010df6017401989bd00ce206c2cc80f5028e3ba207ad1b108de2922078c021000200cc00a8e3d1db63ac489e8edd22ba009431786a1015103760508085091e129c02e8021000200cc00a8b33024e159c3ae80dd1c7a3b6c75880bf1db90376247805d0ace1d74321862d1d260084000803301ba1bec23287a701e2009407a8ec11dce3adc0b48eea81eb3a4c099800100663ba405f912081e3005472181331c890376247805d0ace1d7474980dd1cfe61fc07880151c5a3a4c02e810101da169c26b8ab281e3000407880f526023aca07ac033017e39cc0c6914081e300047608eb7031a39d206ec62d1d2600cc02f852901ba03d401289bd00ca204c40c831b109203c207ac033002a390472182891b8103c69558ec081bb017c0008033002a38d475a91131d6e0094317849d284e0c52050c085091e2e02042c48f094e008407885bf010a0614303408581e216fc74980dd091e01740108015010a4e9c73f80a101ea0522050c02101f23b72042c0f10b7e3a4c2ce80dd004200542b080851dba03e47218e75022a3a22042c75d004200040198015010a38f476d80bf1d6102163c380f10ac216fc06e848f01ea39fc97780a1191e0212078c0dd091e129c02e80f1025615aca7e85690eba1e043c380190a3655f40b3817102de620407a8e7e82df123c253805d29fa00640008033002a3b9c75b8e751d1205bc7214171a67e0fa4a12416f891e01742b485330ad6008413e9801264a1f64749816124724cf40e34167802a25240108001006638f476d8eb11cde3a0c76f827d0d4a3d24942839f0c5e509476e412b81ba008400a814b027e3a4c73f812b029338f4a478e6e825704fc0a58e931cfe005406e848f0002059407a80f9025638d471694b92346210c6b292751c8904aea49881323465abc09540f9800200cc00a8ee71c863adc1828e7481eb3a4c019801501ea390447c8e2c81eb14a47498165006603d431788f51ce503d618d8c3881e30374247805d00420004019801518c232aca838cb3193e3204634805b0c5e1a8424e827d2a0210fc09f8c6e81bb) (q (ReplayFast.packedGroup 6 0x10ac09c808c80d30dd41b78196809b000c31d804c80c74cfc001405d8f7601743e487bd0fae304202ec05d0f8a1f44629405d981a1edc607405b802a1014b84840680b36204001404393f6010c4eb40558e5a33c43548b30809b531c093404b86c251ea022c003030e3542021c1a513e900f60018045030e0222019cc4b22dd006e003801b02ad008e0008023000e007c0874023800e007c0ab88d50006018400384e10002495cab4816102ae008ca49803d13ed008e0018007000255a492b9715004a402c82c80230066401411a891f0b3a16ac25d900d0d8a404a019c00302c20c34a9d8095013e20e2011c0070043010400290cc803f000cab480008037000c0038dfb2ff2221a00bc27d26c1005600197150001003e5b2804c800b000cb2a80008007003c0fb807b001e0014149801502aa0094268800303ea005cae98307042d005e062800f000a0a4c00a8155000607d40fb801b17ea0b04a6587630065000e0fb800f002a05540008003000a0a4c003812501ee1b5401080570682221200ac00f000a0a4c0fb86bb002a16f405a878c802b003c002829300ba01ac00a81f503ee1aec1648003018a1a8c21e883d15de085c06b846510020414ace92ad054d005600781f70b7e2bca007c00f00fe00040fb80d100d5003e16d807f0006000400785bf028a112407b80a123ea0a5c02580632892514c0639346801f01fc042800f00b2005c0119275003e1abc00a804300aa030c0fe86a522b9015617586a504bd010e12886a505f1007e0ee820b03ca200414f401580ce2064424821724ea000c02c8195054e07d40b292ab002a0544566400f810a000403f8017010601a4047800f03e608ac11f822f003e1a9404b400f811e01a4041801705b6003c060809700860bac12881bd100207f2021c08300d2023c16d800f0182025c00b802300c2123c0018091008602749c4867300aa091c1278a13237a12dcbb388d90936054492d805b055e2ea48ae4055805e5b14b6080550da65f4c063409d870a091c25b849b042e016e02d81c129aa14a4153409780064ab459e88eb14ee131c50980f3082d024631780250006077410581e5100202a414f8879043d023e04184ba80d301a4041c0170046009402d848f00061a7404785bd0d8a020c10581e925fa18bc24e8813250a0c6c434875d053e146c2b6408f85b61b3402480671036166413d800305e6031416498112942088c2f281c0810b410403f402385b6000c138827d137a008cc1282fb0bca020a00bc017052501fe007815480c7000c2df91f5028a03dc0e3841d088e001c017817524e606742a49383013207bc0b9404b800616fc8fa814501ee071c20e8447000e00bc247974d2e225e4c939819d090615241ba809901c6083c0eb9448802f47ec001400f85e601fc14980630006559c007829d0dea08e2007c00f00fe0a4c00180a504ee005c12680d30095005e03f829304ee1bd403180012bd20934163400f80fe0a4c03180030926003c0f490f5094a005a007c0630dea003c000407f85e601fc5f881c080ff01fc0fa8003000203a40fb407f85e6524c40c91db0b5a134498f94a32fee00ce28d8003044654ac153402385de09d40e8402180d6031410b89290445007e1178801056d000e01081f7003e001c1468033052601fc00186c90d8a1aec17782eb019206f2001c07f003e000cae982f28007000400f8003004601fc1794023848e00c425184912a2217ac6b386252712081c4d381d32dba03bc3344003803e0a34019829300fe001c001825f037a066c0cc81c5003624f4a2a956d17ea177c2ec8b28800701fc179801f00fe000c04285af00660a4c14684a3000e5b4c03c92812ada245415a80ed290e206428d827101760244424816100464a92042c4a3000e0bacb69825c800700cc1498003011e00cc14980c9051901fe03f80c50076007a03fc033052601fc14684d9292d01fe01982930006023a019c6f50199007e0198293000a07dc00f82e300c61bd4120401f83ee00cc1498005004201fc28e859f12561bd404b801e80ff04ec37a823e80670a3404280218006055200fc00103e61774007cc1703b1000e001848f2d5a000c00083dd03ed000e001801f0066003c179807f03ea07dc16497bd0d3a16fc59986d5004a18bcc0997930296008203fc00300fe2e540fa407f97320772007c003003e0a4c00782eb27020002007c003091e018c00785bf27020bd425284b4801f018c16f822b0a4e003c0e584a5091e0a4402c88c2801f149c10d80630456135c015800e8097572c000403384e200cc02582932b460bac06a8277043654540e5404b8066410413e89bd046a09d40fe82fb05c607440dd82510a52012c0f994931026468c18d938b0c5a158a025c2fb03760944012863f18120e7cae7938a806709c482082e704ba0b6417782112b4600a4149889f050609cc0dd82b527de14a48d1938b073e3024316863f063608e200fc00303ee1aec04e4003851a00048208003042e620c02c82a680074104019800301da00141498545003e524c0259487103201fc04a8849035e56f437d82f904921dca001c003029a0a4a04bc06305e5000e2a28033208207dc00f80030b7a1b1425d400389ae524c40b882f01da000c446845b0e0e521c04b832310322124ade881300b606f4117807f22ba) (ReplayFast.packedGroup 6 0xfc0aa81330331024e017804e80ef016403b407b835e06cc1bb4077807e01dc41e8093011e1aec045808902d201ea049c537031501eebee804b0002015c018971280ef12540cc406d82ee03a2026c009011e05a46568088809305dc0bf402b80b200a6003808f00521244088806b007e0524044817502c200ac024916122ae13442cf907d22c653d4a5e80aa809301048b84029810200a4003808f00923d747b1803f0b3e02240ba81611e1a54ec0498efa809300a4024803f008205548ba4049805200240478193007e022c04480a91bce012405080a300ad012601f81750052001c024806d211a5fcc026406d89a2009448f859f22f5012600380291bce023c01f808902c205a40048047009205340e2813b028601b40878275220d01b62cf953b209d012601f817500920682026c0931ffd01260478049008e002401f81c502ea350c0a6402b892218cc355804d025500a601584d1005201dc03d809f00da02fa051c0fd0105027e047803f011205840ba8007013e04b406484930282177441a80f280f701dc014802b09a2001c03d9259019101ee03b802b09a2496405f4077811e00a401f80890152022c00481c501ae020a014c009011e00a4963803f011607140d48089015201dc669808280ef00ac2688029007e00c40e2808b04fa024c2708053011e0224054817502d2002403d9247029a1b9c39280a303da2e3c2808b96805300ac0148077017f023c01f80890056167c268800921ea363404984e10142015c0dc84ae814306cc0d781348103023c01f802d0112557c0d8800080ef00ac01484d100db53341a9888e80531344003808f0052177413b94cd130222248d18077007e022c044816100da020404980ef20990206aa388831e1101b60038493028201b48269547211d00a6003802920ca01de01f817480531344003808f007e02240b08081203a00a4aa380772a7502060038d9b00bf002404781bc8057024c02f80930116028401581a9229d00ae047803f011205840ba80410116001c0779103020a45b48448277264a00ac7af80812291028602080ef208d024e01780f70001017e045804101de0392024c0dd0142023200dc62f0f32127402f852910d62d7c46b81610386024a004c0490012123c0b7804900125ef437786e106ca0d6c1b48327064a023c2d985bd0f561cec074803f003617f40c180310a6e6054c0c818b0ac2038c0d1401b807e00b42fe4009817e0024abd835b011e00fc2fe8089005a00bc00d988f14b203c4b79850313c103c6047803f0112002402481b5097502fe368803f005e17f2004d57b00920c9404780bf01e260f4065800908ae0222078d57b0da227da05fc36906560c94abd80bf06ca023c01f808901e20724011819681e30124bb340cf8922197c09340bf805e033a023c04701e202fa0e2c03101fa06ea0e1c2b1011903ee07d81bb8376013a048d0410122008c017803f0bfa331c0de41c1812200fc01785fd01164fac37181bc835300c40d480528117023c01f808a837f00fc0178153011506f601f802f0112022c028c05307320006028800080a7014c000404f809e000202bc057000103f607e800081f703ec00041bb848600020d9c24f000106be11e80008353091c00040f781ee0002016c02d000100be0178000806300c4000403f807e00020a1c363028500e60cf8038834710041df407d80fa057a095c12b27a9068662590928023026c008410d821a1d520c7c091031d01fe392807e80e7024403940e78cba039a0cec7df12a5066e04885908333023c25b4051807e0142029c03f00a5013e01f804e832b025c78f82771e25064620f817f872603a2066c08f2be50266625817f019900460088099030504360868072831f16142c68611011905460a881ea831b566cb3e808c82a302d4048815104c602320c5c4910c72049a073c5cd177d000e073800280e701cc00141898e96000a093c1270005050e0a1800281b30364001418792de000a089c1130005021e043800280fb01f40014015802a0a1a0c2c0152235060e3f580028303005437d406d80da000a0bfc01508f505f600a8b1482f700541f641778662000a0bac517000505ce00a911282e30054890416f942e000a058c0150161036e06d800282d3613400141678c32000a0b2c18f0005058ec02800282bb52640014155a506000a0a8cdfb000505369fd8002829706240014149ae2e000a0a3d55300050516b208002827b0054b29413b802a2d9209cc887000504d646680028117022c0014133802a1b32098c0151aa504b600a9070808f011c001412b895a000a092c0151e81048e00a911c822b005485a410f802a44ba084c0152165041e00a8db8820b00548944101802a3cea07cc015215d03d600a900481e7005481440f18596000a077c2d3000503b600a846481d3005423340e3802a0aba06ec2cf0005035e00a8daa81a70054129403f807e000a068c0151e49033600a90e48193005487140c5802a439a061c0152139030600a8d7e811b023400140898112000a05fd19b000502d60c58002815305f400140a18302000a04fc0151e79027600a8f42812f005478a4095802a3cfa048c4ab0005023e2538002810b09c4582800e81074d4c0014039802a11943638038801f0054007407f873a174a03dc003008e08548cd406b8006)))) (q (q (ReplayFast.packedGroup 6 0x75496d8335009d01de031806b084a588201cc0ad004f01dc0038271004e00ac3d88039002a075402392070012023c65d803f011606a40188089003a006c2f9808701f6008c63e40398f6200240038271008e009c0ea80a100ee481c01c81a90129028600a836d06de0d7406e81452d4e1e42043c01503aa4eb4136879101e6039c0434039802a10f4013802b0f6200e405080ed0f224eb40c5811d13e9028600a808f007a011c003827100c6009c01580090f6258041d6818901e609843c583770e221c5419e82030266028201cc015000e09c403187b1242210f401392070056023c01c83ad0152055c4fa80a300920fc49d6979b040502a600a8027075a00ac04787b1259a495402492431b4e15da051c3eb07be27d203bc00704e2028c03b806300f901de003802b014602a421e808f007e022401380310352022c00487b12d02014400a872b00ee5e0c0b640a9802a08d407c40a3811e00fc04480270062022c003802b0012028c11a813100a1028e3ae85af2e425252039c0bd2925009e0038271004e0156016919c804f0054003827100c6009c02a809d01a204042688073024a0aeca664055804e0154039c1491ea1015600a8027000e09c4031802b0eba002404787b101e6065422685b109a201547998551115622cc2258f2d037a008a02ac43d000e09c4031808f04ee00fc7b780890d46058426885b10aa222ac45688b310961f7428c81aa804f0054003827100c6028c3d8802700aa03cc015875d0012023c039803f011601f404484d10b5606f40288023001a17140a38b19097a159413640a3800e09c4031802b0eba001c039808d8292061203ec01500820412039c01504ea08d45fa8041220501ae04780a880b30e5c0364007802a00a40034055802a1de2003c0150146023c3d88073000e0a54249806b011a015433285f10f1e1c242bb4055802a01ac01187b10926023402a808f007e03dc02c808880ab0a543d8805480d700542498295011e1ec42e2806b00ab015406f4007802a01cc05187b1018e001c2e28055002a1ec42e280ab01b203dc02e4055802a19943c8849102dd001e00a80090f620594003815b01d2022c01780f7038201f406780e30f2206a407d813301061c9c02a40cf811e00fc044818b0b0e03c2003c1390226001a063c073014603940638009011e033c39381bc819f03dc047803f0112033c02e8059b132161c02c40f78012023c39281bc80b3022c2588058819f023c01f80890f6203c42c380cf0012023c0de80f3802a1b64371878a81e3002404781bd01974a840a340c781ca03c400a87b10b8a023c1aa80df0e1249a49c491bd07fa0fa41b080cb018e060c98684de81e3023c3d880f0815702ac04540e581ca1ec404780e9000e0f9c03e818c81e30634911807c81d3005427089f513ee02c421e900a81cb00543d880d907fa039401185c481cb005407280b1201610f44fa40e5802a13845328a490f8a296a06cc0150f6203642e280df81be295c52a87b71499037e06f8a8b0fa229d206fc7b90f8a29ca06cc00701af28144fa87b9140501ce051808f0f6204f4076806d07ea0e5c03980d7002a1ec42e2885481af005401187b1011e02fe024806d072a024a039c015011e01b41ca80ed07b605dc0bd813d017e008c00a80cb23f201f403940bf802a023c0368395072e05f42e284e30dda47e4acb40ab802a023c3d885c5031a1a3425d40a3814628a40558a1b0f861ee43e287bf1446289c50f8a2524825b7402b40ab8056023c3d8809f80da012404f40a3811e1ec405180a9811a01aa051c02b011e1ec405480a3143502a600a80a9144612c450f84910fae1f4405540a9802a12440548a1b0faa1f3c055ca25033a289a054c02b011e1ec4051c19100da027e1ca8056811b023c086818f0f4a05bc343868d0b1e0232031c0630026055203ec0d902a9001e00a800700f901de1b1836f01d1016612d8126802b016400a848f028d011650f89db034a286a00dc031074d006611a8194802b00fc04785b30116022400c818301be00540168153233900562de85b3011e00fc00c818302fa02240b497dd02aa0114247810d011601dc0cc80570266187c00a825b0abe02b200ac03f011e05a42d9808900325f7402281550306012c2de817d000200c403b848f033204cc02b861f06ea017c00d810d011602b42ce80770eba157c2b0923b04c60ffc007818100290066022848f011e00fc0aa808b0032096c131809e8143012431a409f98b60c0c047803d0a6e00fc0b48089091e16f40868077033204cc05181a901521584094800b00022d6c0294045803600fc0aa85bd008e022c2d9848f011e01dc022801904b6098c1818c5b011e00fc04481610b3a027c075916702e23d5c13e80ba813f023c0c3803f0112002404f814b0332015c0d98132813f05c43928cdd1c52545c13e8178808b457401f808f03060dd402f9083310640fa00dc5bd218e00fc04781690112123c2de8155021a022c04f81a903320284245825b04c6006c1818c5b008a028c05485610252002c029800103665bca054c0770152003c0768a4e815304fc02d40a3ad1e5e0402b401b811e16cc2ce807700364162050c48f0332023c01f808902d216f408685b30abe00640c197dd02fa015c30f80ac8037430c85f801b2189027e24780770b7a) (ReplayFast.packedGroup 6 0x2dc05c80b30b6e024c069839b015d003e00a86c500be0524118400d801a0014001800f0d8a017c0a487291b45003e04780030012003c1b181bc801f00340238003005e034c029400d800a000c004803701fe495401f808b035203ec0b386d92ee9002e0038df4800b000c0038009011e37d40de40038026067c001804f00b1000e002805b002a000c0058ef7002e02c2005c015000e000c011800f076e00d42708049011e00fc04480050026067c53183870016298417689f702ae04640858a450816262c220400b802a1b142348a5d013200cc5618c4b004a09d418391068007005401a84e100460124047803f011205840458169000a004c216800301de502436284690016296c52e85ad0065002e009937b01c6003453885110015003600a84690a12280453d83fd0066151c5434003802a000c04780db0026067c081838f009200fc0b480892fba042c04580eb0b3a00d4270802302c2002c5318a3f143a001c37f825901c60edc522800d081601041d0400d800e0edc1bc8013085e0e841a288728017005405d8ef68007005401a84e10026067c001815713ae00844fb4003802a00d4270808b0006096cac24003800627b4001808b00460014216825901c6022c0008057001604a4bb386c50fe65c4c1c6971c8007005404580ef011e00d42708049007e02240028013033e10b40af811b0232049c2588001001a09b41fe880300061bb44ff816a806b0054011808f007e022404580050012004c0cf842d0e4a15e402e8047008a00d407180430fde5c74036815680870054045808f007e0224009819f00120174216806f02ae010a037c0470e4a023c01f8089001201b60a5839b00ad0116002808f007e0224011808b0af201143f787ed0975011600a800f0026067c216971d010a055a01ac01509c2004c0cf842d14322874058843513b6011405387ef13da5f8401a405da80a01fa020c871116d008e00a80070026067c04780490046042c018803f0112022c00484e103aa011c00e8117023e27dc4f980b1081610ec21a83a110e623b4974872500fe06ec0a54023807e022400d8182800b00540098181000a013c0118027802a001c7b08cdd1dfe023c01f8089011600248ae8cfd114e223402880311eda3cd40a496e11ee1001600a8007000a009a01cc015000e009a002c015000e004c0708005008245e2014c0150081009e011915c802700540148012804314445004013800e00e400380150026009c11a808f007e02240458009004243646b890cb00a206f4018900f11064ecc85388190076476caa090d28043004c0138235011e00fc044808b0012008402e8031035235b4028405d800e0054004808f2156428c6a781bd2006220c9d990a7103200ec8ed9541214900860098025004e08d404585dd01de0084441805d29c646c202ec009011e35d40de90108043005402090cc80270054010804f011e00fc044808b0012009c65d8f1b002601440de8f1f00623bc478984d9130203bc79040278042009c04b804f892600b45204027802a023408a80f909a249640274021800e00840b8802700b7124435f8198804f009c027c0c303520422013c015022a05cc07c81311612017c07a4021804e00fc027805b0042055402e805f1ae235d401286a12bf901ae017803f01f6059a02ec027009e016c030805d01c606a46b6803f011e0224018808b00c70024028405d802a009c027805b00c20354b644021802a008202dc015007e016c02081552199016e02d808f00ba124c016807100de01640df80b300010176004808f197606f4778405b814a016478f8b091e2606a478e4059802a124c016806f02b2015601f808f0112022c249802d00e201bc12d811b090d013e0038039892205240cc86bf21ad004e003803f011e002404584910112066435f8d7900263c8a013c007228a009cb7680cd2281009e00a80271e2e023c01f8089011642e46ad8d57037a0144803803109b2496484f4027811e00fc044808b1ab6355c009c02d00a1001e003827100aa005400980770072009c0038271092218e4338818b0cde1aec47887b100d600ac047803f011261642c3805d017e055c6674039800e09c40318039005e013c02c8077000e0024047805b050603040de405b8012023c08381bc80b301f4003807700560654068809d024a13442ee812e809f0054047803f01120584045800700ee00ac0048019089a01cc663805080730054009802b02ae00e4024c015004500e6003827100c6009c015808f0f620634667805901ad004e00a800700ee021c00783ab04e2011c0b180dd0f62018c0478189031a009c015805b026e004c13685c50979004e0038077004e00ac04787b1002600340448049007201b41ca804e8073001c0138077010a15e401c4049807a0124042838d247e1b641a64087811e00fc0448169004e001c13884910c7219bc35d867102a21ec4035818b011e00f4015812102364e3c02d870b01da00e203bc02b010e001c1388027011e1ec404a80a1001a01dc056806d00921f2a050c095010e001c1388027011e1ec40ea8077040a01240564095810e001c13887b1006207549c48208810f00c40038271012a4b6c04387b103aa01dc9c48038812b021c3d8800704e2075403b80271b4e02b2043c015011e1ec4018808700520122043c00704e2)) (q (ReplayFast.packedGroup 5 0x2ac00180090daa00eca49881b10be5f740358056801300ac004400b800602b42d6800b00cd0026006809d001200440258a0f2fba034c02b40118022017c0244011801a00143958727005601a42db8b33033500266f1808b001a006c004808300920714025400f80c2000e001800f005e0122007c003000a022c00685b70196018a001c0030116003401f802d233a095c04080550cc2029a001c011008e025c5ae8cc7002e015c007800d013a00ac01e809900f60e4c77c80031e39003e008802b001e3c1c78c80791de9005e006808b012e06dc03a80890a0202a40434011998e017a007c03f00520554039400ba45e024a003c05b000b022c002800700160022003c005001e005c02f4005811602b401f8005001e03bc020802b0022008c00e934d05ba001c0ae80368023022c056800501de010401880112926206442480930b4600e2008c08b001a00ac0088062800b022c006800f0056013c0108005004f00c4031400f811600fc077802b011e013c019802f006a0234013815d012a003a01ac033005e01040518275006a03ac02b82270156028c04f8066808300a40374035814609d401580430082014426c8981010a052401a4043815a019c91780428067022c00680ab015a00ac051806300a600040088005044e03ac13a803310ba010a027c04f005a0164aaf919d000202cc03f40af8b5a024a056c161001902ae158808a813b00fc04e400d807e003201ac02b0069027e8f1803280d7089c0194009801201aa047c08f013d01ee004807a80ff023c0df4075801201fa01ec08f0079005600a900a8007000c03a4007800e4572054c08f030d029e0478182814b005422640a3800e05c2050c015016102760478168813700546ec40998012052a041c0090105025e00a84e0812b00540ab4093800606b2048c0151c0d02360038f228113000c5f9408780062fb2042c00721b101de00a916a80e700547af4071802a0412037c007002a45e2036c0152195017600a90fc80a3001c809404d802a4112022c0030355010e00181a68083001c86d4037800e41aa01ac00721ad00ce00182f08047001c8554021800e3cd200ec0072045005e0038da0802700548514011800e35e2007c00313e900360478088800b001c66e40038026000c002800d085a003c008843503090046002805b000600bc01f8013033e023c006808902e60014216800f002e00840118011003a022c004804703aa0144029836301a5008e00a819f012202d44de937280430054017808b007e0024047819f037e038c04d80fb008e01ac0ad804d0e4a5e0cada4017805e023c2499203233a4b1c0df80470022) (q (ReplayFast.packedGroup 3 0xc004802b29262064424800b0022003c048806d00ee017cb13804c8023002401580ad00ba004c2d38092801f000c056802b24b2141c287809b008a017c00a400b801e000c00380090056524c40c91db00161344b5d939b21a61774852400f8056001c0078003015a0044a4988191092006405780a48023022c003801101de01f426881230116002400180ef00fa0a0c064814f0189004601f80110052055403840118006001c004802500ca20648ed84d12d764e6c06485dd021d002600f8005800a0274006800f00121b5401d80a900d25f7402f8097012a004405081da8023001c001800903521eb404e800d000a) (ReplayFast.packedGroup 1 0x45800d0002009c00140018056000c01880052a620002002c03f000a0f2c001c0ad000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34818 : (runProg 6 (evenMask 217) (s34818,get4 s34818 0) p34818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h72 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3311,Z7186,(R u1 Z3 1)⟩,⟨Z930,(R (R (R Z4765 u8 8) u14 14) u72 72),Z930,Z930⟩,⟨Z1548,Z5737,Z1548,Z1548⟩,⟨(R (R Z2618 u35 35) u52 52),Z6661,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z326,Z3614,(R (R Z7368 u35 35) u99 99),Z326⟩,⟨Z1113,(R (R Z4898 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u101 Z1894 101),(R Z5984 u4 4),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,(R Z6773 u4 4),Z2829,Z2829⟩⟩,⟨⟨(R Z613 u108 108),Z3880,Z7554,(R Z613 u108 108)⟩,⟨Z1232,(R Z5123 u14 14),Z1232,Z1232⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6156 u52 52),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2951 57),Z6918,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z758,Z4448,Z7848,Z758⟩,⟨(R u27 Z1398 27),Z5455,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,Z6357,Z2406,Z2406⟩,⟨Z3200,(R Z7049 u52 52),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,Z7213,(R u1 Z40 1)⟩,⟨(R u91 Z980 91),(R (R Z4807 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1590 91),Z5799,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2694 u100 100),(R Z6698 u52 52),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3739,(R (R Z7402 u35 35) u99 99),(R u65 Z450 65)⟩,⟨Z1135,Z4955,Z1135,Z1135⟩,⟨(R u37 Z1974 37),(R (R Z6013 u4 4) u52 52),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2863,(R (R (R Z6797 u4 4) u35 35) u99 99),Z2863,Z2863⟩⟩,⟨⟨Z660,(R (R Z4008 u8 8) u72 72),(R (R Z7659 u35 35) u99 99),Z660⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5163 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2284 37),Z6213,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6944,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z783,Z4552,Z783,Z783⟩,⟨(R Z1468 u21 21),Z5492,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2438,Z6400,Z2438,Z2438⟩,⟨Z3245,Z7076,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7278,(R u65 Z116 65)⟩,⟨Z1028,(R (R Z4836 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1628,Z5849,Z1628,Z1628⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6728 u4 4),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z499,Z3789,(R (R (R Z7457 u35 35) u52 52) u99 99),Z499⟩,⟨(R u85 Z1178 85),Z5033,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2096 121),Z6058,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2900,(R Z6837 u4 4),Z2900,Z2900⟩⟩,⟨⟨Z708,Z4108,(R (R Z7702 u35 35) u99 99),Z708⟩,⟨Z1351,Z5277,Z1351,Z1351⟩,⟨(R u101 Z2322 101),(R Z6277 u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z6979,Z3105,Z3105⟩⟩,⟨⟨Z819,Z4672,Z819,Z819⟩,⟨Z1507,Z5537,Z1507,Z1507⟩,⟨Z2477,Z6489,Z2477,Z2477⟩,⟨Z3272,Z7115,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z247,Z3551,(R (R Z7311 u35 35) u99 99),Z247⟩,⟨(R u85 Z1079 85),(R (R Z4872 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1654,(R Z5956 u4 4),Z1654,Z1654⟩,⟨Z2790,(R Z6748 u4 4),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z554 91),Z3839,Z7506,(R u91 Z554 91)⟩,⟨Z1205,(R Z5091 u14 14),Z1205,Z1205⟩,⟨(R (R Z2165 u98 98) u108 108),Z6105,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z6878 u4 4) u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,Z4308,(R (R (R Z7792 u35 35) u52 52) u99 99),Z724⟩,⟨(R u91 Z1381 91),Z5372,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R (R Z6315 u35 35) u99 99),Z2371,Z2371⟩,⟨Z3173,Z7026,Z3173,Z3173⟩⟩,⟨⟨Z894,(R (R Z4742 u8 8) u72 72),Z894,Z894⟩,⟨Z1531,Z5636,Z1531,Z1531⟩,⟨(R Z2563 u52 52),(R (R (R Z6587 u35 35) u52 52) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3292,(R Z7163 u52 52),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3316,(R (R Z7193 u35 35) u99 99),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4773 u8 8) u72 72),Z934,Z934⟩,⟨Z1552,Z5748,Z1552,Z1552⟩,⟨Z2642,Z6666,Z2642,Z2642⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3632,Z7386,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1123 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1899 101),(R (R (R Z5993 u4 4) u35 35) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2837,(R Z6777 u4 4),Z2837,Z2837⟩⟩,⟨⟨(R Z617 u108 108),Z3884,Z7559,(R Z617 u108 108)⟩,⟨Z1240,(R Z5129 u14 14),Z1240,Z1240⟩,⟨(R u44 Z2235 44),Z6167,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),Z6927,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,Z4488,Z764,Z764⟩,⟨(R u27 Z1403 27),Z5461,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,(R (R Z6366 u35 35) u99 99),Z2414,Z2414⟩,⟨Z3204,Z7054,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3390,Z7233,(R u34 (R u1 Z44 1) 34)⟩,⟨Z990,(R (R Z4812 u8 8) u72 72),Z990,Z990⟩,⟨(R u91 Z1597 91),Z5804,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2698 u100 100),Z6708,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z480 u14 14),Z3746,Z7408,(R Z480 u14 14)⟩,⟨Z1139,Z4960,Z1139,Z1139⟩,⟨(R u101 Z1998 101),(R Z6018 u4 4),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2881 u52 52),(R Z6804 u4 4),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4028 u8 8) u72 72),Z7676,(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5175 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6228,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6950 u35 35) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4604,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨Z2445,(R (R Z6458 u35 35) u99 99),Z2445,Z2445⟩,⟨Z3259,Z7081,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3472,(R Z7283 u52 52),(R Z139 u99 99)⟩,⟨Z1032,(R (R Z4850 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1640,Z5858,Z1640,Z1640⟩,⟨Z2760,(R Z6732 u4 4),Z2760,Z2760⟩⟩,⟨⟨Z507,Z3813,(R Z7475 u52 52),Z507⟩,⟨Z1184,(R Z5065 u14 14),Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z6078,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u104 Z2904 104),(R (R (R Z6853 u4 4) u35 35) u99 99),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z712,(R Z4156 u14 14),Z7721,Z712⟩,⟨Z1355,Z5320,Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6290,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),Z6989,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z826,Z4692,Z826,Z826⟩,⟨Z1515,Z5568,Z1515,Z1515⟩,⟨(R u57 Z2499 57),Z6512,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3276,(R Z7124 u52 52),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3574,Z7318,(R (R Z272 u14 14) u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4877 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1658,(R Z5964 u4 4),Z1658,Z1658⟩,⟨Z2800,(R Z6753 u4 4),Z2800,Z2800⟩⟩,⟨⟨Z560,Z3858,(R (R Z7513 u35 35) u99 99),Z560⟩,⟨Z1212,(R Z5098 u14 14),Z1212,Z1212⟩,⟨(R (R Z2169 u98 98) u108 108),Z6121,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2938 121),(R Z6882 u4 4),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z732,Z4348,(R (R Z7796 u35 35) u99 99),Z732⟩,⟨(R u91 Z1385 91),Z5420,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R Z6333 u52 52),Z2377,Z2377⟩,⟨Z3180,(R Z7031 u52 52),Z3180,Z3180⟩⟩,⟨⟨Z904,(R (R Z4748 u8 8) u72 72),Z904,Z904⟩,⟨Z1535,Z5662,Z1535,Z1535⟩,⟨Z2578,(R (R Z6593 u35 35) u99 99),Z2578,Z2578⟩,⟨Z3299,(R Z7167 u52 52),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,Z7200,(R u65 Z25 65)⟩,⟨(R u27 Z954 27),(R (R Z4785 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1560 27),Z5752,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2677,(R Z6676 u52 52),Z2677,Z2677⟩⟩,⟨⟨Z406,Z3639,Z7391,Z406⟩,⟨(R u85 Z1127 85),(R Z4907 u14 14),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z6005 u4 4),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2850,(R Z6782 u4 4),Z2850,Z2850⟩⟩,⟨⟨(R Z642 u14 14),(R (R Z3976 u8 8) u72 72),Z7564,(R Z642 u14 14)⟩,⟨Z1249,(R Z5139 u14 14),Z1249,Z1249⟩,⟨(R u44 Z2239 44),Z6179,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),Z6931,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4512,Z770,Z770⟩,⟨(R u91 Z1424 91),Z5474,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z6378,Z2429,Z2429⟩,⟨Z3208,(R Z7064 u52 52),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,Z7242,(R u65 Z64 65)⟩,⟨(R (R Z1014 u4 4) u52 52),(R (R Z4817 u8 8) u72 72),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1615,Z5812,Z1615,Z1615⟩,⟨(R u37 Z2714 37),(R Z6716 u4 4),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z485 u14 14),Z3752,Z7429,(R Z485 u14 14)⟩,⟨Z1148,Z5021,Z1148,Z1148⟩,⟨(R u104 Z2051 104),(R Z6023 u4 4),(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨Z2892,(R Z6824 u4 4),Z2892,Z2892⟩⟩,⟨⟨Z700,(R (R Z4044 u8 8) u72 72),Z7680,Z700⟩,⟨Z1329,(R Z5187 u14 14),Z1329,Z1329⟩,⟨(R u101 Z2304 101),Z6239,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3089,Z6956,Z3089,Z3089⟩⟩,⟨⟨Z804,Z4628,Z804,Z804⟩,⟨(R u85 Z1487 85),Z5508,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2454 44),Z6473,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3264,Z7090,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3509,(R Z7288 u52 52),(R (R Z189 u72 72) u100 100)⟩,⟨Z1036,(R (R Z4855 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1646,Z5871,Z1646,Z1646⟩,⟨(R Z2774 u38 38),(R Z6737 u4 4),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z511,Z3818,(R Z7479 u52 52),Z511⟩,⟨(R u85 Z1189 85),(R Z5071 u14 14),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6086 u52 52),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2918 57),(R (R Z6870 u4 4) u52 52),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z716,(R Z4180 u14 14),(R (R Z7784 u35 35) u99 99),Z716⟩,⟨(R u27 Z1362 27),Z5338,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6301,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3138 121),(R (R (R Z7005 u35 35) u52 52) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4724,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1523 u14 14),Z5587,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u121 Z2529 121),Z6526,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,(R (R (R Z7141 u35 35) u52 52) u99 99),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3591,Z7338,(R (R Z296 u69 69) u72 72)⟩,⟨Z1095,(R (R Z4886 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5969 u4 4),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2804,(R (R Z6760 u4 4) u52 52),Z2804,Z2804⟩⟩,⟨⟨Z592,Z3862,(R (R Z7533 u35 35) u99 99),Z592⟩,⟨(R Z1222 u8 8),(R Z5102 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6128,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2942 121),Z6902,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z747,Z4400,(R Z7838 u52 52),Z747⟩,⟨(R u91 Z1390 91),Z5428,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,Z6340,Z2381,Z2381⟩,⟨Z3188,Z7035,Z3188,Z3188⟩⟩,⟨⟨Z914,(R (R (R Z4755 u8 8) u14 14) u72 72),Z914,Z914⟩,⟨Z1539,Z5721,Z1539,Z1539⟩,⟨(R Z2588 u98 98),(R (R Z6598 u35 35) u99 99),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3303,Z7171,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R (R Z7206 u35 35) u99 99),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),(R (R Z4800 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1580 91),Z5794,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2684,(R Z6690 u52 52),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z434 65),Z3665,Z7395,(R u65 Z434 65)⟩,⟨(R u85 Z1131 85),(R Z4913 u14 14),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1941 101),(R Z6009 u4 4),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2856,(R Z6790 u4 4),Z2856,Z2856⟩⟩,⟨⟨Z647,(R (R Z3992 u8 8) u72 72),(R (R Z7655 u35 35) u99 99),Z647⟩,⟨(R Z1253 u72 72),(R Z5158 u14 14),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6197 u35 35) u99 99),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2981 121),(R (R Z6937 u35 35) u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,Z4532,Z774,Z774⟩,⟨(R u91 Z1428 91),Z5480,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z6383,Z2433,Z2433⟩,⟨Z3219,Z7068,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3445,(R (R (R Z7261 u35 35) u52 52) u99 99),Z88⟩,⟨Z1021,(R (R Z4823 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1622,Z5816,Z1622,Z1622⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z6722 u4 4) u35 35) u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z492,Z3776,Z7438,Z492⟩,⟨Z1168,Z5027,Z1168,Z1168⟩,⟨(R u104 (R Z2061 u72 72) 104),Z6042,(R u104 (R Z2061 u72 72) 104),(R u104 (R Z2061 u72 72) 104)⟩,⟨Z2896,(R (R (R Z6830 u4 4) u35 35) u99 99),Z2896,Z2896⟩⟩,⟨⟨Z704,Z4068,Z7686,Z704⟩,⟨Z1345,(R Z5191 u14 14),Z1345,Z1345⟩,⟨(R u101 Z2313 101),(R (R Z6257 u35 35) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,(R (R Z6973 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨Z810,Z4652,Z810,Z810⟩,⟨Z1501,Z5519,Z1501,Z1501⟩,⟨(R u104 Z2470 104),Z6484,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3268,(R (R Z7109 u35 35) u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3545,(R (R Z7298 u35 35) u99 99),(R (R Z193 u72 72) u100 100)⟩,⟨(R u85 Z1070 85),(R (R Z4868 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1650,Z5906,Z1650,Z1650⟩,⟨(R Z2779 u38 38),(R (R Z6744 u4 4) u52 52),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3829,Z7487,(R u91 Z544 91)⟩,⟨Z1199,(R Z5084 u14 14),Z1199,Z1199⟩,⟨(R u34 Z2135 34),Z6094,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2930 121),(R (R Z6874 u4 4) u52 52),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z720,Z4280,(R (R Z7788 u35 35) u99 99),Z720⟩,⟨(R u27 Z1377 27),Z5352,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,Z6307,Z2365,Z2365⟩,⟨(R u121 Z3150 121),Z7022,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4734 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1527,Z5606,Z1527,Z1527⟩,⟨(R u34 Z2551 34),(R (R Z6580 u35 35) u99 99),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3284,(R Z7159 u52 52),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3602,(R (R Z7364 u35 35) u99 99),(R Z321 u8 8)⟩,⟨Z1109,(R (R Z4890 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1889 101),(R Z5975 u4 4),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2811,(R Z6765 u4 4),Z2811,Z2811⟩⟩,⟨⟨Z603,Z3873,(R (R Z7537 u35 35) u99 99),Z603⟩,⟨(R Z1227 u8 8),(R Z5111 u14 14),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2227 44),Z6146,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2947 57),(R Z6913 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z753,Z4428,Z7842,Z753⟩,⟨Z1394,Z5437,Z1394,Z1394⟩,⟨Z2392,Z6348,Z2392,Z2392⟩,⟨Z3195,Z7041,Z3195,Z3195⟩⟩,⟨⟨Z924,(R (R (R Z4760 u8 8) u14 14) u72 72),Z924,Z924⟩,⟨Z1544,Z5731,Z1544,Z1544⟩,⟨(R Z2592 u98 98),Z6656,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3307,(R (R Z7179 u35 35) u99 99),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3312,Z7188,(R u1 Z5 1)⟩,⟨Z931,(R (R (R Z4766 u8 8) u14 14) u72 72),Z931,Z931⟩,⟨Z1549,Z5741,Z1549,Z1549⟩,⟨Z2621,Z6662,Z2621,Z2621⟩⟩,⟨⟨Z343,Z3615,(R (R Z7369 u35 35) u99 99),Z343⟩,⟨Z1114,(R (R Z4899 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1895 101),(R Z5985 u4 4),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,(R Z6774 u4 4),Z2830,Z2830⟩⟩,⟨⟨(R Z614 u108 108),Z3881,Z7555,(R Z614 u108 108)⟩,⟨Z1234,(R Z5125 u14 14),Z1234,Z1234⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6160,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2952 57),Z6920,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z759,Z4464,(R Z7849 u52 52),Z759⟩,⟨(R u27 Z1399 27),Z5457,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2407,Z6358,Z2407,Z2407⟩,⟨Z3201,Z7050,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,Z7214,(R u1 Z41 1)⟩,⟨(R u91 Z982 91),(R (R Z4809 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1591 91),Z5800,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,Z6702,Z2695,Z2695⟩⟩,⟨⟨Z455,Z3742,Z7405,Z455⟩,⟨Z1136,Z4957,Z1136,Z1136⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6014 u4 4) u52 52),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2868,(R Z6800 u4 4),Z2868,Z2868⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4016 u8 8) u72 72),Z7673,(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5165 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z6221,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6945,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z784,Z4592,Z784,Z784⟩,⟨(R Z1469 u21 21),Z5494,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2439,Z6449,Z2439,Z2439⟩,⟨Z3247,(R Z7078 u52 52),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3469,(R Z7279 u52 52),(R u65 Z117 65)⟩,⟨Z1029,(R (R Z4838 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1634,Z5850,Z1634,Z1634⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6729 u4 4),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z501,Z3792,(R (R Z7458 u35 35) u99 99),Z501⟩,⟨Z1180,Z5039,Z1180,Z1180⟩,⟨(R u121 Z2100 121),Z6060,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u104 Z2901 104),(R (R (R Z6850 u4 4) u35 35) u99 99),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z709,Z4116,(R (R Z7703 u35 35) u99 99),Z709⟩,⟨Z1352,Z5278,Z1352,Z1352⟩,⟨Z2325,Z6284,Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z6980,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z822,Z4676,Z822,Z822⟩,⟨Z1509,Z5540,Z1509,Z1509⟩,⟨(R u104 Z2481 104),(R (R Z6497 u35 35) u99 99),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3273,Z7116,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3564,Z7314,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1083 85),(R (R Z4873 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1655,(R Z5957 u4 4),Z1655,Z1655⟩,⟨Z2792,(R Z6749 u4 4),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z555 91),Z3840,Z7507,(R u91 Z555 91)⟩,⟨Z1206,(R Z5093 u14 14),Z1206,Z1206⟩,⟨(R Z2166 u108 108),Z6109,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z6879 u4 4) u52 52),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,Z4312,(R (R (R Z7793 u35 35) u52 52) u99 99),Z726⟩,⟨(R u91 Z1382 91),Z5382,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R (R Z6316 u35 35) u99 99),Z2374,Z2374⟩,⟨Z3174,Z7028,Z3174,Z3174⟩⟩,⟨⟨Z896,(R (R Z4743 u8 8) u72 72),Z896,Z896⟩,⟨Z1532,Z5641,Z1532,Z1532⟩,⟨Z2568,(R (R (R Z6588 u35 35) u52 52) u99 99),Z2568,Z2568⟩,⟨Z3293,Z7164,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7196,(R u65 Z21 65)⟩,⟨Z935,(R (R Z4776 u8 8) u72 72),Z935,Z935⟩,⟨(R u27 Z1554 27),Z5749,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2644 u99 99),Z6668,(R Z2644 u99 99),(R Z2644 u99 99)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3633,(R Z7388 u52 52),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1901 101),(R (R (R Z5994 u4 4) u35 35) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2840,(R Z6778 u4 4),Z2840,Z2840⟩⟩,⟨⟨Z618,Z3888,Z7560,Z618⟩,⟨Z1242,(R Z5131 u14 14),Z1242,Z1242⟩,⟨(R u44 Z2236 44),Z6169,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),(R Z6928 u52 52),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4492,Z765,Z765⟩,⟨(R u91 Z1421 91),Z5462,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,(R (R Z6367 u35 35) u99 99),Z2415,Z2415⟩,⟨Z3205,Z7056,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3412,(R Z7234 u52 52),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1000,(R (R Z4813 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u91 Z1598 91),Z5805,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u100 100),Z6710,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z481 u14 14),Z3747,Z7410,(R Z481 u14 14)⟩,⟨Z1140,Z4963,Z1140,Z1140⟩,⟨(R u101 Z1999 101),(R Z6020 u4 4),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u104 Z2888 104),(R Z6805 u4 4),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4032 u8 8) u72 72),Z7677,(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5176 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2294 37),Z6232,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6953,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z800 u14 14),Z4608,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u85 Z1481 85),Z5505,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u44 Z2447 44),(R (R Z6460 u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3260,Z7083,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z175,Z3475,Z7284,Z175⟩,⟨Z1033,(R (R Z4851 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1641,Z5860,Z1641,Z1641⟩,⟨Z2764,(R Z6733 u4 4),Z2764,Z2764⟩⟩,⟨⟨Z508,Z3814,Z7476,Z508⟩,⟨(R u85 Z1186 85),(R Z5066 u14 14),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,Z6080,Z2112,Z2112⟩,⟨(R u104 Z2905 104),(R (R (R Z6854 u4 4) u35 35) u99 99),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z713,(R Z4164 u14 14),(R Z7728 u52 52),Z713⟩,⟨Z1356,Z5327,Z1356,Z1356⟩,⟨(R (R Z2351 u14 14) u38 38),Z6293,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3132 121),Z6990,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4704,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1518,Z5578,Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R Z6517 u52 52),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,Z7126,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z290,Z3577,Z7319,Z290⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4880 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5965 u4 4),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2801,(R (R (R Z6755 u4 4) u35 35) u99 99),Z2801,Z2801⟩⟩,⟨⟨Z565,Z3859,Z7516,Z565⟩,⟨Z1214,(R Z5099 u14 14),Z1214,Z1214⟩,⟨(R (R Z2217 u99 99) u108 108),Z6124,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2939 121),(R Z6883 u4 4),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z733,Z4368,Z7834,Z733⟩,⟨(R u91 Z1387 91),Z5422,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,(R Z6334 u52 52),Z2378,Z2378⟩,⟨Z3181,(R Z7032 u52 52),Z3181,Z3181⟩⟩,⟨⟨Z908,(R (R (R Z4751 u8 8) u14 14) u72 72),Z908,Z908⟩,⟨Z1536,Z5696,Z1536,Z1536⟩,⟨Z2580,(R (R Z6594 u35 35) u99 99),Z2580,Z2580⟩,⟨Z3300,(R Z7168 u52 52),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7201,(R u65 Z26 65)⟩,⟨(R u91 Z964 91),(R (R Z4788 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1566 27),Z5789,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2678,Z6680,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z408 1),Z3641,(R Z7392 u52 52),(R u1 Z408 1)⟩,⟨(R u85 Z1128 85),(R Z4908 u14 14),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6006 u4 4),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2852,(R (R (R Z6784 u4 4) u35 35) u99 99),Z2852,Z2852⟩⟩,⟨⟨(R Z643 u14 14),(R (R (R Z3980 u8 8) u14 14) u72 72),(R (R Z7634 u35 35) u99 99),(R Z643 u14 14)⟩,⟨(R Z1250 u72 72),(R Z5144 u14 14),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6185,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2978 121),Z6932,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4520,Z771,Z771⟩,⟨(R u91 Z1425 91),Z5475,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z6380,Z2430,Z2430⟩,⟨Z3209,Z7065,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,Z7246,(R u65 Z66 65)⟩,⟨Z1016,(R (R Z4819 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1618,Z5813,Z1618,Z1618⟩,⟨(R u101 Z2729 101),(R Z6717 u4 4),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z486,Z3756,(R Z7430 u52 52),Z486⟩,⟨Z1155,Z5022,Z1155,Z1155⟩,⟨(R u104 (R Z2058 u100 100) 104),(R Z6024 u4 4),(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u104 Z2893 104),(R (R Z6825 u4 4) u52 52),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z701,(R (R Z4048 u8 8) u72 72),Z7681,Z701⟩,⟨Z1330,(R Z5188 u14 14),Z1330,Z1330⟩,⟨(R u101 Z2307 101),Z6245,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,Z6957,Z3093,Z3093⟩⟩,⟨⟨Z806,Z4636,Z806,Z806⟩,⟨(R u85 Z1493 85),Z5509,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u104 Z2463 104),(R Z6477 u52 52),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3265,Z7092,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3510,(R Z7289 u52 52),(R (R Z190 u72 72) u100 100)⟩,⟨Z1037,(R (R Z4856 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1647,Z5872,Z1647,Z1647⟩,⟨(R Z2776 u38 38),(R (R (R Z6739 u4 4) u35 35) u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3820,Z7480,(R u27 Z518 27)⟩,⟨(R u85 Z1190 85),(R Z5072 u14 14),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2130 44),(R Z6088 u52 52),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2923 57),(R Z6871 u4 4),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z717,(R Z4184 u14 14),(R (R Z7785 u35 35) u99 99),Z717⟩,⟨(R u27 Z1367 27),Z5340,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2356,Z6304,Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R (R Z7006 u35 35) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4728,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1524 u14 14),Z5596,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2537,(R (R Z6577 u35 35) u99 99),Z2537,Z2537⟩,⟨Z3281,(R (R Z7142 u35 35) u99 99),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3593,(R Z7339 u52 52),(R (R Z297 u69 69) u72 72)⟩,⟨Z1106,(R (R Z4887 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u37 Z1879 37),(R Z5971 u4 4),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2805,(R Z6761 u4 4),Z2805,Z2805⟩⟩,⟨⟨Z593,Z3864,(R (R Z7534 u35 35) u99 99),Z593⟩,⟨(R Z1224 u8 8),(R Z5103 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2224 44),(R (R Z6133 u35 35) u99 99),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2943 121),Z6905,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z749,Z4404,(R Z7839 u52 52),Z749⟩,⟨(R u91 Z1391 91),Z5431,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,Z6342,Z2382,Z2382⟩,⟨Z3192,Z7036,Z3192,Z3192⟩⟩,⟨⟨Z918,(R (R (R Z4756 u8 8) u14 14) u72 72),Z918,Z918⟩,⟨Z1540,Z5722,Z1540,Z1540⟩,⟨Z2589,(R (R Z6599 u35 35) u99 99),Z2589,Z2589⟩,⟨Z3304,Z7172,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,Z7209,(R u65 Z33 65)⟩,⟨(R u91 Z973 91),(R (R Z4802 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1584 91),Z5795,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2686,(R Z6692 u52 52),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z437 65),Z3666,Z7397,(R u65 Z437 65)⟩,⟨Z1132,(R Z4914 u14 14),Z1132,Z1132⟩,⟨Z1958,(R Z6010 u4 4),Z1958,Z1958⟩,⟨Z2858,(R Z6792 u4 4),Z2858,Z2858⟩⟩,⟨⟨Z648,(R (R Z3996 u8 8) u72 72),(R (R (R Z7656 u35 35) u52 52) u99 99),Z648⟩,⟨Z1254,(R Z5159 u14 14),Z1254,Z1254⟩,⟨Z2276,(R (R Z6198 u35 35) u99 99),Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z6940,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,Z4540,Z775,Z775⟩,⟨(R u91 Z1429 91),Z5485,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,Z6384,Z2434,Z2434⟩,⟨Z3233,Z7070,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R (R Z7262 u35 35) u99 99),(R u1 Z99 1)⟩,⟨Z1022,(R (R Z4826 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1623,Z5820,Z1623,Z1623⟩,⟨(R u101 Z2738 101),(R Z6725 u4 4),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z495,Z3784,(R Z7440 u52 52),Z495⟩,⟨(R u85 Z1175 85),Z5028,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R (R Z2062 u72 72) u100 100) 104),Z6044,(R u104 (R (R Z2062 u72 72) u100 100) 104),(R u104 (R (R Z2062 u72 72) u100 100) 104)⟩,⟨(R u104 Z2897 104),(R Z6833 u4 4),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z705,Z4088,(R (R Z7699 u35 35) u99 99),Z705⟩,⟨Z1347,(R Z5192 u14 14),Z1347,Z1347⟩,⟨(R u101 Z2316 101),Z6269,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),Z6976,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z813,Z4656,Z813,Z813⟩,⟨Z1502,Z5521,Z1502,Z1502⟩,⟨Z2471,Z6485,Z2471,Z2471⟩,⟨Z3269,Z7112,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3546,Z7306,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1072 85),(R (R Z4869 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1651,Z5910,Z1651,Z1651⟩,⟨Z2781,(R Z6745 u4 4),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z546 91),Z3830,Z7488,(R u91 Z546 91)⟩,⟨Z1201,(R Z5088 u14 14),Z1201,Z1201⟩,⟨Z2150,Z6098,Z2150,Z2150⟩,⟨(R u121 Z2931 121),(R Z6875 u4 4),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z721,Z4288,(R (R Z7789 u35 35) u99 99),Z721⟩,⟨(R u91 Z1378 91),Z5361,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,Z6308,Z2367,Z2367⟩,⟨Z3155,(R Z7023 u52 52),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4736 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1528,Z5607,Z1528,Z1528⟩,⟨(R u34 Z2558 34),(R (R Z6581 u35 35) u99 99),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3288,Z7160,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3603,(R (R Z7365 u35 35) u99 99),(R Z322 u8 8)⟩,⟨Z1110,(R (R Z4891 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1890 101),(R Z5976 u4 4),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2815,(R Z6767 u4 4),Z2815,Z2815⟩⟩,⟨⟨Z605,Z3874,(R (R Z7538 u35 35) u99 99),Z605⟩,⟨Z1228,(R Z5113 u14 14),Z1228,Z1228⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6148,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2948 57),Z6914,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z754,Z4436,(R Z7843 u52 52),Z754⟩,⟨(R u27 Z1395 27),Z5441,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,Z6353,Z2398,Z2398⟩,⟨Z3197,Z7042,Z3197,Z3197⟩⟩,⟨⟨Z926,(R (R (R Z4761 u8 8) u14 14) u72 72),Z926,Z926⟩,⟨Z1545,Z5734,Z1545,Z1545⟩,⟨(R Z2593 u98 98),(R Z6657 u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3308,Z7182,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3314,Z7190,(R u1 Z9 1)⟩,⟨Z932,(R (R (R Z4767 u8 8) u14 14) u72 72),Z932,Z932⟩,⟨Z1550,Z5746,Z1550,Z1550⟩,⟨Z2627,Z6663,Z2627,Z2627⟩⟩,⟨⟨Z346,Z3616,(R Z7384 u52 52),Z346⟩,⟨Z1115,(R (R Z4900 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1896 101),(R Z5986 u4 4),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2831,(R (R Z6775 u4 4) u52 52),Z2831,Z2831⟩⟩,⟨⟨(R Z615 u108 108),Z3882,Z7556,(R Z615 u108 108)⟩,⟨Z1236,(R Z5126 u14 14),Z1236,Z1236⟩,⟨(R u44 Z2233 44),Z6162,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2953 57),Z6921,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,Z4468,(R Z7850 u52 52),Z760⟩,⟨(R u27 Z1400 27),Z5458,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,Z6359,Z2411,Z2411⟩,⟨Z3202,Z7051,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3386,(R (R Z7229 u35 35) u99 99),(R u34 (R u1 Z42 1) 34)⟩,⟨Z985,(R (R Z4810 u8 8) u72 72),Z985,Z985⟩,⟨(R u91 Z1592 91),Z5801,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2696 u100 100),Z6704,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z459,Z3743,Z7406,Z459⟩,⟨Z1137,Z4958,Z1137,Z1137⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6015 u4 4) u52 52),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2874,(R Z6801 u4 4),Z2874,Z2874⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4020 u8 8) u72 72),(R Z7674 u52 52),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5171 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2287 37),Z6223,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6947,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z796,Z4596,Z796,Z796⟩,⟨(R Z1472 u21 21),Z5496,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u44 Z2441 44),Z6450,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3257,Z7079,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,Z7280,(R u65 Z125 65)⟩,⟨Z1030,(R (R Z4840 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1635,Z5851,Z1635,Z1635⟩,⟨Z2753,(R Z6730 u4 4),Z2753,Z2753⟩⟩,⟨⟨Z504,Z3810,(R (R Z7459 u35 35) u99 99),Z504⟩,⟨Z1181,Z5051,Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R (R Z6066 u35 35) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2902 104),(R (R (R Z6851 u4 4) u35 35) u99 99),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z710,Z4120,(R (R Z7704 u35 35) u99 99),Z710⟩,⟨Z1353,Z5281,Z1353,Z1353⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,⟨(R u57 Z3111 57),(R (R Z6983 u35 35) u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z824 u72 72),Z4680,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1511,Z5552,Z1511,Z1511⟩,⟨(R Z2484 u108 108),(R (R Z6500 u35 35) u99 99),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3274,(R (R Z7119 u35 35) u99 99),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3568,Z7315,(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1086 85),(R (R Z4875 u8 8) u72 72),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1656,(R Z5958 u4 4),Z1656,Z1656⟩,⟨Z2794,(R Z6750 u4 4),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z557 91),Z3841,Z7509,(R u91 Z557 91)⟩,⟨Z1208,(R Z5094 u14 14),Z1208,Z1208⟩,⟨(R (R Z2167 u98 98) u108 108),Z6113,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z6880 u4 4) u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z728,Z4328,(R (R Z7794 u35 35) u99 99),Z728⟩,⟨(R u91 Z1383 91),Z5383,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2375,Z6325,Z2375,Z2375⟩,⟨Z3178,Z7029,Z3178,Z3178⟩⟩,⟨⟨Z898,(R (R Z4744 u8 8) u72 72),Z898,Z898⟩,⟨Z1533,Z5660,Z1533,Z1533⟩,⟨Z2571,(R (R Z6590 u35 35) u99 99),Z2571,Z2571⟩,⟨Z3294,Z7165,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7198 u52 52),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R (R Z4777 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u99 99),Z6672,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3635,Z7389,(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),(R Z4904 u14 14),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R (R Z5995 u4 4) u35 35) u99 99),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2841,(R Z6779 u4 4),Z2841,Z2841⟩⟩,⟨⟨(R Z639 u14 14),Z3890,(R Z7562 u52 52),(R Z639 u14 14)⟩,⟨Z1245,(R Z5134 u14 14),Z1245,Z1245⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6177,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2975 121),Z6929,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4500,Z766,Z766⟩,⟨(R u91 Z1422 91),Z5463,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R (R Z6368 u35 35) u99 99),Z2418,Z2418⟩,⟨Z3206,Z7057,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,Z7235,(R u65 Z62 65)⟩,⟨(R Z1011 u52 52),(R (R Z4814 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1606,Z5806,Z1606,Z1606⟩,⟨Z2700,(R Z6714 u4 4),Z2700,Z2700⟩⟩,⟨⟨(R Z482 u14 14),Z3749,(R (R Z7425 u35 35) u99 99),(R Z482 u14 14)⟩,⟨Z1141,Z5003,Z1141,Z1141⟩,⟨(R u101 Z2000 101),(R Z6021 u4 4),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2890,(R (R (R Z6820 u4 4) u35 35) u99 99),Z2890,Z2890⟩⟩,⟨⟨Z698,(R (R Z4036 u8 8) u72 72),(R Z7678 u52 52),Z698⟩,⟨Z1307,(R Z5177 u14 14),Z1307,Z1307⟩,⟨(R u37 Z2296 37),Z6237,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3052,Z6954,Z3052,Z3052⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4616,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u85 Z1482 85),Z5506,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2448 44),Z6469,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3262,(R (R Z7086 u35 35) u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z181,Z3495,Z7285,Z181⟩,⟨Z1034,(R (R Z4852 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1642,Z5869,Z1642,Z1642⟩,⟨Z2766,(R Z6734 u4 4),Z2766,Z2766⟩⟩,⟨⟨Z509,Z3816,Z7477,Z509⟩,⟨(R u85 Z1187 85),(R Z5069 u14 14),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2117,Z6082,Z2117,Z2117⟩,⟨Z2907,(R (R (R Z6855 u4 4) u35 35) u99 99),Z2907,Z2907⟩⟩,⟨⟨Z714,(R Z4168 u14 14),(R (R Z7782 u35 35) u99 99),Z714⟩,⟨Z1357,Z5329,Z1357,Z1357⟩,⟨(R (R Z2353 u14 14) u38 38),Z6294,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7003 u35 35) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4716,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1521 u14 14),Z5579,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u121 Z2519 121),(R Z6518 u52 52),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3278,(R (R Z7139 u35 35) u99 99),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3579,(R (R Z7334 u35 35) u99 99),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4882 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5967 u4 4),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2802,(R Z6758 u4 4),Z2802,Z2802⟩⟩,⟨⟨(R u44 Z578 44),Z3860,(R Z7518 u52 52),(R u44 Z578 44)⟩,⟨Z1216,(R Z5100 u14 14),Z1216,Z1216⟩,⟨(R Z2219 u108 108),Z6125,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z6892 u35 35) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z739,Z4388,Z7835,Z739⟩,⟨(R u91 Z1388 91),Z5424,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,(R Z6336 u52 52),Z2379,Z2379⟩,⟨Z3186,(R Z7033 u52 52),Z3186,Z3186⟩⟩,⟨⟨Z910,(R (R (R Z4753 u8 8) u14 14) u72 72),Z910,Z910⟩,⟨Z1537,Z5717,Z1537,Z1537⟩,⟨Z2582,(R (R Z6596 u35 35) u99 99),Z2582,Z2582⟩,⟨Z3301,(R Z7169 u52 52),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,Z7203,(R u65 Z27 65)⟩,⟨(R u91 Z967 91),(R (R Z4790 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1571 27),Z5790,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2680,Z6682,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R Z7393 u52 52),(R u1 Z411 1)⟩,⟨(R u85 Z1129 85),(R Z4910 u14 14),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1939 101),(R Z6007 u4 4),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2853,(R Z6787 u4 4),Z2853,Z2853⟩⟩,⟨⟨Z644,(R (R Z3984 u8 8) u72 72),Z7640,Z644⟩,⟨(R Z1251 u72 72),(R Z5146 u14 14),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6188,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,Z4524,Z772,Z772⟩,⟨(R u91 Z1426 91),Z5477,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z6381,Z2431,Z2431⟩,⟨Z3210,Z7066,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,(R (R Z7259 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z1018,(R (R Z4820 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1620,Z5814,Z1620,Z1620⟩,⟨(R u101 Z2732 101),(R Z6719 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z488,Z3757,Z7431,Z488⟩,⟨Z1156,Z5025,Z1156,Z1156⟩,⟨(R u104 (R (R Z2059 u72 72) u100 100) 104),(R Z6026 u4 4),(R u104 (R (R Z2059 u72 72) u100 100) 104),(R u104 (R (R Z2059 u72 72) u100 100) 104)⟩,⟨Z2894,(R Z6826 u4 4),Z2894,Z2894⟩⟩,⟨⟨Z702,Z4060,(R Z7682 u52 52),Z702⟩,⟨Z1331,(R Z5189 u14 14),Z1331,Z1331⟩,⟨(R u101 Z2310 101),Z6249,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,Z6958,Z3096,Z3096⟩⟩,⟨⟨Z807,Z4644,Z807,Z807⟩,⟨Z1496,Z5510,Z1496,Z1496⟩,⟨Z2465,(R Z6478 u52 52),Z2465,Z2465⟩,⟨Z3266,Z7093,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3512,Z7290,(R Z191 u100 100)⟩,⟨Z1040,(R (R Z4857 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1648,Z5882,Z1648,Z1648⟩,⟨(R Z2777 u38 38),(R Z6742 u4 4),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3823,(R Z7483 u52 52),(R u27 Z522 27)⟩,⟨Z1193,(R Z5074 u14 14),Z1193,Z1193⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6090,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u57 Z2925 57),(R Z6872 u4 4),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z718,Z4228,(R (R Z7786 u35 35) u99 99),Z718⟩,⟨(R u27 Z1368 27),Z5341,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2358,Z6305,Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R (R Z7007 u35 35) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4732,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1525 u14 14),Z5601,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2541,(R (R Z6578 u35 35) u99 99),Z2541,Z2541⟩,⟨Z3282,(R (R Z7143 u35 35) u99 99),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3596,Z7347,(R Z298 u69 69)⟩,⟨Z1107,(R (R Z4888 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1885 37),(R Z5973 u4 4),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,(R Z6762 u4 4),Z2806,Z2806⟩⟩,⟨⟨Z596,Z3866,(R (R (R Z7535 u35 35) u52 52) u99 99),Z596⟩,⟨(R Z1225 u8 8),(R Z5104 u14 14),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6136 u35 35) u99 99),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2944 121),(R (R Z6908 u35 35) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z751,Z4408,Z7840,Z751⟩,⟨(R u91 Z1392 91),Z5432,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,Z6344,Z2388,Z2388⟩,⟨Z3193,Z7037,Z3193,Z3193⟩⟩,⟨⟨Z920,(R (R (R Z4757 u8 8) u14 14) u72 72),Z920,Z920⟩,⟨Z1541,Z5723,Z1541,Z1541⟩,⟨(R Z2590 u98 98),(R (R Z6600 u35 35) u99 99),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3305,Z7174,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,Z7210,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z977 91),(R (R Z4804 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1585 91),Z5796,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2688,(R Z6694 u52 52),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z441 65),Z3668,Z7399,(R u65 Z441 65)⟩,⟨Z1133,(R Z4918 u14 14),Z1133,Z1133⟩,⟨(R u37 Z1972 37),(R Z6011 u4 4),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2859,(R Z6794 u4 4),Z2859,Z2859⟩⟩,⟨⟨Z654,(R (R Z4000 u8 8) u72 72),(R (R Z7657 u35 35) u99 99),Z654⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5161 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6199 u35 35) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6942 u52 52),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z776,Z4544,Z776,Z776⟩,⟨(R u91 Z1430 91),Z5488,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,⟨Z3234,Z7071,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3449,(R (R Z7263 u35 35) u99 99),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z4827 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1626,Z5822,Z1626,Z1626⟩,⟨(R u101 Z2740 101),(R Z6726 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z497,Z3786,(R (R Z7455 u35 35) u99 99),Z497⟩,⟨(R u85 Z1176 85),Z5029,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u100 100) 104),Z6046,(R u104 (R (R Z2063 u72 72) u100 100) 104),(R u104 (R (R Z2063 u72 72) u100 100) 104)⟩,⟨Z2898,(R Z6834 u4 4),Z2898,Z2898⟩⟩,⟨⟨Z706,Z4096,(R (R Z7700 u35 35) u99 99),Z706⟩,⟨Z1348,Z5211,Z1348,Z1348⟩,⟨(R u101 Z2317 101),Z6272,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),Z6977,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z815,Z4660,Z815,Z815⟩,⟨Z1504,Z5529,Z1504,Z1504⟩,⟨(R u104 Z2475 104),Z6486,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3270,Z7113,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3548,Z7308,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1073 85),(R (R Z4870 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1652,(R (R Z5918 u35 35) u99 99),Z1652,Z1652⟩,⟨Z2784,(R Z6746 u4 4),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z548 91),Z3833,Z7501,(R u91 Z548 91)⟩,⟨Z1202,(R Z5089 u14 14),Z1202,Z1202⟩,⟨Z2162,Z6100,Z2162,Z2162⟩,⟨(R u121 Z2932 121),(R Z6876 u4 4),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z722,Z4292,(R (R Z7790 u35 35) u99 99),Z722⟩,⟨(R u91 Z1379 91),Z5370,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R (R Z6313 u35 35) u99 99),Z2368,Z2368⟩,⟨Z3158,Z7024,Z3158,Z3158⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4737 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1529,Z5617,Z1529,Z1529⟩,⟨(R u34 Z2560 34),(R (R (R Z6585 u35 35) u52 52) u99 99),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3290,Z7161,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3604,(R (R (R Z7366 u35 35) u52 52) u99 99),(R Z323 u8 8)⟩,⟨Z1111,(R (R Z4892 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1891 101),(R Z5981 u4 4),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,(R Z6768 u4 4),Z2824,Z2824⟩⟩,⟨⟨Z608,Z3875,Z7552,Z608⟩,⟨Z1229,(R Z5115 u14 14),Z1229,Z1229⟩,⟨(R u44 Z2229 44),Z6149,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2949 57),Z6915,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z755,Z4440,(R Z7845 u52 52),Z755⟩,⟨(R u27 Z1396 27),Z5443,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨Z3198,(R (R Z7044 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨Z927,(R (R (R Z4762 u8 8) u14 14) u72 72),Z927,Z927⟩,⟨Z1546,Z5735,Z1546,Z1546⟩,⟨Z2594,(R Z6658 u52 52),Z2594,Z2594⟩,⟨Z3309,(R Z7184 u52 52),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3315,Z7191,(R (R u1 Z18 1) u33 33)⟩,⟨Z933,(R (R Z4770 u8 8) u72 72),Z933,Z933⟩,⟨Z1551,Z5747,Z1551,Z1551⟩,⟨(R Z2641 u99 99),Z6664,(R Z2641 u99 99),(R Z2641 u99 99)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3620,Z7385,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1898 101),(R Z5987 u4 4),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2834,(R Z6776 u4 4),Z2834,Z2834⟩⟩,⟨⟨(R Z616 u108 108),Z3883,Z7558,(R Z616 u108 108)⟩,⟨Z1238,(R Z5127 u14 14),Z1238,Z1238⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6165,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2955 57),(R (R Z6923 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4480,Z7852,Z761⟩,⟨(R u27 Z1401 27),Z5460,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2412,(R (R Z6365 u35 35) u99 99),Z2412,Z2412⟩,⟨Z3203,Z7052,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,Z7232,(R u1 Z43 1)⟩,⟨Z989,(R (R Z4811 u8 8) u72 72),Z989,Z989⟩,⟨(R u91 Z1596 91),Z5803,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2697 u100 100),Z6706,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z475,Z3745,(R Z7407 u52 52),Z475⟩,⟨Z1138,Z4959,Z1138,Z1138⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6016 u4 4) u52 52),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6803 u4 4),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4024 u8 8) u72 72),Z7675,(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5174 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2290 37),Z6226,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6948,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4600,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u85 Z1475 85),Z5498,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2442 44),(R (R Z6457 u35 35) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3258,Z7080,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,Z7281,(R u65 Z126 65)⟩,⟨Z1031,(R (R Z4847 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1636,Z5852,Z1636,Z1636⟩,⟨Z2758,(R Z6731 u4 4),Z2758,Z2758⟩⟩,⟨⟨Z506,Z3811,(R (R Z7460 u35 35) u99 99),Z506⟩,⟨Z1183,(R Z5058 u14 14),Z1183,Z1183⟩,⟨(R u121 Z2106 121),(R (R Z6068 u35 35) u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2903,(R (R (R (R Z6852 u4 4) u35 35) u52 52) u99 99),Z2903,Z2903⟩⟩,⟨⟨Z711,(R Z4132 u14 14),(R Z7719 u52 52),Z711⟩,⟨Z1354,Z5294,Z1354,Z1354⟩,⟨Z2341,Z6288,Z2341,Z2341⟩,⟨(R u57 Z3112 57),Z6986,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4688,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1513,Z5556,Z1513,Z1513⟩,⟨(R u57 Z2490 57),Z6509,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3275,Z7122,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3572,Z7317,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4876 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1657,(R Z5962 u4 4),Z1657,Z1657⟩,⟨Z2796,(R Z6752 u4 4),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z558 91),Z3854,Z7510,(R u91 Z558 91)⟩,⟨Z1210,(R Z5095 u14 14),Z1210,Z1210⟩,⟨(R Z2168 u98 98),Z6114,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2937 121),(R Z6881 u4 4),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z729,Z4336,(R (R Z7795 u35 35) u99 99),Z729⟩,⟨(R u91 Z1384 91),Z5390,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,Z6328,Z2376,Z2376⟩,⟨Z3179,Z7030,Z3179,Z3179⟩⟩,⟨⟨Z901,(R (R Z4745 u8 8) u72 72),Z901,Z901⟩,⟨Z1534,Z5661,Z1534,Z1534⟩,⟨Z2574,(R (R Z6592 u35 35) u99 99),Z2574,Z2574⟩,⟨Z3295,Z7166,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,Z7199,(R u65 Z23 65)⟩,⟨(R u27 Z945 27),(R (R Z4783 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1559 27),Z5751,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2675,(R Z6673 u52 52),Z2675,Z2675⟩⟩,⟨⟨(R Z352 u69 69),Z3637,Z7390,(R Z352 u69 69)⟩,⟨(R u85 Z1126 85),(R Z4906 u14 14),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R (R Z5996 u4 4) u35 35) u99 99),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2847,(R Z6781 u4 4),Z2847,Z2847⟩⟩,⟨⟨(R Z640 u14 14),Z3891,(R Z7563 u52 52),(R Z640 u14 14)⟩,⟨(R Z1248 u72 72),(R Z5136 u14 14),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6178,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2976 121),Z6930,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4508,Z768,Z768⟩,⟨(R u91 Z1423 91),Z5473,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,Z6377,Z2424,Z2424⟩,⟨Z3207,(R (R Z7059 u35 35) u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,(R (R Z7239 u35 35) u99 99),(R u65 Z63 65)⟩,⟨(R (R Z1013 u4 4) u52 52),(R (R Z4815 u8 8) u72 72),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1614,Z5811,Z1614,Z1614⟩,⟨(R u37 Z2703 37),(R Z6715 u4 4),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z484 u14 14),Z3750,Z7428,(R Z484 u14 14)⟩,⟨Z1147,Z5005,Z1147,Z1147⟩,⟨(R u104 Z2045 104),(R Z6022 u4 4),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u104 Z2891 104),(R Z6823 u4 4),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z699,(R (R Z4040 u8 8) u72 72),Z7679,Z699⟩,⟨Z1324,(R Z5180 u14 14),Z1324,Z1324⟩,⟨Z2299,Z6238,Z2299,Z2299⟩,⟨(R Z3074 u52 52),(R Z6955 u52 52),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4620,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1483,Z5507,Z1483,Z1483⟩,⟨Z2451,Z6472,Z2451,Z2451⟩,⟨Z3263,Z7089,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3508,(R Z7287 u52 52),(R Z188 u72 72)⟩,⟨Z1035,(R (R Z4854 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1644,Z5870,Z1644,Z1644⟩,⟨Z2771,(R Z6736 u4 4),Z2771,Z2771⟩⟩,⟨⟨Z510,Z3817,Z7478,Z510⟩,⟨(R u85 Z1188 85),(R Z5070 u14 14),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6084,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u57 Z2915 57),(R Z6869 u4 4),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z715,(R Z4176 u14 14),(R (R (R Z7783 u35 35) u52 52) u99 99),Z715⟩,⟨Z1358,Z5337,Z1358,Z1358⟩,⟨(R (R Z2354 u14 14) u38 38),Z6296,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7004 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4720,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1522,Z5584,Z1522,Z1522⟩,⟨(R u121 Z2523 121),(R Z6520 u52 52),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3279,(R (R Z7140 u35 35) u99 99),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3589,Z7337,(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4883 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z5968 u4 4),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2803,(R Z6759 u4 4),Z2803,Z2803⟩⟩,⟨⟨(R u44 Z584 44),Z3861,Z7519,(R u44 Z584 44)⟩,⟨Z1219,(R Z5101 u14 14),Z1219,Z1219⟩,⟨(R (R Z2220 u99 99) u108 108),Z6126,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2941 121),Z6895,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z742,Z4396,(R Z7837 u52 52),Z742⟩,⟨(R u91 Z1389 91),Z5425,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,Z6338,Z2380,Z2380⟩,⟨Z3187,Z7034,Z3187,Z3187⟩⟩,⟨⟨Z911,(R (R (R Z4754 u8 8) u14 14) u72 72),Z911,Z911⟩,⟨Z1538,Z5718,Z1538,Z1538⟩,⟨Z2585,(R (R Z6597 u35 35) u99 99),Z2585,Z2585⟩,⟨Z3302,Z7170,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,Z7204,(R u65 Z31 65)⟩,⟨(R u91 Z970 91),(R (R Z4795 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1572 27),Z5793,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2682,Z6688,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z415 1),Z3663,(R Z7394 u52 52),(R u1 Z415 1)⟩,⟨(R u85 Z1130 85),(R Z4912 u14 14),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1940 101),(R Z6008 u4 4),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2855,(R Z6788 u4 4),Z2855,Z2855⟩⟩,⟨⟨Z645,(R (R Z3988 u8 8) u72 72),(R (R Z7654 u35 35) u99 99),Z645⟩,⟨(R Z1252 u72 72),(R Z5157 u14 14),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2242 44),Z6192,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2980 121),Z6935,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,Z4528,Z773,Z773⟩,⟨(R u91 Z1427 91),Z5478,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z6382,Z2432,Z2432⟩,⟨Z3211,Z7067,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,(R (R Z7260 u35 35) u99 99),(R u65 Z69 65)⟩,⟨Z1019,(R (R Z4822 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1621,Z5815,Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R Z6720 u4 4),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z491,Z3763,(R (R Z7435 u35 35) u99 99),Z491⟩,⟨Z1158,Z5026,Z1158,Z1158⟩,⟨(R u104 (R (R Z2060 u72 72) u100 100) 104),Z6032,(R u104 (R (R Z2060 u72 72) u100 100) 104),(R u104 (R (R Z2060 u72 72) u100 100) 104)⟩,⟨(R u104 Z2895 104),(R Z6827 u4 4),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z703,Z4064,(R Z7683 u52 52),Z703⟩,⟨Z1344,(R Z5190 u14 14),Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z6251,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),Z6971,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z809,Z4648,Z809,Z809⟩,⟨Z1500,Z5518,Z1500,Z1500⟩,⟨(R u104 Z2469 104),Z6482,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3267,Z7094,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3515,Z7292,(R (R Z192 u72 72) u100 100)⟩,⟨(R u85 Z1069 85),(R (R Z4858 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1649,Z5894,Z1649,Z1649⟩,⟨(R Z2778 u38 38),(R Z6743 u4 4),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3824,(R Z7485 u52 52),(R u91 Z541 91)⟩,⟨Z1194,(R Z5077 u14 14),Z1194,Z1194⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6092,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u57 Z2929 57),(R Z6873 u4 4),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z719,Z4240,(R (R (R Z7787 u35 35) u52 52) u99 99),Z719⟩,⟨(R u27 Z1369 27),Z5350,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2359,Z6306,Z2359,Z2359⟩,⟨(R u121 Z3144 121),(R (R Z7008 u35 35) u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4733 u8 8) u14 14) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1526 u14 14),Z5605,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u34 Z2547 34),(R (R Z6579 u35 35) u99 99),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3283,(R (R Z7144 u35 35) u99 99),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z300,Z3599,Z7351,Z300⟩,⟨Z1108,(R (R Z4889 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5974 u4 4),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2810,(R Z6763 u4 4),Z2810,Z2810⟩⟩,⟨⟨Z602,Z3868,(R (R Z7536 u35 35) u99 99),Z602⟩,⟨(R Z1226 u8 8),(R Z5106 u14 14),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2226 44),Z6145,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2945 121),Z6911,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z752,Z4420,Z7841,Z752⟩,⟨(R u91 Z1393 91),Z5436,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,Z6345,Z2389,Z2389⟩,⟨Z3194,Z7038,Z3194,Z3194⟩⟩,⟨⟨Z921,(R (R (R Z4759 u8 8) u14 14) u72 72),Z921,Z921⟩,⟨Z1543,Z5724,Z1543,Z1543⟩,⟨(R Z2591 u98 98),Z6654,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3306,Z7176,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z7212,Z35⟩,⟨(R u91 Z979 91),(R (R Z4806 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1586 91),Z5798,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2691,(R Z6696 u52 52),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z443 65),Z3670,Z7400,(R u65 Z443 65)⟩,⟨Z1134,Z4952,Z1134,Z1134⟩,⟨(R u37 Z1973 37),(R Z6012 u4 4),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2861,(R Z6795 u4 4),Z2861,Z2861⟩⟩,⟨⟨Z656,(R (R Z4004 u8 8) u72 72),(R (R Z7658 u35 35) u99 99),Z656⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5162 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),Z6210,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6943,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z777,Z4548,Z777,Z777⟩,⟨Z1447,Z5490,Z1447,Z1447⟩,⟨(R u44 Z2436 44),Z6398,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,(R (R Z7073 u35 35) u99 99),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R (R Z7264 u35 35) u99 99),(R u65 Z115 65)⟩,⟨Z1027,(R (R Z4829 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1627,Z5832,Z1627,Z1627⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6727 u4 4) u52 52),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z498,Z3787,(R (R Z7456 u35 35) u99 99),Z498⟩,⟨(R u85 Z1177 85),Z5032,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2093 121),Z6054,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2899 104),(R (R Z6835 u4 4) u52 52),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z707,Z4100,(R (R (R Z7701 u35 35) u52 52) u99 99),Z707⟩,⟨Z1350,Z5215,Z1350,Z1350⟩,⟨(R u101 Z2320 101),Z6274,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R Z6978 u52 52),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z816,Z4668,Z816,Z816⟩,⟨Z1505,Z5530,Z1505,Z1505⟩,⟨(R u104 Z2476 104),Z6488,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3271,(R Z7114 u52 52),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3550,Z7309,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1077 85),(R (R Z4871 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1653,(R Z5954 u4 4),Z1653,Z1653⟩,⟨Z2788,(R Z6747 u4 4),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z550 91),Z3837,(R (R Z7503 u35 35) u99 99),(R u91 Z550 91)⟩,⟨Z1203,(R Z5090 u14 14),Z1203,Z1203⟩,⟨(R (R Z2164 u98 98) u108 108),Z6101,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R Z6877 u4 4),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z723,Z4300,(R (R (R Z7791 u35 35) u52 52) u99 99),Z723⟩,⟨(R u91 Z1380 91),Z5371,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,(R (R Z6314 u35 35) u99 99),Z2369,Z2369⟩,⟨Z3172,Z7025,Z3172,Z3172⟩⟩,⟨⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨Z1530,Z5618,Z1530,Z1530⟩,⟨(R u34 Z2561 34),(R (R (R Z6586 u35 35) u52 52) u99 99),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3291,Z7162,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3613,(R (R Z7367 u35 35) u99 99),(R Z324 u8 8)⟩,⟨Z1112,(R (R Z4893 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1892 101),(R Z5982 u4 4),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2827,(R (R (R Z6770 u4 4) u35 35) u99 99),Z2827,Z2827⟩⟩,⟨⟨Z612,Z3876,(R Z7553 u52 52),Z612⟩,⟨Z1231,(R Z5116 u14 14),Z1231,Z1231⟩,⟨(R u44 Z2230 44),(R Z6153 u52 52),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2950 57),Z6916,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z757,Z4444,Z7846,Z757⟩,⟨(R u27 Z1397 27),Z5452,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,Z6356,Z2404,Z2404⟩,⟨Z3199,Z7047,Z3199,Z3199⟩⟩,⟨⟨Z929,(R (R (R Z4764 u8 8) u14 14) u72 72),Z929,Z929⟩,⟨Z1547,Z5736,Z1547,Z1547⟩,⟨(R Z2616 u52 52),(R Z6660 u52 52),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3310,Z7185,Z3310,Z3310⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34818 ok34818)
