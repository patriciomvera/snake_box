import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s27243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 105563585773596) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 1144031961552912470) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029942616135) (lf 118757188632596) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900803497552822404) (lf 3293511) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318121824393) (lf 139651399532616) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468220762355195910) (lf 1044933530578911264) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 138554371817700) (lf 13959987236) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 1143997876692451352) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098997070630109332) (lf 93467615510536) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443547829) (lf 15973613678) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638235) (lf 1035935128759353396) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 9150620980841263448104) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 129757942481000) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711701987074490430))) (node (node (node (lf 1204363) (lf 3293467) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 139648580960286) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575611) (lf 806234502379896840) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243913) (lf 936845489851465754) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 148437157003279) (lf 3391845) (lf 148437157003279) (lf 148437157003279)) (node (lf 8560118005452542083208) (lf 5829873772398985314328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 118761215909976) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017663150) (lf 999913477894815786) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84628054252196339615170568) (lf 1597552) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11879694504) (lf 85769423519772) (lf 11879694504) (lf 11879694504)) (node (lf 9076770979996205891734) (lf 1044949471886901256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643491687329514818043960) (lf 15839592552) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 34636831121435) (lf 1144024269602144328) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622825) (lf 1135009369000722476) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 8191075022739054264334) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808625))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 810740302977712260) (lf 12080021548) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 96716463925156082222497824) (lf 135802974732358) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807456308923179341512744) (lf 936838893184253984) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578863022218) (lf 1143997876691894296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 972891882211819656) (lf 2023660) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056437) (lf 122057602613296) (lf 2056437) (lf 2056437))) (node (node (lf 119309428007049) (lf 107212853051420) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426767385) (lf 10738565152) (lf 66526426767385) (lf 66526426767385)) (lf 8389615675)) (node (node (lf 122606218043535) (lf 1135030264486920288) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911211163) (lf 900822187572265018) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490641) (lf 129756331884558) (lf 141302345490641) (lf 141302345490641)) (lf 141304359002337))) (node (node (node (lf 11208351879) (lf 3178813) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 1112492471583473678) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117020816129196200) (lf 118757993938976) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015240155279) (lf 9298113859841822457880) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 129751768432648) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 1044949476047650886) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194837147) (lf 878300894658461736) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 864783494948585512) (lf 1564857) (lf 1564857)) (node (lf 136904298930377) (lf 999907978323411014) (lf 136904298930377) (lf 136904298930377)) (lf 141304224768189)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 9150611991234194735176) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772442787) (lf 90169885884436) (lf 15772442787) (lf 15772442787)) (lf 3227907)))) (node (node (node (node (lf 286727) (lf 3195157) (lf 286727) (lf 286727)) (node (lf 8265006124671624773784) (lf 123155772080156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 9150621013826612281444) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526599) (lf 127553281785876) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900812294652502148) (lf 3277145) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318121808009) (lf 136353669906516) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007083520135) (lf 972875936809287716) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856897071) (lf 1062968270321811492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429708439) (lf 12886040640) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 7822131141761518780444) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 7969786148149640167432) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040503) (lf 122060286967896) (lf 1040503) (lf 1040503))) (node (node (lf 88521223348365) (lf 1144021519816441908) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705081) (lf 1144006672785473576) (lf 8120705081) (lf 8120705081)) (node (lf 1576312652513853470) (lf 6051198666989325418510) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 141304358756543))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 972875934930239496) (lf 12819325103) (lf 12819325103)) (node (lf 57731273269289) (lf 13959905306) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95667109314694) (lf 3178857) (lf 95667109314694) (lf 95667109314694)) (node (lf 32438747504683) (lf 7379454317788934766616) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 2023632) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 118758665027626) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954929289) (lf 16913031292) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 9297969746852769595420) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 1062968268442763272) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238713) (lf 17181802624) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915343) (lf 116561319690324) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638710399003) (lf 954873077803057196) (lf 34638710399003) (lf 34638710399003)) (node (lf 1144037465621446814) (lf 6936714440123032567822) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023743041))) (node (node (node (lf 738671712145571973) (lf 3244337) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1026919682161262724) (lf 15033172012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96718788228421268019740704) (lf 1466508) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608659657) (lf 7305703374689027883040) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538124898341) (lf 810731503327019032) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794243) (lf 129757271711838) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 140749300564016) (lf 2056439) (lf 2056439))) (node (node (lf 7969822186296669536392) (lf 954848892238331932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 134702859460773) (lf 810740295393443880) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709622509781) (lf 114360216289316) (lf 123709622509781) (lf 123709622509781)) (lf 16980599003)) (node (node (lf 8191210140627843104918) (lf 1135032463510175844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227824150620029082) (lf 9371900858127027437632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 127552879132686) (lf 123709622460577) (lf 123709622460577)) (lf 141304358772929))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 105565599039546) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933595480224) (lf 114361222987796) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 127554087092256) (lf 16846266603) (lf 16846266603))) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384971431) (lf 9150548914451132366872) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 81372987424776) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1062968272603512902) (lf 8389566565) (lf 8389566565))) (node (node (lf 6862900449933387776138) (lf 1135014319756378152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564851) (lf 8265042157312772997160) (lf 1564851) (lf 1564851)) (node (lf 9150593986187843240136) (lf 15839395980) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 141304224653501)) (node (node (lf 87046201075363972919820312) (lf 105563317338136) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 1144024264971518024) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604255219359170596) (lf 936842190913880084) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 9372063008604333998182) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 8560289130689348747284) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 3277151) (lf 1400971) (lf 1400971)) (node (lf 128104447385737) (lf 139653010145376) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 16577282090) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1648386740367253550) (lf 15839035428) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 18143619768329) (lf 14362435670) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446953) (lf 756690502258327580) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748167) (lf 936857583271591944) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089207) (lf 140751984918616) (lf 2089207) (lf 2089207))) (node (node (lf 720662262378037388) (lf 1008913531800387648) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 864786790262095916) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 81373390077966) (lf 140202833862875) (lf 140202833862875)) (lf 9445881521099733975230))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 98415821291534) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738633) (lf 118757591285786) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (node (lf 1342104577746755618) (lf 756688307798474776) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 128107668906183) (lf 140751448465536) (lf 128107668906183) (lf 128107668906183)) (node (lf 13577380161132323209264) (lf 15839084586) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 101715631349909) (lf 878300893584719896) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 130851011411976) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956054201) (lf 1153051262549229672) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521357582479) (lf 1008923977362178134) (lf 88521357582479) (lf 88521357582479)) (node (lf 67623924883483) (lf 1144037459110920236) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332690018337) (lf 93468018163726) (lf 53332690018337) (lf 53332690018337)) (lf 70926889525345))) (node (node (node (lf 2617319431) (lf 3473717) (lf 2617319431) (lf 2617319431)) (node (lf 6912548903) (lf 16643981356) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 127555362455656) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608430249) (lf 8191147090228696973344) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 61026184060971) (lf 8265006119719660945432) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925259) (lf 1153049059969204328) (lf 1925259) (lf 1925259)) (node (lf 2056419) (lf 118759872987196) (lf 2056419) (lf 2056419))) (node (node (lf 32437673631771) (lf 85771236016156) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759956) (lf 92366493286440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 999892585160622122) (lf 136904298930391) (lf 136904298930391)) (lf 17114816699)) (node (node (lf 1318945) (lf 1135033563021803622) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 1116998268758130752) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564909216) (lf 936833394820726804) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141303956119745))) (node (node (node (lf 9740205143286557491204) (lf 3178821) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 89464347826477860678582308) (lf 12885819456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1728707) (lf 16577101844) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1062971568588308512) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 13087506460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131404458745999) (lf 8486529178191163850776) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933397) (lf 84671522357256) (lf 5704933397) (lf 5704933397)) (node (lf 16980582645) (lf 130855172161606) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 125357412614188) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 9150485872852442087464) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 129756868739160) (lf 14967070931) (lf 14967070931)) (lf 1153060609606910140)) (node (node (lf 88521357631641) (lf 10201464856) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570745373) (lf 9150611997831264501844) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 96766955749396) (lf 130307766132901) (lf 130307766132901)) (lf 3211529)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 117658348077086) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 98415687041032) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243941) (lf 87971265249306) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 85771370446980) (lf 3440993) (lf 85771370446980) (lf 85771370446980)) (node (lf 128105521160329) (lf 17046683760) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047028807) (lf 12617932860) (lf 7047028807) (lf 7047028807)) (node (lf 140203773485231) (lf 96768432144426) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 15302418532) (lf 48929945329673) (lf 48929945329673)) (node (lf 11216124835161333678120) (lf 810733698323677212) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122609976631495) (lf 8781541966586139164680) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926621024345) (lf 127558247841886) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 846764701413179532) (lf 1135014321366990912) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526441) (lf 900818886352863276) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 6272613639069771235342) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841401))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 136350717116456) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 135800424595488) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642281) (lf 15838953498) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 954846689523761176) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311039013001) (lf 129756869058648) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007733) (lf 13960085552) (lf 1007733) (lf 1007733))) (node (node (lf 119309428007061) (lf 1135014318682636312) (lf 119309428007061) (lf 119309428007061)) (node (lf 93091568025198314593337380) (lf 756691601769955358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 129752305336340) (lf 66526963769429) (lf 66526963769429)) (lf 9187586568371679461560)) (node (node (lf 87421577519247) (lf 1135024766928781398) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559979) (lf 1035923579323858990) (lf 105016045559979) (lf 105016045559979)) (node (lf 12987084341976450662432) (lf 108861181181966) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 70926621089857))) (node (node (node (lf 10134560903) (lf 3506487) (lf 10134560903) (lf 10134560903)) (node (lf 11745419427) (lf 116559910174766) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 135805659086958) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835670185) (lf 13959954464) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524510351) (lf 7896161310237346398232) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712328) (lf 765688911594078216) (lf 1712328) (lf 1712328)) (node (lf 1859763) (lf 130854501072956) (lf 1859763) (lf 1859763))) (node (node (lf 1270046982634954770) (lf 107212987269150) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 466983) (lf 7379562412976084877352) (lf 466983) (lf 466983)) (node (lf 136903762043033) (lf 11812306992) (lf 136903762043033) (lf 136903762043033)) (lf 2072701)) (node (node (lf 35736342749209) (lf 139651063988336) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 9371900862525073948744) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772459235) (lf 8560009907512451268628) (lf 15772459235) (lf 15772459235)) (lf 1157564758855778496))) (node (node (node (lf 9740205152083657170948) (lf 3162439) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 89464347826477860678565896) (lf 116561655005256) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1459221260487163908) (lf 16577151002) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 139104127639781) (lf 1062946280088928292) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838725143) (lf 13087604776) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715651726) (lf 1035911484695953432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771093) (lf 936838891573641224) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549861) (lf 1044953874765250648) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477269) (lf 107214061568046) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023575) (lf 8486529186987256873000) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 1933452) (lf 16846119067) (lf 16846119067)) (lf 70927023726687)) (node (node (lf 123705863954585) (lf 92369446043676) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 9372081013107238862932) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099005867797004452) (lf 999913476418420756) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326217))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 109961632350236) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 9371981940512506298464) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808365639) (lf 1062968269248069652) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 900812293645844612) (lf 3342663) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104984289447) (lf 117661971955796) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468229558448218118) (lf 129754385874976) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16913375460) (lf 1071971071530221604) (lf 16913375460) (lf 16913375460))) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688749) (lf 9372062965723380514840) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154714497172) (lf 1062942979674947592) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443416757) (lf 17181573248) (lf 16443416757) (lf 16443416757))) (node (node (lf 86322065875085) (lf 107214464221236) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639449) (lf 9371981909726180720680) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 1153049057351958632) (lf 69825498701855) (lf 69825498701855)) (lf 141304358985967))) (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 11274649640) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 806237800914829320) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 96767358402586) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1215997190170861574) (lf 3457381) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8560118009301034123400) (lf 7084252369413516525592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047159881) (lf 1703987) (lf 7047159881) (lf 7047159881)) (node (lf 139654017630382) (lf 1044949474168602666) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 88520954929301) (lf 16644137080) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886352046) (lf 1116978477548273692) (lf 12886352046) (lf 12886352046)) (node (lf 9076798002144061472918) (lf 1071971069651173384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 130857453863016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52229017165851) (lf 963886881576763476) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 105560632983596) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 8560009904213916385294) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70927023808609))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682362613922) (lf 12482723884) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 96718788228421268288241712) (lf 13960110220) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751488355205487591464) (lf 90170691190816) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 29139004497941) (lf 3539313) (lf 29139004497941) (lf 29139004497941)) (node (lf 8633913991695749628042) (lf 7822230218754297856024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1044949476249747592) (lf 16577839214) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007267) (lf 127555160834096) (lf 2007267) (lf 2007267))) (node (node (lf 6789122479188201341064) (lf 878300893853155356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 9150449838557864919070) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584173128) (lf 999887087602483232) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 8523833403)) (node (node (lf 122608365592719) (lf 1035953271707844708) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001260044443) (lf 900825486107148352) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025113761) (lf 1071971070053826574) (lf 123710025113761) (lf 123710025113761)) (lf 141304359002305))) (node (node (node (lf 13355835527) (lf 3195197) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 116560312827956) (lf 22542605918217) (lf 22542605918217)) (node (lf 7121298999747529801888) (lf 12013649934) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117020815994978472) (lf 1062968270053376032) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458762415) (lf 9371900836136794882072) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 78074452492296) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 1071971073811923014) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073885339) (lf 1026927928699289640) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515687) (lf 9150449844055423057960) (lf 1515687) (lf 1515687)) (node (lf 123709622395033) (lf 129755660779590) (lf 123709622395033) (lf 123709622395033)) (lf 139105067180221)) (node (node (lf 53330676293657) (lf 10200907800) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 9150620998433449492552) (lf 68723570860061) (lf 68723570860061)) (node (lf 8634112179769926238370) (lf 8191093040436098662420) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260675)))) (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 1008911880453079196) (lf 125354795368476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 864795044787683484) (lf 1117018059967430756) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 131407143297191) (lf 15838904340) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 3162463) (lf 1155211) (lf 1155211)) (node (lf 128104984289445) (lf 123159664394326) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023044231) (lf 16577232932) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826572574767) (lf 8781623046772594769956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642887) (lf 13087801408) (lf 14429642887) (lf 14429642887)) (node (lf 35737416605737) (lf 7895918118056491204636) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 96766150443016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 127557845188696) (lf 974951) (lf 974951))) (node (node (lf 103914654638229) (lf 878307492936286266) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825541145) (lf 9298275998224501112872) (lf 3825541145) (lf 3825541145)) (node (lf 1576329145255452702) (lf 6272559595874242691086) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 140203773386943))) (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 105564391079976) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 12013600776) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642341) (lf 999913476821073946) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95668115988618) (lf 3211625) (lf 95668115988618) (lf 95668115988618)) (node (lf 10994520702001000833058) (lf 7822176175558769311768) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119311039013063) (lf 15839396019) (lf 119311039013063) (lf 119311039013063)) (node (lf 70926084202545) (lf 1062968270724464682) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119307817394327) (lf 17047249022) (lf 119307817394327) (lf 119307817394327)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 66526426882133) (lf 122054918258696) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641107641) (lf 140753461313646) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86441664369572614550765582) (lf 1117009268907638868) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064422427) (lf 963886874261880876) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144036915530088606) (lf 90169483231246) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023611969))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613892) (lf 15301640236) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 96718788228420168508112928) (lf 2023564) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108608659625) (lf 936845490254118944) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538393350181) (lf 9371756720948718764056) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925315) (lf 135805525540958) (lf 1925315) (lf 1925315)) (node (lf 2023651) (lf 1062977067220271152) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576584) (lf 954870333855924252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 134702859460757) (lf 864783491727196200) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441764553) (lf 11007000612) (lf 119311441764553) (lf 119311441764553)) (lf 16980598971)) (node (node (lf 8191210140627843104910) (lf 1144039662764933220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9224218816401005428890) (lf 1008911877164236864) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345441441) (lf 15838855182) (lf 141302345441441) (lf 141302345441441)) (lf 141304224751841))) (node (node (node (lf 22541666164743) (lf 3440961) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112224777) (lf 109964048269376) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933327044768) (lf 972875935735545876) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726059) (lf 15839002656) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822122132367603810436) (lf 10201686040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015105904783) (lf 9371909843336049639448) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569875) (lf 1062930885046861832) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 122059079008326) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043492070650799079562) (lf 1144021519011135528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466535) (lf 8412616109902717845544) (lf 1466535) (lf 1466535)) (node (lf 9150593986187843240088) (lf 130855843496046) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 139104664527037)) (node (node (lf 10625756967207516225564) (lf 109961363914776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 8265105231896812109908) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132963) (lf 93468420816916) (lf 130307766132963) (lf 130307766132963)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 138548935098396) (lf 2885984291) (lf 2885984291)) (node (lf 4362592303) (lf 1135043453861691504) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 1062971567783002132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85771370446980) (lf 3318163) (lf 85771370446980) (lf 85771370446980)) (node (lf 101716705222793) (lf 15435956326) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575395639430) (lf 12013928496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503584177088541540398) (lf 130852890460196) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 48929945346057) (lf 14362894422) (lf 48929945346057) (lf 48929945346057)) (node (lf 11215908654132681343016) (lf 8486258964412544385052) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122610110881991) (lf 7969885227341442498568) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 1062971572346404952) (lf 2023655) (lf 2023655))) (node (node (lf 846764701413228692) (lf 1026927930309902400) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12416622761) (lf 95665028186156) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 8559955861018387841038) (lf 123710025195679) (lf 123710025195679)) (lf 9445881518900173848766))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 125355600674856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 98416223944724) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 1062968269650722842) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (node (lf 1342104577880973346) (lf 9371702677753190219800) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 119310502125705) (lf 14496981080) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657386792662138928) (lf 130853293113386) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 119307817394325) (lf 954870333587488792) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466515) (lf 1035913683719208988) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 140746616209416) (lf 66526426882121) (lf 66526426882121)) (lf 9445854497302812360920)) (node (node (lf 105014166282383) (lf 1035945575126450262) (lf 105014166282383) (lf 105014166282383)) (node (lf 94902964506261946789871642) (lf 7822320302841473335342) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 70925010329633) (lf 936845489046159374) (lf 70925010329633) (lf 70925010329633)) (lf 70926889525313))) (node (node (node (lf 4764803079) (lf 3506485) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 16912449580) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 135805256433768) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899593) (lf 103364830920736) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371656237060) (lf 3473785) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026184060943) (lf 8412580072309605793816) (lf 61026184060943) (lf 61026184060943)) (node (lf 128657491771530) (lf 1153057309863182440) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056403) (lf 122058407919676) (lf 2056403) (lf 2056403))) (node (node (lf 10404224882845128286226) (lf 1116978478823964700) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002839869819446395028) (lf 7379508369780556333096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 129753781731370) (lf 123709622509721) (lf 123709622509721)) (lf 16846250171)) (node (node (lf 18144022470681) (lf 1144040762276560998) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 9298276011418640646208) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 84672327663636) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1157564759124410592))) (node (node (node (lf 9740205152082650513412) (lf 3195205) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 89464347790445215167578120) (lf 136352327729216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1859779) (lf 129754385776660) (lf 1859779) (lf 1859779)) (node (lf 15772442795) (lf 93469494558756) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822230220957885309060) (lf 10604339230) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7010555477762724118670) (lf 1026904285441196056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385237) (lf 936836692550352904) (lf 5973385237) (lf 5973385237)) (node (lf 16712114405) (lf 140750776959046) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236565) (lf 13087146028) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023615) (lf 954855487496159272) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 1071975467966120024) (lf 16846151899) (lf 16846151899)) (lf 1139548161054703804)) (node (node (lf 106113677910173) (lf 136349643374616) (lf 106113677910173) (lf 106113677910173)) (node (lf 95507501207548606221221916) (lf 1117009263874408532) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081079461) (lf 103364025614356) (lf 134706081079461) (lf 134706081079461)) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 123155906297886) (lf 11476983971) (lf 11476983971)) (node (lf 8523341883) (lf 806225706286743560) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 90170288537626) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899528713) (lf 16577429564) (lf 4899528713) (lf 4899528713)) (node (lf 140203773452463) (lf 103365502009386) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31338296188937) (lf 15436177510) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783081) (lf 837755296490553372) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 972891877848842248) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 15839510622) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302559) (lf 109964249923656) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 1135006070465789996) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 6936696425724523053070) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841393))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567457) (lf 98417297686564) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129453998121) (lf 130852219371546) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 837765199679471754) (lf 963853888912719896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128107132035209) (lf 135805525491800) (lf 128107132035209) (lf 128107132035209)) (node (lf 958547) (lf 1044949474571255856) (lf 958547) (lf 958547))) (node (node (lf 101715631349897) (lf 1144021517937393688) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 7379454321087469649950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 10335911962) (lf 53332287332377) (lf 53332287332377)) (lf 9445854497302006923448)) (node (node (lf 105014032031887) (lf 1144031966183538774) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559963) (lf 7084387492795500675124) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025179345) (lf 13959806990) (lf 123710025179345) (lf 123710025179345)) (lf 70926620958785))) (node (node (node (lf 11208302727) (lf 3522871) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 11677859886) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 140749501988992) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117020816129425608) (lf 999913477223727136) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403519221931) (lf 8265096191712208519192) (lf 131403519221931) (lf 131403519221931)) (node (lf 1835217) (lf 792710509358350344) (lf 1835217) (lf 1835217)) (node (lf 1728691) (lf 140750105870396) (lf 1728691) (lf 1728691))) (node (node (lf 1270046982769172498) (lf 878300893987373086) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 466967) (lf 7822284270745919422504) (lf 466967) (lf 466967)) (node (lf 123709622493385) (lf 129754184384560) (lf 123709622493385) (lf 123709622493385)) (lf 14020102025499227619388)) (node (node (lf 53328528793625) (lf 1135043458626453624) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 8486466154184659615816) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789603) (lf 1062937482922033172) (lf 15369789603) (lf 15369789603)) (lf 1157563659344150720))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824421) (lf 123158724870216) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 114361223086112) (lf 1630279) (lf 1630279)) (node (lf 138554371817700) (lf 103365099356196) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268893331) (lf 1138732) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 9150620972045170425880) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134154915848402) (lf 90169080578056) (lf 134154915848402) (lf 134154915848402)) (node (lf 16980549845) (lf 14899871838) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478020867438799962132) (lf 878307492533633076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9076653869361316282518) (lf 1026913081534218280) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1126021967331868826) (lf 15973056622) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 70927023726655)) (node (node (lf 123708011454623) (lf 10469343260) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 9150593984532266614870) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008066820260004) (lf 1044949472692207636) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162383))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 864779649745649816) (lf 116558702215196) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472885) (lf 9372063005305799114848) (lf 139101174472885) (lf 139101174472885)) (node (lf 108203214782563847118798886) (lf 8781623037976501747732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 126458065109076) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 135805525032992) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1153035864823037988) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 12483387450) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 9372080980121890029592) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154915848340) (lf 7305703361494888349704) (lf 134154915848340) (lf 134154915848340)) (node (lf 9298276040562678857908) (lf 129757943038056) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914386186389) (lf 1116999922052169780) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639541) (lf 1116985074618597416) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 1153052355886841966) (lf 69825364418591) (lf 69825364418591)) (lf 141304358887647))) (node (node (node (lf 1597579) (lf 3359007) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 95668786282536) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 846775145363636232) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755017) (lf 103364428267546) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 783713206178758790) (lf 3408231) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8560118009301034107016) (lf 8264843990133075312664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5973286921) (lf 1704115) (lf 5973286921) (lf 5973286921)) (node (lf 1144045712696983726) (lf 1071971071932874794) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84122774184073) (lf 16644595832) (lf 84122774184073) (lf 84122774184073)) (node (lf 105564995961000) (lf 6862999529118679597084) (lf 105564995961000) (lf 105564995961000)) (node (lf 9076798001593970114710) (lf 118756383326216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 140753058660456) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18144022421519) (lf 1008922877850550356) (lf 18144022421519) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 1135012667535654956) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 9445453619753585475598) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70927023808577))) (node (node (node (lf 11074117765) (lf 3178801) (lf 11074117765) (lf 11074117765)) (node (lf 1026913085091496068) (lf 12885426220) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 96718788228421268288241696) (lf 16577593484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205353373736) (lf 936842191719186464) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055131685) (lf 8412526029114077249560) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296258696) (lf 17181335680) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007251) (lf 15839133744) (lf 2007251) (lf 2007251))) (node (node (lf 7969714099905612644488) (lf 878304192388087836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 134702591025301) (lf 9371954882630858309662) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 1044923083876270112) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114833147)) (node (node (lf 7010483411371519295630) (lf 125357412712548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7010609527555859234970) (lf 954868681635692608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345490593) (lf 118756785979406) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969569))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 16577052686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960235) (lf 8781623044573571514400) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 1062927586511929352) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 118760544075846) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008776339) (lf 107213658914856) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515671) (lf 9371810772940340330536) (lf 1515671) (lf 1515671)) (node (lf 136904298930329) (lf 1153030365654286406) (lf 136904298930329) (lf 136904298930329)) (lf 141304224719085)) (node (node (lf 10625612834976808796184) (lf 98966247473176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 1117002666804641864) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 1062939681945321492) (lf 1876069) (lf 1876069)) (lf 3318163)))) (node (node (node (node (lf 1161947396767268868) (lf 3277077) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1008911880453079192) (lf 126454307012636) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1135012671898730676) (lf 1117019159479058534) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9076870068535266394310) (lf 130851816718356) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171595) (lf 3211615) (lf 1171595) (lf 1171595)) (node (lf 101716168319113) (lf 139652339056726) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575462789314) (lf 129754385907748) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1648386740367253606) (lf 122056797306916) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 8264852999531353325596) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 1062946278209880072) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974935) (lf 15839461464) (lf 974935) (lf 974935))) (node (node (lf 103914654638221) (lf 107214866874426) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 9372080988917983051816) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357932668993566) (lf 7305577264003856629774) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 9445881521099734106334))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 16577003528) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227529) (lf 1071971070859132954) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783713206178758790) (lf 3309929) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1342097980676988962) (lf 8412471985918548705304) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 128107132035271) (lf 130855843815534) (lf 128107132035271) (lf 128107132035271)) (node (lf 70926084153393) (lf 122057199960106) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119307280507017) (lf 702645114081869848) (lf 119307280507017) (lf 119307280507017)) (node (lf 1482931) (lf 9297996768450533867548) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 127552476479496) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956185305) (lf 1062977070307278942) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521357615247) (lf 1135023667417153620) (lf 88521357615247) (lf 88521357615247)) (node (lf 67624059232283) (lf 1117009263874179116) (lf 67624059232283) (lf 67624059232283)) (node (lf 1843297) (lf 6936741461720796839950) (lf 1843297) (lf 1843297)) (lf 70926889590897))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 15435874348) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 122057804316766) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835915977) (lf 7969786161343779700768) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 7822257240352062128152) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 1112519964743286878) (lf 1925339) (lf 1925339)) (node (lf 2023635) (lf 108864268189756) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161560200) (lf 963856091493089308) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6936804533563976614036) (lf 900812289283031080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764505) (lf 129753379078180) (lf 119311441764505) (lf 119311441764505)) (lf 17114816747)) (node (node (lf 8191210140627843072142) (lf 126456924340326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9224227823600260169882) (lf 9371954901322555981888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345375905) (lf 130851414065166) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751809))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 116561118134336) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602263833815416992) (lf 1112507865149145108) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 130852622024736) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403384971407) (lf 9150593950447406153752) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 8781316786604770230280) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 127556637229126) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618171440365453450) (lf 107214463729708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466519) (lf 8486403086197690269736) (lf 1466519) (lf 1466519)) (node (lf 9150593986187843141784) (lf 140751448146048) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1153060609606975724)) (node (node (lf 10625756967207516225560) (lf 116558433779736) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311917) (lf 9150548947436481200212) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681061) (lf 936845489448812564) (lf 130307497681061) (lf 130307497681061)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 139648446742556) (lf 11208532131) (lf 11208532131)) (node (lf 4362592287) (lf 1144050653250650224) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 9445732846229017837588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9463480452) (lf 3342687) (lf 9463480452) (lf 9463480452)) (node (lf 128105521225897) (lf 16643981424) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 1112519961656279088) (lf 1646665) (lf 1646665)) (node (lf 1648386740300070958) (lf 140748495257636) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 18143619751945) (lf 15033524320) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124826914795126824) (lf 756690506821730332) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881943) (lf 108860778528776) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023639) (lf 1062977069904625752) (lf 2023639) (lf 2023639))) (node (node (lf 846764701413228684) (lf 107215269527616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 837768490630152236) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 84671925010446) (lf 140202833862871) (lf 140202833862871)) (lf 9408965512754617893054))) (node (node (node (lf 73733) (lf 3408169) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608580) (lf 126455112319016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 98416626597914) (lf 1581121) (lf 1581121)) (node (lf 57731139051561) (lf 122056126218266) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403094675) (lf 3260783) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 783709901133545496) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595147913) (lf 16577658968) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161132323209264) (lf 103365904662576) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 101715094446217) (lf 1035935126880305176) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 9150620974244193681436) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 9530605582) (lf 48934106505241) (lf 48934106505241)) (lf 9445854497302812360888)) (node (node (lf 122606352326799) (lf 117660831318102) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124558541550665770) (lf 900815590502498350) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010280481) (lf 96766553096206) (lf 70925010280481) (lf 70925010280481)) (lf 70926889394241))) (node (node (node (lf 4764852231) (lf 3359031) (lf 4764852231) (lf 4764852231)) (node (lf 11745435815) (lf 17046683692) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 15839158412) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835899561) (lf 108862389141536) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026049810447) (lf 864774698855563288) (lf 61026049810447) (lf 61026049810447)) (node (lf 15034097864) (lf 639588122027474952) (lf 15034097864) (lf 15034097864)) (node (lf 2056371) (lf 127555966140476) (lf 2056371) (lf 2056371))) (node (node (lf 1270031589472165906) (lf 1116999920441557020) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002857884217955877012) (lf 810740299420041256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 1153014972491497514) (lf 136903762043081) (lf 136903762043081)) (lf 16846119099)) (node (node (lf 35736342749213) (lf 136352529055856) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 7896161336625625464904) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 6493974571253223391252) (lf 6913040483) (lf 6913040483)) (lf 1157564759124410560))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 89464347826474012186542088) (lf 138551351017536) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6778691657) (lf 135805524934676) (lf 6778691657) (lf 6778691657)) (node (lf 16846250155) (lf 936845490522554404) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080579607) (lf 13087522846) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 9150611964845915668504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433429) (lf 87970057289736) (lf 7852433429) (lf 7852433429)) (node (lf 16712114389) (lf 1062977068696666182) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477275) (lf 136352529055788) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 1008898683024703528) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 14899314782) (lf 14967070875) (lf 14967070875)) (lf 1153060609204256956)) (node (node (lf 123705863954589) (lf 138548666662936) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 1135023662652325972) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099008067021611234) (lf 108861583835156) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260681)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 10604118046) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 806229004821676040) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 93468823470106) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 148436083138566) (lf 3514795) (lf 148436083138566) (lf 148436083138566)) (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745223) (lf 16577511494) (lf 57730333745223) (lf 57730333745223)) (node (lf 139654017663206) (lf 108863060230186) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 48930482233353) (lf 15436636262) (lf 48930482233353) (lf 48930482233353)) (node (lf 105564995961000) (lf 864776894657429532) (lf 105564995961000) (lf 105564995961000)) (node (lf 9076798002144061571270) (lf 13959757832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943288) (lf 130856782774366) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18144022454295) (lf 1117002671837872200) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711688377) (lf 1144013269854748716) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 7305631307199385174030) (lf 122610245099679) (lf 122610245099679)) (lf 70927023841377))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737953509409) (lf 135800693030948) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500509225) (lf 140747824168986) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981793255562) (lf 1026904284635430936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107668906121) (lf 16577708126) (lf 128107668906121) (lf 128107668906121)) (node (lf 111830139851395718072385586) (lf 1071971072335527984) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 119307817394313) (lf 711654512359882780) (lf 119307817394313) (lf 119307817394313)) (node (lf 93091568007182266614972436) (lf 756691606333358110) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426865689) (lf 999883789067599898) (lf 66526426865689) (lf 66526426865689)) (lf 2056315)) (node (node (lf 122606218076303) (lf 123158389456992) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399583387) (lf 9297996781644673400884) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490649) (lf 999913476015767566) (lf 141302345490649) (lf 141302345490649)) (lf 70926084087873))) (node (node (node (lf 13355786375) (lf 3359035) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 102266661453876) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 140754065391744) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425576) (lf 129756332032032) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524477583) (lf 8412670144302153367576) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097864) (lf 972854494453497864) (lf 15034097864) (lf 15034097864)) (node (lf 9224480056518695862450) (lf 972891882009591878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421711769747) (lf 107212987826206) (lf 87421711769747) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 7896071247040891846696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136904298930389) (lf 12617613372) (lf 136904298930389) (lf 136904298930389)) (lf 14020102025499227619388)) (node (node (lf 53330676293663) (lf 1144052856904466556) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 963880278936961096) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 8781370836397368541204) (lf 15772475619) (lf 15772475619)) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 13422690376) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 16577200160) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906717924) (lf 108862657576996) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671562903) (lf 1597484) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959233624260750) (lf 1116976278525575192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118761551708308) (lf 1062939681140015112) (lf 118761551708308) (lf 118761551708308)) (node (lf 16980549813) (lf 15570960488) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521223397525) (lf 954870335466537012) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 9150611973642008690728) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 17181016192) (lf 1826911) (lf 1826911)) (lf 115457138711704186634747966)) (node (node (lf 106113677893785) (lf 98966515908636) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 9371954913417183887446) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611172) (lf 1071971070456479764) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211535))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 155655) (lf 155655)) (node (lf 1008894837821505688) (lf 117658213859356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472861) (lf 1035953266137808996) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777095) (lf 122055723565076) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 900812294652502150) (lf 3490135) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716705222821) (lf 14227996756) (lf 101716705222821) (lf 101716705222821)) (node (lf 118210990497927) (lf 114361223118884) (lf 118210990497927) (lf 118210990497927)) (node (lf 69826572574823) (lf 118758262374436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 13087752250) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 7084261378811794538524) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 936845488643506184) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 140753327751296) (lf 991351) (lf 991351))) (node (node (lf 103914386186381) (lf 1135014320561684532) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 1134999473396514856) (lf 4362543145) (lf 4362543145)) (node (lf 1576329145255452758) (lf 5903624714399380570126) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 141304358887615))) (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 114361222889480) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 108861986488346) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86871016292486) (lf 3424615) (lf 86871016292486) (lf 86871016292486)) (node (lf 1400875) (lf 8264852997332330070040) (lf 1400875) (lf 1400875)) (node (lf 7047028745) (lf 1704055) (lf 7047028745) (lf 7047028745)) (node (lf 70926084202601) (lf 1153035865225691178) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 119307280507029) (lf 16912572540) (lf 119307280507029) (lf 119307280507029)) (node (lf 12886352040) (lf 7084360458003596869660) (lf 12886352040) (lf 12886352040)) (node (lf 1777753) (lf 8560262102494514708488) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 15973843054) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52229017165839) (lf 1035944475614822484) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 1144019866924613676) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 6272631653468280750094) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70927023743073))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 14227767340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288176160) (lf 135804182691928) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835916005) (lf 93469226123296) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538393350187) (lf 8486313005409049673752) (lf 33538393350187) (lf 33538393350187)) (node (lf 1044953874766045320) (lf 17181892736) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2007219) (lf 130853695766576) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 864776899690758172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 783718697226567720) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 129753110642720) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16980599019)) (node (node (lf 8191075032088930599054) (lf 1117018065000661092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029098) (lf 9298113881832055013440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441489) (lf 122055320911886) (lf 141302345441489) (lf 141302345441489)) (lf 141304358969537))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 12080513076) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545760) (lf 806232304161914900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 122056528871456) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (node (lf 96218744414351) (lf 963853890657894424) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 936830095480487944) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 8560262136579375169606) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073901723) (lf 1116999921246863400) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 7822320299542938452008) (lf 2023609) (lf 2023609)) (node (lf 136903761928345) (lf 1704076) (lf 136903761928345) (lf 136903761928345)) (lf 141304224719037)) (node (node (lf 10625756950164884652056) (lf 102264782405656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 1135017065582559304) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 8781388850795878055956) (lf 7047258149) (lf 7047258149)) (lf 3326211)))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1106053) (lf 1106053)) (node (lf 1008911880453062808) (lf 10469900316) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1135012671898681500) (lf 1144040757645934694) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9076870068535266394278) (lf 140747421515796) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1269899) (lf 3244383) (lf 1269899) (lf 1269899)) (node (lf 128105521160357) (lf 136354475212896) (lf 128105521160357) (lf 128105521160357)) (node (lf 963880284776317062) (lf 972875937211940906) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1648379043718676526) (lf 127554355527716) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1253401) (lf 14228676692) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 9150296715071022415900) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110882003) (lf 103363220307976) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040055) (lf 130856380121176) (lf 2040055) (lf 2040055))) (node (node (lf 103914386137229) (lf 1144021520219095098) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120639513) (lf 810743593928343596) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 7969660050658608447502) (lf 123710025195735) (lf 123710025195735)) (lf 9445881521099734106302))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 116559507521576) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 129754385678344) (lf 12819226783) (lf 12819226783)) (node (lf 62129454227497) (lf 1153035864151949338) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 1342104577880981547) (lf 8486258962213521129496) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455614601) (lf 135805659644014) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657395039200723048) (lf 127554758180906) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 88520954912905) (lf 878287699444989976) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532083) (lf 8265006121918684200988) (lf 1532083) (lf 1532083)) (node (lf 66526963769431) (lf 15838806024) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 9445777922907221852254) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326811) (lf 1144030866671910996) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638576050203) (lf 1117010363385823276) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329689) (lf 936842190511226894) (lf 70925010329689) (lf 70925010329689)) (lf 70926889590849))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 3154452519) (lf 917548) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 135804585345118) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835915945) (lf 96767761055776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371656237074) (lf 3424633) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 26941189349391) (lf 837753101091291160) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794187) (lf 1112519965414375528) (lf 1794187) (lf 1794187)) (node (lf 2023603) (lf 13960183868) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 1026913080728453160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 11409653802) (lf 123709622509769) (lf 123709622509769)) (lf 17114816731)) (node (node (lf 8191210140077751713934) (lf 1117019164512288870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 9371981922920320254016) (lf 1548349) (lf 1548349)) (node (lf 1013431976446263456) (lf 140747018862606) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 141304224555201))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 117660629778496) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 12013699092) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 140748226822176) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 10470121500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403384938639) (lf 9371954879332323426328) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 936833394015420424) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 15839313990) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 107214866432044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564839) (lf 900812291967615016) (lf 1564839) (lf 1564839)) (node (lf 9150593986187708924056) (lf 14496661592) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1153060609606975676)) (node (node (lf 10625756967207516209176) (lf 117657945423896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33538661785629) (lf 9150593983432754987092) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081112293) (lf 7969786154746709934100) (lf 134706081112293) (lf 134706081112293)) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 98966650126366) (lf 11476967587) (lf 11476967587)) (node (lf 8523358271) (lf 1144052852273938544) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 1062977065341222932) (lf 1908841) (lf 1908841))) (node (node (lf 10470137994) (lf 3375457) (lf 10470137994) (lf 10470137994)) (node (lf 128104984289417) (lf 16912449648) (lf 128104984289417) (lf 128104984289417)) (node (lf 5973286983) (lf 972880885618245692) (lf 5973286983) (lf 5973286983)) (node (lf 131407411994799) (lf 936845490925207594) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48930482233365) (lf 15033983072) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124835161333678124) (lf 9150341751067296202780) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311441649815) (lf 8560181037701221892104) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1071986468182671448) (lf 2039929) (lf 2039929))) (node (node (lf 846763051944411276) (lf 1116999922857476160) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 864790088797028396) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 6051252710184853962766) (lf 123710025162911) (lf 123710025162911)) (lf 2105473))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130211) (lf 11275206696) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221944865) (lf 98417029251104) (lf 35738221944865) (lf 35738221944865)) (node (lf 66528037642313) (lf 127553684439066) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 129204361715875) (lf 810731499300421656) (lf 129204361715875) (lf 129204361715875)) (node (lf 128107668971721) (lf 1112511168247480408) (lf 128107668971721) (lf 128107668971721)) (node (lf 1657395039200673840) (lf 108863462883376) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 119307280490633) (lf 107212585173016) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661720085) (lf 1116978477548830748) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 9933258772) (lf 66526426882073) (lf 66526426882073)) (lf 9445854497302812229816)) (node (node (lf 122608365609119) (lf 1117010368419266646) (lf 122608365609119) (lf 122608365609119)) (node (lf 94905178124558541550665754) (lf 954858786031042606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450662432) (lf 103363622961166) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 70926621089889))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 109962840309806) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 130853897338990) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474212521) (lf 1062958374448578592) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108257235091) (lf 3539321) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015240155307) (lf 7822320290746845429784) (lf 105015240155307) (lf 105015240155307)) (node (lf 15034097864) (lf 738667313829806088) (lf 15034097864) (lf 15034097864)) (node (lf 1859795) (lf 15839232060) (lf 1859795) (lf 1859795))) (node (node (lf 1270046982769180699) (lf 1144000076588236828) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516153) (lf 837761897184313384) (lf 516153) (lf 516153)) (node (lf 119311441666201) (lf 114361021595696) (lf 119311441666201) (lf 119311441666201)) (lf 9372081034554964132026)) (node (node (lf 53328528793629) (lf 138551552344176) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 9150539933640156676168) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 87970862596116) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856))) (node (node (node (lf 9740205152083657170950) (lf 3293509) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 89464347826477860678582280) (lf 139650862661696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 827477) (lf 972875936138199066) (lf 827477) (lf 827477)) (node (lf 9224444023324234498218) (lf 96768029491236) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5838675991) (lf 11275427880) (lf 5838675991) (lf 5838675991)) (node (lf 8781442908838841073806) (lf 9371972893730832941080) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 1062937482116726792) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712114357) (lf 14497218648) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025429) (lf 900815592314437678) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 15570403432) (lf 14698569883) (lf 14698569883)) (lf 2089087)) (node (node (lf 106113677910169) (lf 86871887822876) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 1144030862041284692) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1062977070778040484) (lf 13959856148) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 136350046027806) (lf 15235113123) (lf 15235113123)) (node (lf 8523341855) (lf 806232303356608520) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642343) (lf 8191120065332397817882) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 148437156880390) (lf 3375461) (lf 148437156880390) (lf 148437156880390)) (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 48933166964745) (lf 1112519963132674118) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407344877742) (lf 13960036394) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84628054252200188107210772) (lf 1138800) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105564995961000) (lf 1035913683047645212) (lf 105564995961000) (lf 105564995961000)) (node (lf 9076798002144061571222) (lf 999913475613114376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 140752387571806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18144022454287) (lf 1135017070347386952) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 864793387331960876) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 87970459942926) (lf 140202699612319) (lf 140202699612319)) (lf 70927023841345))) (node (node (node (lf 10000343173) (lf 3260715) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 11677319212) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 108863664783430) (lf 70922862469153) (lf 70922862469153)) (node (lf 108807751488355205487820872) (lf 1062977065743876122) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422538) (lf 1116976278525018136) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1044953874766045382) (lf 15570722920) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2023669) (lf 118759067680816) (lf 2023669) (lf 2023669))) (node (node (lf 119309428072601) (lf 878288799225069596) (lf 119309428072601) (lf 119309428072601)) (node (lf 103916265447589) (lf 864777994169057310) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769369) (lf 1153006176398475290) (lf 66526963769369) (lf 66526963769369)) (lf 8523849851)) (node (node (lf 122608365592731) (lf 1117015865977405536) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001394393259) (lf 8412580091001303466042) (lf 138001394393259) (lf 138001394393259)) (node (lf 123710025179297) (lf 1044949472289554446) (lf 123710025179297) (lf 123710025179297)) (lf 141304359002361))) (node (node (node (lf 10134610055) (lf 3440955) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 105565196386356) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 1112477078420455438) (lf 141300197695649) (lf 141300197695649)) (node (lf 1049465172316979368) (lf 1153035864554602528) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221927) (lf 9150539907251877609496) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 9396355080) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 13960265798) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 107213658357800) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 8265006128515753967656) (lf 1515699) (lf 1515699)) (node (lf 123709622493337) (lf 13288702022) (lf 123709622493337) (lf 123709622493337)) (lf 141304224768237)) (node (node (lf 35736342732825) (lf 85772107743256) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064438813) (lf 1026930673720262728) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504007331) (lf 7969732111551181389844) (lf 15504007331) (lf 15504007331)) (lf 3195139))) (node (node (node (lf 756688309476966532) (lf 3260743) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402149) (lf 136352864600136) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468229559387750471) (lf 1112511164489383968) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16913375466) (lf 8191246171619522560036) (lf 16913375466) (lf 16913375466))) (node (node (lf 10268893319) (lf 11678081070) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 1134990677303492632) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 936842190108573704) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443547861) (lf 1933520) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223397517) (lf 1026927929504596020) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 1035920280788975656) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 129757271392350) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634616894)) (node (node (lf 123705863938201) (lf 102265050841116) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021045) (lf 1117010363386036310) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 1153035863749296148) (lf 1892455) (lf 1892455)) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p27243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41d67a78860a0e722dc3fa507181fa40ca837c11d00ed20263f887f391b6202203cc8c90fe601de03c800100ed41b61b88462a0d70344405c8c9101541a640c906791b2209a832c72d0fa5418e02b8f94a0c3134c337866d0db9417e21b81eaa0bb02c4065505b8f0a1a8204cc08b008a026282cc74b078d415e23986dca0ab19c42695025842e09021fac3ab07e9218e46d88629073409441c50538736118a828c5cd09b5413e0978080a09b170426d4865916e2192825c01d1f29412645b8828908b20e446c8844a08f0bb43388fb4a087022c8215045811a410e02b80a6858719c416150418e2a1c442d5503f8e2a1c442d1503d86d61b64307481f916e207a3b0c7610ece1b7281dc45308be0dea81cc333066200b281bc3ab1485212e449884aa06b19ac2695033810602041cf8146a06306c40d9837aa05f0944302502d873e052a815c4cd0b4940a6082851e9f8f1c442168fc68f231c443c849118e7e1c243cd868b0ef9037e19680df072a0d421e2c32f078923ae47589110a6e248a813c09d00e21fee3fd902591b21fba493c92712450f1621583c4a0471c3c2b08f9ca04323243f9473b8e1e1cea80fc2f304be1a727f1c01100320e6c1cc807e91c73f8c4714f658e1e3d92805c08f01220234805501d87463d9280dc4ad09a93f86048808d08463f821dbc32b076d07161b28361038940660458d58a02f239447150158e1e0e8439a501383520552808c37108d5403e100846890e7236c439500d88620bca7cec6591f39402e21782f306ea07127efc87d11921ffa470cfdf11e521b6436886f11c1402609b8080a00f031c19d485d91ca21727f4c8ef1fd223ca802c2570c213ff62118ffca0071bec28150018bd61b727ffc1cb06753f0e38783a11f853ff612a831b05e53fee38786550e693fe625b84d49fef1c3c7e14ff58972135a7f9c42508d53fc609980e885fb095417e4fef8da61dba7a4c4310d3d22163a2876e8e431c1c3728f490e423f8c4424fed82ee34ea7eec42d1fb90cee194833a9fd71c443a2878c9fd307544844947928e1ee44a847e98fd204827f3c32d080a0e4437e83509f83023c0458fc09fcb023c0458021002203ac077840903293f8e47288ca84ef0e343838276924f249c3d78908906f230441b4fe188d60d8c1794fdf811e02342cc81c69fbb0244047832f0ea20f327edc86b119f23444674fd98df21dba3f4c7e911a90d5619683549fa30cbc7e8427784ee1c8441b88c111a53f5e196839106a13f561c6870706521b9c11287210672072e42788cc838f071c1b881ca9fa71bf43b747eb8fd621b2409c8d110253f4621083c49f9f02fc08f4fcd8e1e1bcc7e483630e69231638786f7072e1cd23f6c7ed118a1af27e5cfb910213f262eb8610909f237c4274fc78ea21e427e2cf59067921563f6885506b93f0e3788734917f230445f4fc1880e06527dfc6d506f53ef63808352888321a42204815896e13623f4c7e910293eee19787110ea21b721a7c32d069d0d4e1968352876b1d0419583b49f73239444242f98e8a1e3a17bc2f706de0be27dbc66b1f6b024410b82bc90eb203406640fb81f60522406c8750eeb22dc406434d865a0d323b8c7750d821dc27d9c32f0e960f2a7d8c7150202138428f4f998e1e1bcc5724b65865e0f125b1c70f1f612d763878f9896b71c4c12d85df0c1d17f65b18b5d0a562d6a2fbc6c10da613fa236c5f70d8617f20a6c4f31b2105160a68365028911a6236836108d12d7e5b28b5f0f462d8a7d8c3a10dea1ce260ac39f02960dd41504c1386c20dbc1504bd197a2304c3cf8c149f5f1bfc2fa4fad8f92109c3c84fab873e0a8a7d4c14b02923e9e0c48fa58116010c04941b7829606dc1bd4fa388ba11441bd48ad8a26123a3f2c7e511590256045804501293e861ce873a892311bc2484f9f8e1e3e761d0873a95d32ba41b887928a0b0e641cf820c89fb13f4362850495db1b0436984fa95d31c4428f86d30f190a9612b8612853f0a7c1b182a495cb0e8439c4adf95ca2b7c574852915d93e6e1d1873a9f330e8c39c4ae59f2e2b942958ada9f2f14bc29c8ad895c72c0c575852b15c53e5604680a89f27170c2d44f9184be175c3074f8f8de61cca7c6c1090b4210cc28f86d30f213da62508f689f17022c04a4f8991b220e27c3c2db0d3d3e161c884669f072944525862b149d3e060cf8f7f80aa02727bec03304d601ca420c7e510813dee33284d29067224c4194f798ae21b727bbc6650cf93dd67a582ac9077236c41d4f73809a027a7b8c0551edf0b4c04f4f4b9e9620ea7b6c57509a53dae01d826509363da602980729ecf0b441564f658de21cda7b1c023002a02527b0c03b04ce179c1184f5f852e020a7aec39f05393d6e46f88c690f3236443c4f5986ba213447288549eaf108c17e4f558512020a7a9c055013d0376219874501b93d4646c87fa825304a41bd4f4f91b220627a6c81b1e97236c3fe482f919220ba44dc89d11353d2626f850a81bb1c442cc87c10f21035606a80dd00593d1e216875107913d1611b823d00593d0e20a81dd08913d06388869b1e7f097c30a4f3d9e7a30343178b809e7b186430e8b849e77095c3074f3984ae194424286109e6f18642ea85e885070a54141837a9e6b01942494f3386fe0f4422146058baa181238dc7070e35) (q (ReplayFast.packedGroup 6 0x422a8bac1c103860dea45cc42f1171433e274907c8d7b1af40298509219d45ce0b68753078d146605b851909d945c611c802ca2df0d840e4516d834605528b5c05f00c20dea84ec1bb213945a62168751078d459e00e8246a1071294841516588de3dea8b1c1a70b6245868aa81e722bf4124400515d8fde3d448aa515389e6454a8adc06706f545660cf809ca2af02c40665155834e02728a9c1170199454610b8244a29f19947b6c08f1ed9453610f85e2a29709ac7b45149823a451e0268070a28b0454038514384aa0bd28a0c2bd0582095421482fa87630b3c04f43af807a024a125c3af0762092a060c213058a08b406087e0a27f202c40e513d8dee0e5c39b513b8a1244ba5edc60117b544e61cc829ca26f06a4050513581d21c0c07551338e960f22898c1b5208944be300847ea25b19a4895c6670db944a607480eb0e060d3a893c70106a9449610f85f8a247120c16685ff0d3d44862848480a187084c861511f804203aa88ecfc90d3d0f0e2bc83c302d941663329058a237432c3fd806ea233009c1225117890603ce7ef8f5281db03cc00980eca22b19ac15e51138cf2134a888c5770db9443e57482e5015206cc0d890310506116c192510d835a4312885c1a901394426420880ea20f0024241510589ce166c28f51038e5a172c3ed51018fb61f643a28794a1ff10b43a88794a00317bc80050fd8bae183a87dc7bf0edd43e603182d91f2943de053805f06f543d6270851e9f2f179433e413b80820a2419090a3064e0b7c7cb8129827604a2879c5f10cf943c610b82c0a1df10a483f50ed8b1243ae448887ea1d3087c36e50e78df61dba872c8790fdd139627280bca0e7172c83950e38eaa0f22870c37b21bf040c083802ca1bb3d4404e50db8162055286cc7fd01393dd67ba80a2a1af1bfc28150d584260ab2869c6d70bf54346303848ca19f1fbc43c8480a19b003c05350cb809a3dba864c7950fa9431e230820ca18b05f485a50c385aa0ab2860c215005942fe0588158a17b180424150bb890642e63478893110142de020828900fd42d605a816aa1670b947ca50a585060c9282cc6070d3d40be026809c9f2f429403f4f33824604c41bd4ae985ca02aa472c0630159237e33882be91bb009c07442938c0e1242140c28105260dea46dc063014d06de07e81b68e4314ac39048d98b8e3fe2464c0912069231e385902e91830b146ad48b78e222ba244ec53f1f2d1816385860487670cac1d9450b8e1a142a38fc7070e3d1c8e38387228e3b1c1c38e450d8e1a14323bfc7090efd1e0638487808efb1c243be433986520ce219ec329067921be2088f3290cf0cbc82c481790de205a3f3c8670fcd210e4338842900b219c40247df91b61f7a416c8db1059221e44e88869047227441148a39182228a450c8df118d222e46f88dc9113237c450482591ca209243ec8b711111f8646487e090b3232443e47dd91b21f7242bc8d911150d7642c835c8fc7215c1ae400d8fc600323efc7df00191f9e3f3800c8fc31f8400647dd8fba003281ec17f01254076387901c9feb17247fa4f9d8e1e3e72488c41d122140163899004a05313a481442f98e220be27fdc3a11ff53f363238fcc9f931c4c7e44fad8e223eb27c6c7111f193e6e3878f9a9f1f1c3c7c74fa18e1e3e82572c70f15c93e463898f90854b1c4c1524169811e05a20b6c08f02d905be047816e8583024416042bb81220aea249c46f09251236237848c815b02340564f3588de3cd23c6c7110f190f3619783cc87970cbc1e547958e221e523c7c7110f1d0f1e19783c6857f024415f42bd81220af20b5c08f02d513b623884ec812f022c04b47398e1e1ce239ac70f0e691cce38787328f271c443c940bd866602f239bc70f0e6d0d4619683508c231c4c3084f3f8e263cfa30ac7130c291836389860c9e771c4c79d460f8e26183a309c7130c25123e237848e8bc711cc2f142218662088279cc7151e7102ae04680aa814f023405340938116024a28ec7150a39149638a85248a3f1c5428f45238e2a148a367c6cf20793ec62a68fb09f3319547cc50b18d22162c45ac8b5112322dc44850af90e61fc2856c719152942ae020821700590296097908905260a0481880a5040922e616e837a9127224c45c50a98ef21a42853c2e50d3d0296818808d089e0c6c1bd805f0149429622d90a180b24282851c44f05c60c92850c05b06f50b0e04882c28c7f180431f508d8062046403847f990ce1fe2044c297010f021c00780889eb7024433882db05791af6029908c84970d7435e8f5b10ad090e1258015048502a6046806105de02a284fc4e30af542760dc837aa1370024037509985320dea42dc35d10de216a839c72d0add206e46d881a905307bc03b90731051425e72c81751c5142561cc8462a127198c33085d70c294246020829104952e360468575037a2e32847c26f00ed423608e849f00e13d1e1978f46971b05ac00d80a697171d3c3c84b7797162ddc3d18b8ca1170bac1bd508980ae00fc03f50878f0e0bc43505085873641b40a143c9865e10ac1e45083823a01c2840cd4102ea34ea290c71509c2152c290507f865e0f2283ec7150a41234621b8316914f23444535067801e419a83dc4e10db9231e46386bca0f319c43505077803a0912833c01d0481206640c906703d1) (ReplayFast.packedGroup 6 0x402601f9008a523097c17d4fdf9ee201547ef90bc912b201444a4f9d9f3a3e6c03f48d185962342947c2131ecd0aee1bd908b07720aea8ffc18523fd0ac610982b0a51b060c7d2528b830e025a90dc46f243522ee30082d111754a262e184d6a1b705cc86d5287872a0d320c7c18f01254a16009816ca5070174041528187560ac293fc055217949f60218f8aa4f70b948f150c5816a43142bb9279a26a13ec07552778ef22a0283bc00f20ed452e00e8b5b09211a3644088930d1942e6019914a917742e481d4843908622ea93ac4af00ba1242939c5d70c19202603a8809019549c68728074a4df003c7c54f6980a612847b490e5217949b64108841056149ae1c9834ca4d306340495267868e0902932c66b24a9498e2f985ed0db942c60538f9503360b34858526183ea236a42dc32b0832216a92fc1a7174149761de82bea4b717c47bb512380aa3d4443c9123013d496616c8f8b001e3e521a4c3490db9464690980552322220a876c49f00a614248768480a4af16ec26b4553897200f42a9920ca36f3d3c7c481570556066c8db5255842e0ef416052538956135a81dc05309050836053820d00be018481d52518a92147a927c4ab09f949362f88682a067020424781012065492e05d84eca493170426a5247836a236a922c7690d05490e22a8287064d477e1c191dea4830e1438f515b80ca456a91fc1bd02dd48f63bc868ca477014c24d8070a473009c00a80eea46f085c1244e718b6a16bc7385235884e48ba919c46f09a548c6031848ea45f0e6c233522d820241f2915c37106c2052a914c0532241489e2b18144911322244665225844e08a41fb5167942228142958a06a1bb072c19e502fa2ce01fa80ec3d314bd2eee0589012974b00241164b97835240ba5b6c53d0dca1c7a58ec6fb0ed92c6e2b2901c87df1664219879287d7149c28f853087bf0fac1f783df17752c6658d83db16320f4458e43db96360f541ed8b968c7718ec5b8861f16d92e8602690dd00e52e7e303869f05e6018c24984910962147a58dcb1b172a0f9c5cf4b9ba44a2e945cd83d1174148969128b9f07ba2e5a912c3d707d22e5276ec49b1db93be669084a51df1487e071921ea157132426790aaa447041401652218c12124a90fc70306a5468e1658d4ca313405c44b40a380aa028a5b5c4a70932344253eca2d0c7629f2316c62d16d52f8e37391889703233c45e4b338c4e2cca31dc6390c462f8a310c6210c6e18ec5c04d058e5a12f42b64bfb8e261c4434e4bef80aa01346824bed809a01ca5f5c4cd012600541604be580ca12425f0c04701d12f7e05980e895bf44dc44ecf4d202514c656f889d17be14c42968bee97bf2fb429d8bfa913b14f444e853717d518d63248fc88c63011c07680eb065a468a316c6310c6a18ec3168b7c8c6b18c45c28635181518c631b863d0c622dea5b7d0a101092dae5b58b6f17be18cc5f24b6f8c5e18e45f04b6b96de2dc43158b6aa43b06f4822521b80c622b2838c03d01010ba616082bd08520ba41bd505581224152083c10701fa02027aec081010609547ae41418102020c83882550281486601e8f8aa39705b48e5816aa42f1de42c5521588ae0c8a909c50924230154240520f8cd60b02906c4af09ad482e098845b041d48260d680a6a40f06b48225205826a0d040745203804e0b02900c11502e602c406688071ea2458a8ffc0b5077a05b28fec4b3010a156424751fb8936346a8fcc25f0c1d47de3a285951f5947d6016903904b20dea2a6c4e10a9a41f23a3c7470e92134a8f9c3a30ab2052a8f8c41d0ef947be007801d049147b617881b3015547ae16882aea3d312d402e8292a3cf108483f51e58402100c23351e380c63e522a9c05d091e154c04040df8812037a8f0c5390e3d477e063811e8793057c1e444459fb611128eec6650cfd476e3a287908c83180432051d98f0a1a8a320c6410fca22028ebc74b058147562198794a3a713b489551d1a056168c219878ea39f199433d51cd906e21428c0d1812169472e2158866a39306d410651c7899a19f27a9c2cd1ea520d679b88891069471602f8fa2a3871c747ed8442a28b00c48a2412b827e04ac1bd50dda1ba1fba0d7c17d035e42d28e0c70f0cb944ae341867d0e8e44aa8dfc28b064d46f60da80a6a377133433d51b98dae19da8dbc2cd015546d610987dea367046406651b188c20c9a40fc0b1103d46be1098230a23b199417280a9223a19f22d2c5bf0b4946b60da85a6a357069c050506188de41828d4c575039945ce8b984d2a34f199435051a5907201da8d1c0b306f546863a5907e8d7b127c35e519f84c20c828cec8b9233707040535199803a0af28cbc5d70db946562b9867509a5464e25e8086a32320148aa50d9823a43628c7d043085e418a8c6c2d30141462e02e846f096622b28c4c3850e39454e058803922a5461e28991850c1e124a8a9d153100e3d3c0aa518588de12c44565183816245b2216c751085a1e3a8c0c42b02d945fe43e887ea2fb00c402691450fde3d448ac5071a0e202028b1c19f205d4366026916297bb14245ee481f80aa067c3ef90d8801b207c006517b80ae22e41408135211142660848522850b0a1484c4141828204b41bd48b9814e22e47ca5179872a0d428bbc429078d42de02b90b682a70e9c0a9508b85ce))) (q (q (ReplayFast.packedGroup 6 0x5b2819c4b7206502260978088a74b121429853a38e1e1c443ec53a18d9617d29cfd11102dd4e762e684dca7371ffc42c9212896b12d49414f878c0e3e1a9cccd25092e34529cbc72d0cc54b961a392e4820f015c83181072089327699b8c9ca72b16c49ae53939e2a179c744536f81664dba9c8c32d01dd4e3e2de85151a094e3617680aca313097c30945b7a31216da77cc39106f5346e77c84a3094e346a9c5c06309224e1e8f1825f1dc140f69c3903ca71302dc27d51eb875647aa9c3c00f24114e1674882c51d614e0e053801b01d20e441024343868603b29c0cec31d6e1804763537f8e2a1c442d4537d8f860be2993d02909254c7e387856ca0bb05d408a833720b9397e21c8e5ea0d305d49939069263d45b640d916c862f3d9c4228316a2af13cc8ab537b884e1e4a9bcc75307954dde3058492a6eb05d4993c3ab264d4dce2798e60a6e305dc85f536f816a07220c7c043031d4dae9b584c6a6db0eac0ba8b2aa6d7144c249431785a20b1c18b47298e521972352c7110e260bb433886a497c304d45f0536986e20dd417a5367858a46ba9b2c03f024a02cc075536386de07229b0c28d04fa0dea9afc2ed1f294d762848588a6b703f41bd4be186862f829acc2171e9d4d5e01680b321154d5609280b302194c7e0d1931e8397072c920535385da478a9a8c42905e94d3e08490f4a63f05d482f48e583860bc447251fb85da418a76ec1bd263e05ba688cedd23f63442942c17903dd16260d1858897d70ef40c38beb250a024a972c0b5030a2f82770c8db25ca478a5b5cb6b1dc2126c69050a78cca429a0f5c43b03d54d3602b806309894d2e17080ab084a0c8a8b8c23f22e144660099118a6930cb41988248a68f167424953459e7e12b4307530f83324c3c0ca519b80be466a9a1ce8121aa3a7a9a0c46f0986243299fc4cd0cfd4cf603088b8a6770b84055533980c6236c0d888b8a66f1c4c38a8063092547062f8828b2382090c1969330a66b138427d41b385c206cc0565331a6620b7417090f72667116c14a8326a6633e54055832100be06cc141532f98de13cc65941c18cd619f2093c05f03821454059812702194cb63898492a4a31384928532b83361632994c05325e94c9e0d18156a64b0ccc197816ca647040c07e8be0a64306f4053531f8036029a98ec5c709a94c6e05a8185008e0d1c07851118af2444298cc2c121de0af2901c66b240548de0238347246d4c5e28886dca62b06d4055531380c23e52988c01700560902987c0b502dd4c36380834ea6171b0436885f8a1ef40c487b53098e2a04241bd5307881a057c20753058ed2476a8e0c71323814c0e0dc8282a14f181c853530186420c8c1cc82a0a5ff19f42fc92fd8df219fa97dc66b05824be48924c0f8c021a9c3bc8c0ea577115419352af905e08ca955c1252111470e07e81468a2f041428b50c582fa43121efc31123850f6e1ef83daa10700d4841515382e6454a7afc4bb1ebd48161c292baa4031eb49574edd894a3b728fdc49723f518ee01892008c43188431d51f3807e48128f2c39123c9478637291e084a718641294743870a4aaa20dc41b0e85231e08091f28807187446340e78806039a954c40525514be633590f096371f2c58d514d8ce6453290fc395243d037e37e80de8a9b04042a650298e2a40a27fdc6f31ff53d367a6815a953f2a7453b87af153d4bde22b8326a5eb126485e51fd80ba12bc7aa465f895a1362042c0850cbe198c1d1861523fa3d92979c5c309b54bc625784d8a5df108c17d52798cd619fa901c3bd240605a228bc1010a2e146c93c52ed8f221a82975c7010be922b623788ac9e933d2434e519581224652933c5d70c963cea7a7c04724cd05664038f4f02b14ba62d885090b11413e01f904e9eab01047aa52e7a08a418c972c42f05e94b8e0208291042e4b862f88244a5bf04f425f41e7822e079a819c5c909b92b7e1698ade8aa700f402e84af0aa640ca96ec82f10794b6e2f38a32a5b30a0c19352d78a2612c486852d5809a4552969c0632309415e2389056a2bb01348ae9082a5a312ac26c52cf89e627b28c1c1732305455e0b99156a59b448c3f752cb801208c28cfc2cd233d3e1e3388f86a5931a7c35184330cde4b1e2cc8790835f15d40d750e382ce438a962c265009a00cc9618072a423126c90852c38fde3d441d852c183f2020295fc057216545860d39160a57b12ec26c48678852219a95dd2ab03962f8a866d0cd01254ae605a8168a18311bc03390c0a56f1a6426951798dd21d043ad5081a1023572302c70301c645e2129c2530d12181295ac38d0e392db61c78b6ca03f0e3431c872289a31344048808d203e0bda959c5c909b54ac607b811e876b21741da51c3870e18e437387b923854abe37086390e394ab6376833aa5571b9c19c52a987224a9e37e834ea54b1f341ce8f64a4831b9c92052a38de21cca950c4310f251dfe39f877ea53f10a41e6529d88521a82157cf89055d1d763ae888b11991d0e3a1877ea5370e4c380823b06a50a4e2568292a52f1bdc94b5299884a119a1a8c39706a14a5e1cb8738a52b0e5c37b834e9faf084c1164947928e254a073c70301ce3f5a949c7690cfd245623784712459148648b89150059121e08584870a4105063df8f64820f10bc0408083020e050409a825506f5) (ReplayFast.packedGroup 6 0x2caaa06c047068e092207fc0fd01fe029aa05c79914e9500e33385e2a7ff0dd41b1814889cb040c0ae80d909c94fde7ca842f014d4fc62c884d2a7c306241d744e989d2041405e53d9946e28ac1848a24a6db109c2108756a607018c2484c23a41e486461150d5865e0ccc0d6817d02d13d2e7a590d4a5ff1b1c36d832d066603a4078813309f54afe14585f1048549c60c68096a0e704f425e9072972b0eac5ca4845865e0cb44224f67865e0cb4938484588ae102a035c00900d50c567b382d1108a0c52957c11513c130d6618819f18694a064678be2a12305840ca4b2f8be24242568c43726d9075e0c391a883a7075c0ed81d3165d075e56881d71545297e52f8a6907ba29d2939c14b01d130d60cd832f066630c461a81a702de15d462651a986d20db4197833302d246a499252718ed21032907c331065e483a936c289282146e608a811d18d5467e17286650d3d3b762ba8edc96632cc41ee8b2aa2770d7c1b6912f8ac6052a1cac0eb072a03c2880c28b0be249342048242a1b710d488050bd8a3e1b4c8dc50378212147a7b4c5dd0c1d2376152927316b60912420c2c921a91a3630093290d4e1de434647e791ba3d3a3eec28b0be24f6227ac2c9206d0ac610982b0833b09a47408ca9033913c614184779f460c9a134c0951acd098e0d1940d2305092e28492290ef221fc4488586833b359c93e8e59217a014c24d92590076025c7c58171001e11dc0c38e291bee329c6518e9f022a02c410987dd0fc21f9c3f78807103a220c03a80cd217e436c81d826304d213d4278819d049511de0b8803b1d9e064c74f8213059237dc6528115066e22cc77e8f6910820b34407934301a620f423b92ae856302c41d587e1107a0ac2883c2c9250142f60528d1ca16f15d40de816a9ed30c8c19080ad084a4c0a420c21310662104116919f21a93526019826b1ed122ce250805304d649c485e4271871a09c2458c6fd06a91a3e34788b1116620ec42c91070559190e3f2864282532d6c11081290925092e301824a98e712746394c75893a44ea639c50925d243ac8974c4592da08a44b840cb806e05e419b80ca911f05dc1d5858984260b2493690be82ab16c428481a30b1205d4446888f103621649f08154987b31d4639837a814b486405241f78bce3c82052c0a51af104a636b851e814b30f405292bf2432352462290b7051204a416e81f6a57f029461e9219208a136c0fc90b71a95029602b8c3d243202341119407208a4af426d81f5257e00fc97f90391896029295fd219257e35eca0384d9095e125461e84b9257a44c490c93f6a5571b2c2fc506ba0d620f28bdc2d9222930063bc8c00987b486402b9063014e0b849f8917b28064af426d84d909724aac14493ff1879500e8bd92192806502a8bdd3f1007e418c1708057014e48640468223280e4af426d84d909724bfc9ff9039189645ea97fc47309964bfaa05d21928164fc2a08c0412785503e30087190d4e3032a06c81b111a162aa01c2891a914ffe01f9219257e466c0dc93ff28054aae9f8921900ae422495581351892312c45c540ba556418c1708c45188645ea61ed06305c230f461d917aa7e34fc424a84d9280d50263ba8830a7e3486495f9407208a4af426c819b095e12e49f89409243a350469b8d6f22a634eaa04cd7b1a964fde69b8d6f1abe35d46bb85e727ed4fc626c84b927e24112a03d2191acd4fde01c84f30a124fdc23c54058cfe1a0c33385f8a8074dbc0e4819506ca03f48945401a60e06429ffc5d108b24f1c92287691f324c2c86453f1a16e0a2407e93f1064d04a602b81b3216e01049e18128a76306b49d84fef8d8a3fba642c7791521320e6418c8506f54ff67de840ca6e74dcc6eb431d81fa07220fbc057015a07dc18e53fb82de05ac0c083c6a7f31b5c30753f790e221e489753f58b2e147a9f9c16f02d60fec1934fbf8d923efa9f8c39b028d4fbe0c5834708154fb637f84fb0dae17e29f5c4f31c154fa62798f0c84f70a1c13d837aa7cf216441e53e580ba12bc24753e386ea0d8c0a353e1800e44829efd1f504ba0dea88cc11909e62b5a035c22d000e01ac06543ff848644648e383fea7bb0174257904ea3af475c98c53dba46613129ecc6830cfa3ddc19383210cce4a9479f865ca7af1bc43b7528184264a02895c6830ed644aa9eac407064d2ff628485af0ef22ff29e9c5e50381474e8e391d2a7a3471c2bb9000a79f1d7c36e53cd8d9a13ea90bc1a9242d4f2e1d18565028d4f2689e87370de6091a9e0c4270d410b7e16f93c0a7230ccc9c84f5589723d5285ac18521691986389870f0cc14f1e22c8326a78b0de41b38146a7870cb41988240a50712bc94153c185c60dea9dfc5c11ccd4ef623985dd09a54eee22a8324a77312dc92b53b78b5a137277cc32d1df141e616d9078a76b116418f53b381fa050a96ed2dd235d4b7e03f92df01054ec60c08204a73315ec26951c98af20f1c0b44eed89b2136c2e484c49dcf4c5417085bf036a4dfc8de8061025643dc22d91c89a4f4e64252849b1dc9345e68b84a309323b9268bcf0b092e3bb2689cee71a2e128c24c8d129a2f3b9c69384971a2d3b9e25384a509363b9a9d7c60721a22f9434e8f490a3e1b4c3c853ad803a005404053ab8da61db29d4c6f90ed9409e0269026a74f1c4435143ff87fe)) (q (ReplayFast.packedGroup 6 0x132c5be4c0b88e2140a604cb6b14592dfe3cc8a3c96fb19fc2fd4b379a9635641628d4e966b109c3c84b33884e1f1c2354a8d9a7634dc0b98d4094431d3c7bc427d808209f2403cf51100d286626784c9005928565bc8c5284fb09f410a4a1386ee4cf23bfc4f31c61107e2c1841f0efd1a2e34591f08c5314e43d1862891c7284c50a87991421106e80b841a8c531c6c471841a8b0318a42c08a210afe28622c0c5810b062a3258bc0a705e5177e2ef8b5b09621852548c42503912a2e211825d1df129f60339376842b08541224a1b89b2359a31ecb7d1ab918a65488a8b0b0a286a312c5f10cc518863148a7d0c42189431e8b7e96272c5c5998b130c3e2c52599c63916652c5e58b8b370c462cd2314ca7d0c4230343148b8492cf080c89746338bca18cc4b34b7d9fda34da319c6330c5625924b3c96713aa18bc4e34b7996f23cf46058b7d1811445e2848912a18b018405350af80c20b74056502b8a523b4280fc38d0e4128368fc8492941709ac2f38075215e11e2503c13d2325280e09790c4896704f402e84b320e11a6626685ab20561a6421885c10f1d237e2cd869c9137125c8c8488d812219ac97c82170cfa19fc2f985ed23ae1d2c82b86dd0aee134a31ac5b11119150633280a905ca467c31a80ab0d42037433d448780aa445a16dc7331f1e1bc433d40fb834e4632071c2db11bd036e29b92b081af284406b8a0b0dc6283a06bca11141e035c4fc90cf282a407c31c8a1313fa149c38e86fd0dca281406d921f28e1036e29384fd11e223bc07180db13be45c42a085371406121c50340d7942223c4477889b13fa49045f185270c2e18dc30f8a03141a095c7e485d7090a122450391670a6e1bfc4ef85f9073e01f47a280d701f5226e94d87010476226ca37871d0e461b942938a0501c651c64ef8537266a281aa37c61f141a23562eb85f88dc71b8c315871c9137185c38e87230dc61b945058a050cae038c501854113bd1e0646a889b0b71107634587a1083a1c744718780a8db1d343c64f7b811a3deaa35c8db014e017c291475d8dce1d745f153cf8cd60afa11ac235225a1d942f78682846b19f433f85ef0bd64f3a117c03300dd001611a8005045d4c663aa9318a89751a473b944b19f551a6a348ec304ca34b2a34c26704d6342a929c5c724a54d76576909e9eeb0b540d48f74a2db4f9c914488d834612749ae90eb111a001c8b65467845201d2a32c46f098951663179458a8c71b5c368857aa73316d42d98f088bc300ac11086d70da217849cc4c078dae1b0c27d4b7d8c462df25bccb79180e2dec30d8b7e980f18cc3138c0696f318e430f862b16f151865c0871c8c9f193c80248e98d0e23a2a2fc6851e7d122e814802d0916042c29148e98efa1ad445f88e8a8bb12dc2e8545b84b6177c110545984523a3a68cc47d1a313d2e1b7836105350b3e16783b1058a3d2a45dc6a91175515e350869d04be1842a2ad22b0639033605881770199484e24b9212a8a70bbc84e5179914e22f2436c7b307ae110c4369178a8a30cb41c9837a8897192487e444788960d5c2234fff8dce3ffc5f1544f88863f6c5f14bbd87a60fb41f28bbc8c87190c440544d84ca512e1378e8e97a31ddc5e8544983a206729aac4b7272d4d1612f9344a6734cdc99c528f858a4a3a10cc5ed043121160c68844a30302d48c050a18dde428215ac25905693d9e22c8f668a3315c428c520180b24d52867c38d24012f5e0848bd6820b04148675173811e45ca404c0311011511e3a684d2a88b16ec26d40798ffe09bc03c5229893e48a2a21c49d1fbd51060cf9152916700cc4594bdb8a1212745ed543f822a50b2a1ec1ad11b5445e350869d059a17fc88b50f7815247b487b543b8b92494aa01c03304ca01ca10cc2190c12500a88ed0b300c64472a1cc1630581471685980a9238950de045866b1f16134c00a90e305810c563548314a86b1a747a48b8aa4a33dac24d92cca24710fc76d508f95da439a5fcc49b22450b0e046935f0ce20bb400e801f09a602ac87182c297ef129c8474bd78b2e49425e4c4bb27392f1e5eb8ad70a6e2f525e2cbc5178e2f243d98bf8978f1e6c3d48bc6978b2fd45e2879f17ed50ce2798df4a0630cb41c99030a8630c4451152c1a08a015c960540b9f5e1bfc36b84fa982f4f3458c936097a713cc69b4bd197a62f4460b940a97a71e843d4879b17a5305e3dc87a50f5e305aa17c36d0db6147a862c03f2189079e2d881e6a85b069c813542b893e014c91490e5a1ca4232a14c0a70156003c12e8f33270643da974c69704be3da2875d12121d64ba2a13c17f075d5096288857aa84715d40479232a843061c5c65351a64206f476e806126a202aaa0fc1bd0b4d50767c580152631465e2b88573099a1e148ee867d0d3a1d948cb500f8b7a403aa0dc76923b950662c984daa82f061c04c42af87560abc9abc86107e5214e12d85df0c21208e046821726ad05ee19d817b1046214aa0ac63917c50ad615a8220a827159489e5411873a1bcc3e88736a1430e0c063833c97c313f405a8be1011e4f3458c8aed00824284a0880e3024a0dec9b08215048e00b437f9056a82313f405a808f279a2c64576913525ca13ec82b84e3005a05b410b83c6a79b1afc9e64b198db61b1c27d43db96320f6ca088b2507a62c9aa08c3e507b2) (ReplayFast.packedGroup 6 0x487a97acb130f9e487e02284db1acd2c4e02285f1162635da617c05525e92c4ea378b1309b51d263a4921e962701146b3823d0df2005c0088a1b0e8e1dbca3886790be217b461792ad162651dc25585d125ee4fd2a3bd4750c192c4e50d8047008208f402280170022003c00985ed0be219e437c947709a61d1c640876f09261314776856128f22c4c0c881610802312c9cf5479951a15dc6259262a8ef286c020800f0be2130c263854f092551c650d8041002e004400785f10cf24ab4a38947726d6130aa3bc5bb09a613142c78492a82b35046ae81791a6d286e0228a1a87b70f6ca0a547597863f2434e54738be235da61dc7cd187551c63898017002219e426987470ae2498aa37c0451acd50c62b99262a83f13cc6fb45698e1e15a2a02d431149d0c1e5278a23060e28fa617d2ad0e8a1c4411f8047008a005c00885ed0cf21be4931940509a615dca0f8b8b185e10c411e831f27eb010402285f11afa337c6bb8d590d5a4fd2a0fc7690f86065c7a383db1ab9505619389f91d6950163888a2109a54fd6137823d146d4ab604a8c4899031c543a48c8094f7078c53d4b63a52e2d8c077529b873e4a6a5f3c0c717cd30f63a28407187947363a58772a2f315d4a0f4fdb87f60f227dcc6ff1e6f138c27d4101820203f42d54cbf884a108c055438b81ea105442a4275871609d48e690a0978f0c6c65f433986722f1c79b48a382124fd2428c15f08562dda408c62b0456481235dc38908923f6c37146b58d12094c8bc86b48a17214445185e881b70e3c3d180f701b614dc40888171f72235c28586bb0e3d072e37387a303960cea8b5d16b01592f9e1c192ac84bf1c4c12f837a97871a7412f86a097832f0c5f383d71781214e429861108e600b29bbc6650d394d6e029811900e90c5e21c82c7062d4cf63af867aa63f00ec8d752dda5ba4a3a20dc41b112d4466831825525cd354e01d91189183354c4608d4ca5631c5498f529b84aa3092104c1b50411488e1a3840ea1cb1c54389848c839b4394994417b86ca0d840e640c9819205ea90fc57724c5480e00b8f8aa3e3468433f4fff870a3ffa8f3c70101e1477e3af876520ad475e323869ca3431d8c3b59056a12b3d2c84a519f8cd6022c1769115057e007401580ad21c640d28c9c2650066315a88cc5e7235d40de2ce90368303060490150e1879a42ae33586809f97199416d4fa98aea05aa7b7c65f0fb93d6e273859b0af53d368eb867e997f0e6412a829a996706a47a68b96992f316c5f64c8f8cea0efc8784c8980ae42aa643c57109a5283e2f78a0f0cfd3206273926298ef4fdc17a4bb5976a4a845f4469385a61de43494c6ba7ee0722033c0670c161242634c2cd22291a3e168868e98b71fec04f4c57809a2fb43fd8f6e98a711643ea4c519ec63d6a351c1c908661a8c626c6a10bba18425cec2c91739150626d84d905ca478c2a04c43898e48c2507c7630db927e64fc8a0f06222802411c047104530fe19484151eb2308a3dfc7bf23b530f63e790e6888b1eec2224c3b873a1cd25cac39d0fa22e52619c75502c6479a617c427171511161c481e1088a4782450c6e509be2282614c42f21c13096217935a98471bb41f48338984310247e94c1f8f8610142324c1d8746314a1a8c6f706a1306e0af83c486a71bdc1cb83528217042c9114c19880a1f342324bc7914621425cac6f50aba1cda0edc53b01ea076c8ef412181ee137c063850d1f9604825bbc40123412116a368feb0cfd12d601e82970969140607580ef068e0652125c5af04950cc68b88c93183e0cc46178c191836025c04a8c23108a05fc6108c25172a3072198cc93183e0cc48b886c706d60da41af86db06da0cb4624927d108a3ea42808bc716ee32e461e8ed709e6309e08c833715852f1e60f8c931892211404a927d0662483c04b817f178e31ac6448c97191e2e5463b4bc7984e312425284db1926309c93e8331183e4cbc04b92f3285e1b1c36d850106be0db48b88fa9108a025436a85cd04021cdc3b78327178e501432b8682983f3124198927d265e307c93e8c1b066231ac8f886c70db614041b6917106be052c4f64c1ba2e2306c93e8c18983f0db48b8833106be052c61386c706d61b6c19680bf0a0230cc6148c1f183213cc08b809515722b0c610822504562aac56e82a1186f195c26c4c35880e1dba619c36d22e20cc41af814b0d8e1b6c05f8501196604649674c27a2e2309c1988ca1094a1b1c1af86db06da0cb46218fa9012a3e2c643804318d2140408c911909e6131c55c8ac30456089456e8657155530c624d903a972b0cbc19682c9066e2e52198cca52566511436c881506d61364255861122e21b1c1af8331190230dc04a84db0bf20a8490f43318db20dac2558611092a4a6c01a917119261b1c1af8331012a136c2fc82a10ac22de465f43318db20dac3088c5118aa313461f833109b6467c2e38c570d1a316a198c331065a30c461a925f204e098413581151876464c619529ba2e230aa91fc4ab0921487e2b08b78a3e346e408c8c6695cf1e845735193808e09028c6c4b909b145c690c8c48a25f1f0433d424b893e092a7f6c32f066615d491f4f3d866e2792646c77904c5301625d9288969f179c5a74b77812a32325afcb5f16ee1e7c3d787b51809314e2b28736981b166c5c54b7d88e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee01c9156824349b409d411388e611bc32740c5a7ea14fc1c3855d01ee0e7438780c5022611cc2378121245a119c1b4836f084e1084a409057067a26244c786150dbe1bcc1ee838b204605aa090c38701ee132c09089a320461584329913d279219ec90182299a9a25fc4b189610456257a0b5c9d912d6274c4e58989070208a419c4121870e157407b811308de05ac19e8a81071626bc4c494111ff63f3429385510aca25ac4e989bb12760e04090416b818a03dc1c3839d16661c3c17f833120e2157413f838701ee109c06286f329064794970816b11e109fe48c890d08ea243a13cc1a91c3105ae00b80290aba504c07594891519031607b8351073a0e1c2ae83e302d6031436386d50e6e16fc7d6416b822624aa062c44d079e0804014855d002e080c07584c903f605ac1ce870f0056007c23789cf021a0dec12682e9120e0314462913d06a609fc2b08279048a3f34489890d123a11f477742e9899600ac3a8842d05d20f32062c029002e03ac264816b0656256c498894312fa05440628dd2865700a400b8093099205ac1958d3b02a223d2195c32b129624fc497894f08320e0c07a8be70e1a3d621f1c2010052005c10180eb012613240fd816b0b5a18f41944387a7ea00ac00b801f005224843d8852086bb3b5c1ae894107c625ba1aec3f107c2251207bc0f712150d4649293f50f5a2482194d46f040223c213ac5970391044e089892928e24fd2089c77727ea00ac00b835d070e157413a833d0652261c37783511f42504430b89c908ea044c4cf435188de149c2a885610aca26e44cf893908ea0e0c4e48ffb1f9a25a409089d0867b1574196835086534fd43cd83870aba09d423789830652149c2a885610aca26d44cd893728ca0e0c7fd8fcd12ca2734090c06d08fa0482194d3f5070e157413a86eb0f360d7401580171f42504430b94651336044e811864d048e044a13ac9ad0f3626a2089c77709961a749fa81131392275c4c3896913a20e04114868708063a2c45284f3109e0cf2089c77709961a74384879b0e7e260c4e28965139a0ca411485d504a2044c48a89b509be1fb444f85e88227260c1c0832909de1c2400b802901de24dc06390a104ea379c6ef884d0ef6044c42a4387870e1e6c3ce89bc870f275c3d389c086a31c3c26584c9002e00a4a0986f720ae1d5c21083f923ca03ac1a8435d81ee4fd44cc879b13290c16238846f0b2a153c28e40f792524fd43da830528f6157407b93f50f6611cc23789dd13522714a328f410dd6266c4e690230ac251e42ea8965227a260c114850b184503de9fa87b3086a11cc238846f1ff61bcc7e68c1d13ba26a44b28937139a273c7dd86eb070e1c2c12889b5131a137c07b852d065610441eb885506ba213444390070a1a260c23e899711890c16a3d93f5060a522c2ae89dd27ea1ecc265846f07de1bd42208fcd0d3d1bd64d1864d25911106a32899a871726844e58475135d0c169fa87b528f64fd43d9847308e227744bc895d0aba273c20989a9136a1c3407c86f5138a3fec3798965183a3eec1c3824f060a24dc4c681d906560f5c1c584408deb4fd43d984751336408c2b08965227a0e1c1278983045230fa2aec4710dea157427d52c788664b1aa45c7b527e951964e284751351268e2b089a328c91c0e23887030a051ed63da89d70f7a27023dac7b30f6a26f2a44c09906a5521e2af84faa5c31324014816d25c205aaa42c7bd0f762752a3dd47b27e9273e238846f139d520e23985f50bf6195498853c98056005c1ce93c8a43f00ac00b86f9243d3e162028f84a903132c9e0c423278151fe0c1818508ce4a64210930ea5c316647e3455f802e00a4074855f01e145fe26d8c458ac21362319c63322fd0d664d589a90f4226ba13cc02b002e4b82139c27906b209ca4bfcc45044a089c4bf4997932e194c4cd547d8df613ea4d8c52b13614f5e3a593d6a8f71ebc49249cf8aa2165428e49c3939e18ac4e154798c3218744b254778e221d1482b4c2386fe308aa38c7991249189e31388f8a6db1bcc2fc45678ace01fa916c4cb09920e749b68466932f265c4eb89d50f5e265229fc53f1241277691687a90f662772916c9d90f3e275a4edc7a91255265e4ed89990f5a265a4edc7b90f66276a29fc9250f5a24a2297c52708e211bc492853f0a5e23b49168912a8df00ac00b801f005214829fad2031af94e2600b801f0101189e3138924a683400433d52f584ae1852956c91d0d0e24aa90fc6fd048d262e810908292f725ec1ee898aa3e303842af84fca2ff27144b18639138d25b61e983d112d941c626591f0a0bf185c25f890ca02304f425e90709f3b11bc5b59340934b09bc62b4933934a24cc4d549a3802e007c7ce493388e211bc29f852f126648b44d14fb38df217d2640d08b22d51fa607b838f0a6e1fa438f4b3186ca40422a4c5ab0b4e152483e4b2da2fe15121f4cb3107a20fa45964b1386da0d7c0a44a1b89fa13b23f3c055034e02748af905e8e9303b49c480e887b7011c1a3818b0fcd02ee19980bb24c508fe2f88a1b16261da40238041047a011497a8327047e131c90f85cb282a06644fc8d58847f4fd497a8679255a2c4c3b4823f008e08f40228011001e48cc26d8c810b9a124ca0a81990e260f6c3a4888d1f654fd62f88a1b1626010426284c30b8e) (ReplayFast.packedGroup 6 0x24941fc94610d5d0fe630f89b31302269c35a893486bb27544da893713061ad44d4434981ee095411284d90976044c14e83a104a6136c49480c10cc21704265867b06920c161fc830513a90d2623784710a3a3bd479691171e290c161fc89cd0c362712089c4d900fa12ec13980f704aa094c49480c109b6173411284cb08e6005c00f802902260d745fd8f490d3a1e0c58b87c5060a025433f834904763ebc20793070a0206421a4c4730056005c238824926920d221aed2e705ed0c16139892901821f5407b811304aa007c1128431162e0bcc8a191690e22136403e89290182198426d85cd0996005c7c5867f06ba0a3400b8195033206e4a298c172721044e14684d900fa12ec139846f08e2136c49480c10b82198428e80f704aa1734265802b003e00a404a830502261f54388843105820cbc3a8907f26c204341e48be10c62505447843f99386186430f89c6822700ac00b8112860b11bc238851d0056005c18287d50227044c94b8248860b132c87883b9065e495400f80290e2243fc1bd9047038e0432139c4db125203042e0866101ee095426c82530b9a0894265801f0732108c3e484630d3a480c97782f5014e09cc25d829d21e249546478fdb07f207249918a8d11e109ce265802b002e11bc2628bc70cae43c41fc824884a711cc2378708848f16146ba40f7899603dc3508271125224ac4808921123a1e6c48888e7114e233c12989190226249430f8be3120608ec3808b7c8227195412340f78226109c07b8789060a1f14494827312150c16089842701ee1e1c49484491201044e49480c102261f243e3830486130c2416982d11b5d0c263868db2860b007c0158017005224044908521124a14bc18486e1124203043cb84cb08e611bc342869f04ae184430b830486131b84060879704e22474344861f060b1c6c46988bf0d5d09c6239846f25e9044e49480c1044a132c485890112420c24182827104e6044c3e2869f123a136c299427392022484184841301821e5c265847308de249437083890dea1a7c12b86110c2e1944325871d170209ca37ac3890dc203043cb90ff120e0f5c4368443123221ac93388cf123a187c38e4271844a242c49083091926030400b801f0afa1e1482684490f8a16642ca85bd124a23d448986f504e20e240ea80f90102243447891f10c6e1c844874305844a240448589210612324c49480c108de0c143c284490b8a16f472486f51c9a125c48644499216248418480c1044a1f6c089891d0d123b1a182c90112162484184841301820894265830520a211243ed81130d3e2474299c6891d791126060879708e211bc2e587c50a3a249448986e10712112443588cf0e3e1c74299905e860b08942378e491ca21d5c26d84d90cc20c1488b8e4c8eaf089472546f5a09a1c4400f802908de12fc26086f5050a01f42cc859502191c3616a8e968e13194430846f588de136c3ed8659097d1ba6264847108de1474371d07d0212169a35ac0c70fd11ac61c290dd2481196e238846f02121492327c6ed0dc226122f4c2551f29175617b842925f1159e38085f888bb00ac00b801f0052242c29081e311d90ed6492890707121c7420883d7076a232a13bc0f70f2e24a448e89251232242c37083890baa1c7444485e8849f11bc24a84d916d5091e26584730de619fc2fa4225848e089417f892901820a5c12782710e5a149c3cb8617124a1b8438d88d3117e1adc49042738c2e2484060879708e611bc32d86150d0a1ac2127c617018224843cb82ff09b2195c32c86511232249448e86b50d6e240445e831b119e242c1c486e2848f24a4060846f048e1bac7ce424788de11cc1129005123a248414482470c3e1864492864f1231091e26580171f1619fc6c0422585fe23e44948225048e249449090cf11a622fc31c8708848f03043cb82ff048e185c490824f04e2136c26c87d10f8a1934485892b0dea2472138c46f09823444486424f8c2e23e400b801f00d2020c329864d12322474374824f044e23f2127c83504e5091e00b801f08de091c7ce84bf0105091e94b890311f200ac00b801f08de248426c84c500fe2d743798919048e5162112c70d044a09c4492424d802e007c126422592521c341128527018223e417f87170dc224843ed87d50c72171c1278f9d00d209da112c8f904e224941128639124109c600b801f22fe3e74126c56701050896060845d08b21e5c47c82ff0dc24ad4469883711f200ac00b846f11fa08947478271048a09341288fc9123908961118225044e240c9868918849f11cc237824f04a224047a0891c8e1b24a4060872d11f2248449290cf11a622fc30b82ff0e1303043cb86b68bf711cc36f86e90dc217ec4e346f786ea0d8c0a546f58e7e105c47446eb89b613642e384c48cc3171c26d464f88e64db21c5c4cd23a1041e1c581068bbf1bcca41453f8a4e24ca286c0352475142e334933c89bf029488c447d858e47aa226c471190d11062138c1e885b0e5c60c441f8706401a20cc08b2069100e3888a2087e30b9c98943ef894222ea1f1c39b12cd0e2e96084d68277045c09d43878ab63ee21c0c79d083d096e12d85de86a31bc461d433d87f630ca19cc4e7206d0316213937c81831d64062406b905e0302000c00100d50ac616482b0865704c49c142e98cc2424a0b5c03320b9)) (q (ReplayFast.packedGroup 6 0xac00b801f0052039c0a791cb264a0f0c48588f10a42078407c890306fe0f9c0a886df0df603244874151805600a400b801f0a4201f4264847308e251dc36e892b207e089476940f9805600a400b801f0a4201f4264847308e21bf4a3b86dd125640fc1128cbc81cf039c062807d0056005c00f8029041644cc483890b11e214841ea863d0266245406d89132056243a073d08111e1036e238947c818b03e4062807d0056005c00f8029121e05440e881fd045218147f38391088223b405f892b01ce10b423289250f2e1f3c1c789210a42089429780db12261ba42a5890d0c6e1e0439140e781f201f41148391088224ac062890f01ce005c04984c908e211bc1b884250a9223d42928247122508a60a8807d018a243c37d80e7039507f60a8807d018a243c37d80e7080a072e00b84710052140c7f884fa82a301f4062890f0df6039c47880f9002e024c26584c908e600ac238802908de07f420283fd02da241c47e82c1045251dc0e58b31049e11ac1b98423084a1b74480854911ea2bb428182a90a4a05442af85811c3d093e1fe802b09960b0420283670732468498888c0839701f4062890f0df6039c4788017012603e40fe822928ee24ac2028903079e00ac238801f00521f3c3e68521124a14bc2818385017e072a114c0e7002e024c62441fd88e611c408f81fd0dba0d7c1be41fd86ce0dcc23140f9802e039c04980c500fa132c2648473005611c400f802905fe03e43e187cf08c21164198890f0a4224ac47889210df6089408f86dd0e262fec81f8252823f1324014874b02da420207cc11f01f24fd41da8916823f0bfc198807d04521beca3b892a81f30314487811f05fe0cc4073807d099611c400f86fb0a0613eca3b855f0ab61014954900901f2268208fc77727ea005c0738093018a01f42648029023e1e840fe840507fa115c0b6824f172a2c6c4a580ef1519093e238895506b22a3437d9486849b1c3c49241fda7ea031403e8471003e1dc40fe824d06b21bec28184fb0ab64022126c07d254a2c6c2b0938883fb005c0738093018a01f4264802903fa26ac4a58b1b27ae03ac0b6863c83fb039c03e84cb08e2157437d850309f6156c2af899d255243cc127411f81ce031403e84cb08e2007c4d486fb0a0613ec2ad855f2012266c20292a901f3093c879877081cf01f400b8029080e047c12693f501ce03e490181fd23ca48bc23380ef073a30f449589250f422482073c0e7122d0936073807d0f9e245a0fec40709921084212930e81cf09340fe9203023e01f420384710452039c37d8c0b09f6065419487cd04e2249429380bf11da240c48388fd071e0f640e5427180fa08a420386fb08e21ddc2d684cb08e600ac197874b08420f1c36e827105790ca637d8c0b09924fd4a3f87a3073a24920fec07d018a07f213fc7c3246907f648780e181c207f2126c07d080e031449587c30e8a439c4874229818a243a0fec6fb1815047e0f981fd03a201f42038171018a11c4487832911da23d449080e70df613ec60580f51206149c05f8383023e205c46b82290f2e1e9c8738745125508a603e93f524821f3449240f980fa101c100920303310096239846f004a1832062c0c500fa11cc015801708e2007c014822927ea0934388874501f21484490827f0f6e1b74378892481f3248403e824d01ba23d48fb891301f2109c11491db0afa1d1438880c504c211cc238827f0dba1be43788633203e249213fc3490661093611493f5018a0984277807d099611bc49583f9122e24843d08925254a0d4458d824d0ac21544476827f121a244c03686470d3a24749568d1887f34fd41dac7a7124108a6062826100fa11cc015801708e2007c01487c30f9e1f34490892b0a42249431c838d0dca089420e86291202241c197874b1f1609c48ef86dd0df21bf490f822884e324ac0158029002e007c29082251242132c264903f17f611cc2378f3f04a74ab46664225844a094a062c4ef00fa23e41da80c504e224ac49083f90f9e136c03e80c5255a32bc65691df1dfd0fe603e93f50f4224947e186590caa09fa1dac8f909de132c1fc8025076a1a721fcd48108260e6403e84cb08e600ac00f846f0f86476c232846b237a0ff41608ffd07f1104e265847308de0c6c1fcc69f200a0ed6325865104fd0df61b4846286bb179c76542258afa15fc32d891280fb0d7403e8225002e3e2c6ad435d899619fa03ec07d11f224841a4c30d11f909de39f875c84e71b9c35842538b0623d2012c4cb002e009400f802908de044e5e188530d3901f6265867f00f903de76b91a31ab5030638787110fa901f677f892901ee095426c825304e60304330846f00fa131430b86570cb2044c11182768227248426c892901821984237807d098a196449280f704aa089403e829b06fa24a426c80c10cc211bc26286590996195c33d85fb04e61f54218861709b617043cb871d11a622fc0898aed0f2a1a143574113919a222c07b8255044a01f414d839306be24a426c80c10cc211bc26286590996195c33d85fb04e61f5421887110c2e1e5c23984710e0a3eec36e873d0f060bd4153875b12f603043cb83b480fb09cc237847109b624a406085c10cc2147407b825509b2094c3cb822500d212ec03e8113053a0d841be83a107261f54327834926164fb43ca868506ba) (ReplayFast.packedGroup 6 0xfd22a5c2651741152604a8e768a7f00dc8da453988024382299cdc9014a34b20d4c055035114be3358f631e9914a61d591b68a430b2c76b4343868618c2269c57306a1090600e805915160902265c5730cde0d42264c3bd1db9122e0528d3088e704546c7447188863b2421d8eb488df1e7c54c4465806e0ac2230c2d1251e210c85442cf80aa0b3a22ec1151c0111269468e00888f0e24212444580661af2221c4372245110601e80571eba418a216c2ed057910965fd8f7906a10fd60ba83f4869301541a4442382ee386220ec76323b910661df82c0882f0e242bd4017802e444a20ac01721bd104e00b8c28880b005c9ef410b802e042a1fcc01708310f9e00b8f7a87bf005c24543d5802e50da1e5c017229d0f0e00b93f08773005c41143b7802e4ada1dac01720a90e3e00b90388713005c3a34385802e47d21c1c01722e50dfe00b919486fb005c7b64359802e3d121a8c01709a5035600b80d4805b005c01642bf87720bac15f434f826e42221a4c2d521750cee163868e84fb0a2405292e30be246fc190827d1ead0c1616490c283532274885415b875606a489b87fd103620ec182815a865315c4800430580160aaa154d319058109c63aa83ca84b70a549dd42579016000a129c2ed1ec64452127c66b1e99093638993a6848f49bc8594229848a189412d865c844b1b142bd420f82fa4ae2105c2570c963f220eec0171191075693e8d6e83a7074c0ee81d903aa2a920fec08f0af24182069c6ff20f5033e75f84f31be1000e0698003019d07861d58e188397005c5c594470f2105463168fc90c410506255923082670af47da9124823f023404882f681f31c542b440e79e423b143548f2681c34fa49f58e0281b70d9483640c99cc6045470140c58cb22b9203ec55b09f900a684b8ece804b061c049401f8e8210441db4017804a4fd400f80c500fa005c01480db1216248448180c90f72037449288f50aba1bc458d890f28ee23b4077835f06d2031c0ec814123b616fc63340db80fa0cb437e9477019300949fa80c51216276c4904025803e031403e84cb08e611c43cb87cb0f8204cc01285ff0d3a03241c480e7065a1bf407c811f124224ac956841701b6110c1e781510dba1d2c070415186ce325466791bf254d047e2ff84730c2e189c182823b0bf1036e434901710d6233c099841701920e24012807d0f2e1c7439186b90dca149c3be868701b626a2073c01f00fa1f0449581330396240c099841701920e2401287971242187c0a8944e8193007c03e87cb1249009600f807d0f96249449080c9004a2474073811f0266007c03e87c11256240c47c841707be05461f288fc823f039c09987970c96240c48c88fd07ca204207cc1cb0265039e00f807d0f8204cc38986fd08e611c419686dd0e96047c39e879708de039c465901712561a2c3be945f1201039e03e87130dfa11cc238832d0dba04cc1c487970e3a1c8c372852715da243a012c01f00fa1f0401240c9803e01f43e08617004b009448e402b8e8a1bc487d401f802e3e2c062807d08e611c406482ff1216007c38786f101f24fd426d83310dba1d843a5890702a2240c1cb834f064e0a2c1448f9c803f00ac0148017003e1484062890b05fe01f449287bb27ea0784481832d0dfa039a0f0c0c5121624941c487bb0a5e01f492088d70fd63d0c43788f5120e214447881e107ce111a0a8c3d11d9d0326062890b018a03e49fa93a300fa11cc23881cb19261d848ef80c90dfa47340a840df9c420eac74b40c9839611c406280f927ea4e8c03e847319261d8475a91df01be0744064802b002e25b40fe86f10bbe473412480f712dd07f60e58471018a4fd49d1807d08e6324c3b08eb512da477c01580170fb251dc37c824903fa03dc4b989710416105435d420b92de21444ac41fd930a0f944ba411f882e10444c740df81be03e607c891681bf031403e847308e24fd406f93a30ec2324c0e5890a81bf037c08f807d08e611c40fe832f0e96093436e41fd826605440e5c8fd061e24820a8ceb501c323f41e9890681bf047c062807d0e2e03849fa80df0396039ea3b87d881c31c5c062815101cd037e03e80c9018a117407080df122e242c3cb807d099600ac1c481dd121e240c8f088f50dca2334428884f120e0f4419d8743017e088c0cc876911fa0b04460411f80fa1bc408f8925122e4fd406281518f76242a08fc07d0dfa1bc437d80c9002e00a43b3819901de054408f85270a7e24540fe89bf0a5226da0fec5391361054603e86fd1205047e03e876703321bc449280bf00fa1e5c37c86df018a49043588385119a213c19d811f12e20f944c9411f845623f2064c0c500fa005c01480c908ba083c0a8811f0df61d9c37e91350eca5054497894b1286031c6ed411f82a20314064845d041e072c03e84c928ee245c478892b023e089481f8c7e823f11cc2388761023e1b720a8c151122d072e26d8c7a82a303e49fa4133818a242a073c0c5132226fc3dc89bc8193032403e802b002e007c014852101f24fd43b480e709b632aa073c02b0052005c00f852101ce03e49fa80c5121623c40f083cf00fa132423984710ec251dc387903f125624942978417044a111465b8c7f121e04cc38181ca81f3031448587bd1241039e062890b00fa1d9c378948527e90326062807d0992))) (q (q (ReplayFast.packedGroup 6 0x93c10546b981163e9c02186b88d77018c9b593028d73018c05488db0d1e178420a46b58c0e4ddc249874f1eb5178e33e8fd9267d16f66b3808b22ca501c332878526ee182421287650cf61bcc3e985bd0b1e310a035c04d00d5087630485e3043a082a358c43323b51abe5208a4307a22912347cc6b014d1a2e0458665246613948e34689a8b6124a0bdc17b253119be02383470316048c5ef444f85c6113c191464f8cca465c1a846338d7e4aaa316c0531d3e1194740462789c2140a2edc57927a1038e29780d382fe025a015cd67012a00ac07180d31ace091c6dd40e39ace038c0c792710c4d038e2ed8d6701c64a34313cd6701a647740458f770df20bfc19886650bd6111c314849b006a167672c8efb287e37da071cecf1ace034c8ee808b1eee1be417f83310cca17ac22380e30b3a1ff440d8e591df63a7c9ba8e288bb73b3c6b380d323ba022c7bb86f905fe0cc433285eb088e486404b8fa702fe038c2ed8efb1d3e37dc3138e288bb733e46778cff0bb6339a313c3ab016232ca2cecf7f04f2167472d41eb8b6607aa071c0e31e8e41e20aac49702a9183626590011eed1816199832d06da0d7c9394279834e09e2291c0550c0912860858522890706b410740d381a60ec693e8d6680d709941d892c300d61ffa0d4c3bd0331034e2418eb91bee359c015925b1d02034c68e866524a1034e015925b1d02022c6528665007a034c71480b1094217ac2f784251df606a40b88092884b132c21244a183820b3c74f40d3807a00ac92d8e811952329402a8665284e0f2c0128e591df63b3c8aa81a7086e05e416583370ffa20043f38863209216b42d985b107ee07947818ef70eb2043c25e872d0cf64194682856f0bd61e0c069406b80d601ba241c02b0cca3ae46fb8d671b76496c740803724323474029849b1ed609943f887ef105a21e433e85e5090617fc34f82ed26ce3a7a015d4071a3a3bf425086650056359c04a8e81259a42e2302d39b2215176e01b805501620ac429f8ecf0ffa3d4c90a459d80aa45547c08e2a89cb4c2c22044e396be3c0a25fc6fb21ce063c2814441a8c615ec36285f888070f0c0e5434f8e8a1f043b74225811e02d4016420b8d3e3d24179402b8056181205ec2250edd00ae015860d005635e490c80bc822709ac73c40bd812a3c8414f846d1d22512c96d402b8bb602f42a0847b0056082c0c78fa707ce467c08980a909b619bc9468043011a411402b918f0b2617849b78a1881bb037476741138056082c08982ef053e11ec2618c0885df18cc3278d2082270f9c7d3804320c61104821918f075e0bbc94680570cca023423d84bf026e0d3c14e8365074207242cf85930b3a15ac2728112841700ac23d8d670c5a082c23d8eed053e19947bb91dd283651d43e1944b1a8235646ae84371695082e6bb8d59053e512c6be86ad16a100ae04a802a81bb11c472f8e4a805711ec6b3862d008e03741f3866517f602347bb91dd0c4251cca3a8eed0712498c05b857709c642040ca80f1047600aa06ec3e70cca3ddc31691dd28ea17cc2f686250c42100c98240bda23a176c23d80dd07ce082c04a82530c4e02f4337c62709b61364054809507ce199404684c50b8e16ec32d867b07121dbc36186112869196ea3a930b0c4a1e4232ad1dd26163f62327c6331a0e099c67c40bd811a015c8319043007a0ebc1778161032644c40d885e1005a13ac05e420b88f648642618b6b012a0a7ca258b4c81bb176c06e8d66805747745908b11005618e459140dd88f6082c06e862d1dda0664a0a829f28962c4206ec47b01ba3bb47bb829f0cca11eca3a86251aee477437c93050bf20f2c2eb8a8d03222c7c5888623164103761f38665208a136c05484d90b2612e4327867b0ed203742e8869d240e518c308464f89fa199498594751f924b1c3e28d771ade2f4c5428a870c3e2a22105c47b0415192e27e8647940a18de5e98d6e841719940468f7723ba17cca3994750712189c015876f20a20664a0a8b231642187c31c8b1f04162c422d3c7850b82169a319d44d1d7609ac73a46319d3e0b1c75c462186be0dac15193c28bb7176c31086059b9611ec3328d3501163ddc8ee86f91b7651d426d86250f82181444246218a8218361238d788a8315041238d668bb7188431885db1a6a372c6dd8db51eee1994045847b0c4a36ac16586051b6d176e034829f0c66176c2368d791f16003c9af93851cf23b2c135835d1465176e23d8f770cca477431286f90bf2176c2eb842d0d3e0bbc59b8f8b0c1a003c58b463380d20a7c23d84c316d63ae4a268a2c8c6318c469a921919c518c623d86290c6248647c5800f26be029c3068cfd1a1a0b1468146318c6233848fd88c08c633ddc33291dd0df217e42ed842d0c5a335c66d82c519b118b630690448c53359c90c8d1c8c43188404a8d348c4309a404a8d79012a411c23d86210c4f3ddc3328625011a1812312c36f1f923d22310cd5d1ab20b1c6a7460d9eee199426d947501ba4772302cf770cca136ca3a91dd07864c12202c40522d517ee05b80ee8bbf31dc7ca4585859a0b547db8d4e89a719a4269451d89ce14722c0c66b24b915fe6e280a51a49122e2458dcc81a302c40bb80d08ad313f45e98a788abf45ec16c904a8abb0b94126910e830306b40c045518fde14321fac437058e) (ReplayFast.packedGroup 6 0x1ad61588e588d4321145d84691a8da1e343a783508c5b045494243f388d211c45e542b19df60ac41f986ab0ef2359c04a80e31d3e3a04168869087e73ae435083f305621de435a8797003a157c05286e51d9e1b9c8e0862d207a359a316cecf014a359c7d38d1d1dbe38a43168df68dcf130c5b58be921fe4dec7f58bc08d430fcc15886b51d72018c3bc8797003a06cc3c98a9887e70ac435a83f30dca3ae43538efd1d9e157c05291c11ace3b7c68e8e81207a3e9c01a80530d4237da1f9c2b10d4e0cc435a8efd1d724ccc99c42b18d6a007437386e91d9e10e41588e83059635ac81e8fa701c638b46fe8ea502ee0cdc1d590bf20ea0fca374c01d24e235aa373c6b5003a3af42af80a51d4a348c01a86e51d9e0ac47418d6b003a40f47d38e2d041637f2158c01d012a35aa105c33705920ac41d58177217e2084105881c8dcb49c46b346b9803a3c02348c691251d1ad61348d6724e2025c90c8fa702fe3e2c071802f1d9e3a0435a8dbd1bf238ac7508d1f009a119235ac01d1e0236ec68e804d0d4237a46e886af84260b247ba46a19c520ac474f469190861a4234fd0ff25424f3a313cb97112a485a30ad0c31a9d10b62168feb055115be333861489d315bc31384e88d270aa46be468ba7fe3eaa114c5f104510bce17993170925143e3068b65011e0d42248c7b3092113fe28784fe82a3185c0a844c79f1e131a071d27101c504b6096938e8c9f127c32745a586d6169220cc6750831107e377841e8bc317ac5074501808e1402011c0230bc114e629c907e862f1aac18b464f80624d6a2f1c707114116f635586928b4b0dd4509459f83fe021a0e7c415039d167689e8f65051e090a2b6c6c30da21dba292c2a91de513fe0da85a488bf1994045842488a7114c22f813d16dd13e650c84ec89d304f42b644e38722090a265c625039651d2085c10b0a4908769e0821c898f23147cf824289230c3c764446f82721e2c2d5442d885a11bc3d987b9153511be53987ad14e90fb62b89430860f0fb41834301a7b20c1c180830d14b50fb61f68a370602296a223ca9515321e6454b43ed861a0c0c512401d84d200721f0c3e107da29a2220c90911f60c3c48f443394e211bc54b42a9855210cc3dc87a9153910ce54a87a5153110b654b8a950f5e29c2201c2bf0d5d0fa6274802c87b30fa45928b2907ae2c9a1d8ca3b16fe28e21a2c43303950bce38a932c857f0afc1ec901c857f29741f28a68855329c453987a114ed08765e182f30d41056e49689530a6e253209cc433085e1a82093caa1161214f4587402b8056297a06ecbd1153d00ae21a8bbd17350076015801d1dbd01ae3e787c928ea46ea00ecd6701164594a03866500d6181c9bb8f49003a063ca0d8f7709f2303420185ef25ae178c2b890d109fe2c4c65086530a6100766b3806b01ba022c8b281270d6a018c00e41278cca181c7a4808b22ca15d42bb821d06da0dac9078b9e81bb3b3c6b3808b22ca01ac3328bfb20b20b3417f90a71eee3e1c19885e30bde17ac8888e811c5236ec77d8e9f0592056a035d4071a3a3a046b3940702720bbc0358f8b002a03740198127222a0b3434f40dd9ace501c7c5800f0552022c8b28495091e139c22084e50af60e248dd406b855203740318d6700d6506ca03813905de0a7c04591650cca10b417682bf271a005410f93cf01261a2c1df88510a720fec2cf85930bf21bcc27140dd9ace04e40359271031e0372154cd67251601aa06ece9f1d720b141a2406b9d02359c223808b22ca19940358f63055101ae1d8813901ba3b3ca0382ef00d5049e6dd8eb9258a3a7a06ec063280e049c24880dd092a11064568d1a824f359c0459165088e501c09c82ef053e049c92384e51466179c77e41279ace04e48cf84411d9d03766b38139194a4cdca0382ef053e022c8b28fa70922132c47285bd0ae21aec06e84690c1618245ac86dd098e12140934491888e359c8cf86b8888f32942238d670116459409c8ecf0b3a05fc2bb8579280e0bbc332864f00d6024c0078015222a0b34372849521ca124430486dd25fa0702372c0330d3f36ec0268c9680d71a7c01984a71b7e3a8c75d806b1bf51a7e0198dbb17da1fc44168efd1d3e18c46a9464fa51a359a2cecd670cca4a342208f632872025a223cd671d9e04e48cf903d251a110674f82c91d720d161098efd1ec220cc72c8df70fee04545fb41399d02359c17f8331048e3ddc8ee86f9011645943328139068a111c2128dbb0096182434f869d059a166c24684951dfa316c7be41399ace0bfc198808b23ba0e247bb9165027211046b382ff0662025c09c82471eee477437c866517f6022c8b2911102fe18246dd928d0b3a125493784908b3b00cc2ce460d8eaa0f1a10ec60d043a0072306c08b22ca018c32786b4888f1994045835123ba1dac223860911be48822f1c66501160d442b88bfb0c1913e6332860728690d160459165283619947bb91dd286a1dac30386090bf104e6332808b06a2132c5fd85e2824f13e4093837b0e560d1409c856b074a403c076401d81164594332801d20b1087604591650aee15e4332860717f650d480081c1043a19ea370c76522211b7e8b4929d078d08763b2821d2221193e04591650aee15e499b9001238d178e32785e2841720cc4058000803b181c35a825d003a)) (q (ReplayFast.packedGroup 6 0x1d442c08e4e8147352404a8e4280bb028c02e812d1e161294696412d8692028c02e81cd1f4e123c2c084a70259123e051805d1a2507362c18d7680bb028c1a48685039a3e9c02e8d16839b35dc2518d6e81470d2434280a309523e9c0e68dc91c123c2c6968119006201348a387ef1ea2027c166848f1ec6445479041cd9f4e073427e8581025a131c6c88db51b8a0464137814d13da1a2c51744c7825a131c3a89193012a3782263c12d09fa37c475f80cf023227b49ff8fab0a9251a4517412d825a342a0e6cfa7098e073468a8df51b721d4475b41cd8a463f7c6c88dc5039a338a291cdf11d7e073468544c79f4e150a254cd3519be01342918d6f1aee12a426d85cd1afa131c35390ac8a4701346b78d37006242343f887ef10e63d4404f8bd305aa11e46a793d31af1028e90c83491a6a35dc6b780a327ba357c93f8883100a3dfc0cd8a031a76148c9798d74814735bc1a480a3095e15a2051cd5f014635e22c1c4a3094e337221dc04d0876432a0e6c05303990d266b38e591f4e0d22254cfa71aee35bc2548d4b006609ac2f384db25e616b42e68d751afa1de435387190c8a22ac45488af10e6215c3fc847900ea14b42c3412d89fa33a469284f3012a34b435482ff053e512c5b9405d811600f402e84af284e04b22c0c09525e2150c67a8dd71b3e39a47308e43006212a408c804d09e6282a2a1c68520a20bf42a18f2085fb025404b84db01c6080419382fd0645150e04a84fd08da382c786809509e634bc08c8e911e52179c38c8add1f362fc21a4cef71ace3bf46dd8e591bee128c04a8097243249c4740817f1a3a3b3c7148119009a1602051cd671a6a35046bb8d371ade18dc979927f0c0200e46ba887b110221fc441850910e6224c43e880508f217942f381c11a96353c2c283490d2a028c31585830a851e2e08c84828f0f17c49224785a66e3102228c22100590c7e22882d7063d1e0e9f383048f031f3c193431584ce0c523bed40d24ce3d3a3bdc57506a11d769748350862b084c16283148eb74da4347475184de1d423abc29f16a11d563aa811d023237723aace05022a39923a9d40904591d460188c568e970bfca26829f146d1d1e6ae82cb1a951d0e0d6820f02fa0f04a14432b814e003c195471d8e3a33c23a0c47d1a9d1cfe1ea88da8e7b09548b5472b837a236a1ddc3bb041d1c8e0c581310682482c5eb80ec8e431cb486d471f886a0c8a0bacd0f19ea05d4678471d911e340238dc08b09a606f4a1085751dba02ac1fc91768def194419341eb82f207aa377cead1c6a3bac7468fa724e2014c70384651da51ae675883ab1c711a264478e0a8c1b018c46d868f02121a2420a43298116134c0e0832907f10f465648ad507a22b3a2e5c16b2212441a239c11d08e5162601980311bc9160613584828a1f00cc0188de089d30cdc55b44e18b5a05c40f744bd823248a42848b2c89670dd49b1449980660474a16448f9d5e0b547914483816205dc19b880888a710a40db442f8b96138408c8dd4878f06b48868483267618321dec2d521510b763a983bc8193032408e86ee836f0f1c3a9850e81d703ac1ca86f7036d04a603191e311b60b740dc812885fb304c17e425784ae20f2213cf8b012e010c0c943bb87763cca1ffd255099a47fa1f4d101249a17c414583fe877b1d541a8421f8cd64a4a10dd20f0cd616041de82c1004e086c10f82fb25de0dcc1b0842f273e1dac9fe868084531cb4114433b88ea0012184c01d1ad10ac689a8f3701d50a1653e90292181037e75c80df06761aac1428eff0562462c898801d1ace038c9f082f7061213f409e8bb686771ae477f4285850a48646ab428584d2359c77f80df056244c400e80e305ee36ec14282d30d56296a142ce831dc60b3c75241899f3644f47cf8f8f205d04f6a0f8ef68217175494840df9d72359c06f8eff1e060ebc0b88095007a49a407193e1284e0074767810b031104b6247914b07d1042e89882f7007a12cc0858efd1dbe3c0430086a906122ee430982a500b64b7a085c13d0b8a00f425e872d20e604b495884e90d8e1bec39684bd2206109c142845281bf3bfc6b380e3075e06340b893e1012a509c00e8ecf01be042c259818881bf39d474b8e211bda037c2c4410b9dfe00746b383af031a3b3c071817127c20254a13810b03133c0477b8e9f1c5237dc74086a1007213cc94780b120d5042e00e83af031a0254a138ecf02163bf47808edf0d52180424c833b1d3d042e09e8ecf007a022c0c490110216012c7428ea708ca38ba386c0b102ee2b7a384c883100a028a383c17903cd18b601a915c8b970474270ce4d1a1204546f74299886e18b20c4c03d0116042c50390111bfe0a6400d81892251109e3ed84270fa5042e2e5813d097a41cc68293ad09c2042a381d1e91aed1bd66758d29022e33da377c1191bb51ba60318ee1270e4c9c86046e79d1e382419b8ed48d6b4264a3543f3a0520fcc07846a19d020cdc6fb4641a5d2124a2e9c64118e910ee3fd908c87e73ec407442638066082a0bdcefb0d6a16cc1588797003a174c131817b07e61b9c780417b8d6a098c767843b05621e5c2e985b3003a359c4228f010ef21a845e686e91b76069c0bd8b448dd3496404a8e9f05923a02373c6ab1d71098e35a85b31ace063c35c8779012e061c6fb82631c51) (ReplayFast.packedGroup 6 0x508c0a284fd027a130456b46158aee15e493191c68ba7026c293805a8b3f016412bc0690b3a149c105927d028a032429384fd00f34fac4f64059841602542ce85270b3e095c93e86850ba6016432f809b00b633a46938cfb022e13cca208cf11a5e025c0c38d0f027601e42f281c11a011836800912a8bc334f42e08d3e8ba7095c93e809b0a4e016c90c8ce91a5a33ec25185e7027651042d2cd0f251633c212bc09b0a4e095a2cfcd1d2432082e04d820a80b34bc425d8058877b1aac1de459d8136149c0e8805a8b0f19aca0e4129a1f204a2247c031091d160e046860c8b0301a43a5421ba4ca086a24ec49d0ba515a601891b28a8b43543a14543803a3bfa291c0c90de910be034842e83fb1b4c0fe450f899a50d227fc57109fd13a61b185a4898f15dc92544b589aa0072254c4db0039128626c801c8933178433e4241801e09020fec6c903f910ee2ce92a287bf0e243b643db8c02190a1d7d0010cf90d2628486ab18010a5e2e690c684fb39f47468e8f181e3a52105c52700b9079e21b82cb06250736019804d04ca446a0c4c035094e269209dc03b022e05e419b84f308f22034001411f834e03ec8af81e68217045c274405d80b61a146b38d351ade095c6bc858500ba17c40978cdf09760a44331827d1ab2042c9248d7501f61ffc42c92131abe48343e5924c8217359c2f882910976198c89e8b2e80bb34d412b8d790b0a35bc6b3805b0d0a35dc02e8d75034e042c6af84a30c5a337c02091fd095e4f9493a914b023e0f7a085c709027501766bb8d3504ae35e42c28d6f00b61a140c48d592886357c08581cd00ba337a085cd67095e49d408584a314ad06262c28d6f0312337c097c04d025d06266b38d771ade1a14020828923fa082c82688dd0bca06245bc42579a9635bc69a8d6700b635e414b82571aea069c3168cdf25e2357c02a849721d5095e6b38d6f00764af466f804d023a129484190270fde067c7a88d3b013e023c2ba82d504ae0d4214bcd671ade34d402d8d77052e35d40d3834925e231cc6af43499ade073424c8cde852f35dc6b7803b0bce128c1058cdf009a04748a490271a921fbc0cf8d5f1ea234ec04f942305aa095e3358d4e8417359c978904d1abe35f435387190415092e8c88d5e84171274105813a844f069c113411f8d0a406408f82d312ed08ae10b902525d60912113c19f1a79082e44087e50c7d06be35384468277127493f40a3809a028c865412f813e028e4c587fe8113067c09d8807014101e60bc833704ae0c1202ed0cb023a01e202dc05d011204bc0518d9f1cc2197c04a927d1caa390c6eb805509fa4dcc24b81af2432025c67a814502e2061c08c8ab91c3202c402d8227045620220d7d27d26e6375c04a8e431cc2394c19b8e6b243233d40a2811915722b0c16491270382391a051c05d011204bc05181af1b8a36d47d3868509fa05346e580e31b620bdc1688a58835f02540d792bd04163afc69291930cbe349a105d2bd035e3e9c1058df1049633a2105d271035e4af497982971f4e13f434283490416197c07182f7075e0b4c2798d2717650ebe75b8d0b09360eba105cec5041612946974349a5e60a5c24a84ad0692038c1d7843b1a2a340402a912127ce4a3a1d7ceb717de3ad474c878322410d2669791931d890a5e7608d2b049712948c9420b887634ba0d7cfa71cee378474381af069233ea0d7cfa7075e12eca13818d251239dc6f08e8d1cf61c3470d40a380ba02240978fa70cbe4bcc14b80a31b7236446e28ce32856371a051c297012a3e9c0518d251c023a1c2878f0d24e2025c0718ed102fe3aa41058e3081470a5c97980950cbe3e9c1ed8f8b24e2025c071802f02e205fc0d7804d0146092c7038df31bd61abc6e9424b823213cc25286ef091e48a4125448f90f6220c3f988730ff2000ca3384788147378427980a287b70a5c97980950cbe3e9c697804d0a1e382c7778f1b0232127c284921301c221fc441887d0ff2151403a85af04c246c47944297875e12ec14b859f09b9092e7668e27111e3a72051c50f1bc23a3473d8e1b0232028a0d7cce919f61c74687412f9dee36ec72c81af025e3ae406f8d1d06923e9c6fb412f9f4e12d468e804d1bee02547408eff24e2025c0718ecf02fe04ba0d7ce591f4e3b7c77b84fd027a125c77f9219012a49c426080e31d023b3c5d482c91d3d04be74f812d88ca38a2044c05d0112197c6b340899ade350469a805d1abe123c6bc80891ab204bc66f849f2196464c3fe87ff025a352c41d90211aea17c402381af1a7600d42868c57021e09841ed91510e823572097cd671abe35bc5e484bb007e04bc8278c051afa4eb400c8d750d56128424b8bdc8113359c6af8d6f01124bcc66f8d750952092c6be44a9a0a2359a044c4bb0111123e6af8d6f1a8234d46b3805d1a6e123c66f849f006210ec6ac8d7925e61f746ba8d4b245221ec441883b10e61fe432784a917a611e2254c5e5044e070430a448f9abe35bc6a08d6700ba1a145e484bb1afa30145e984fd1aea125c284877917aa22dc5ec4349894a10ea02dc03909e602c443a847880b3137493e803d052e3d7c043805b00b24f2c174412da7363dc2051c0b102ee028c06640d182ee0344051d13f202501761a4805d1cd2350473084a31cd2486467a80a31caa49f47348d9f1bae))))) (q (q (q (ReplayFast.packedGroup 6 0x12a4293863f0ba1056e03c801d0cca0284033852702b6022c0c792bd06a2025425492f1043641342c8947528ae15b433d421b8cca022c1a8946309ca1744897945683a713448d3415b80f209fc03c84a900f2019c10d85170502074c0ca90810a4e3f2c332815b23b90a0603c84a900f2199400e80670142086c28b81d306423ddc31294750afa16642ca83c324020a0425a819f11c112d680c85e1087e24247f1846a850319945fd917123ba0a049ea432180f212a403c8f7700f2086c05085270a2e074c01f85530642126433294750c4a0f0c01091f308d63fa224cc6650b2616641a8900b234d0c863328bfb09523ddca3a86250b3216541e1920100420a048f982df0641074e978801c824f19942d891dc8143019c050812700b2074c706805909e618ec69841d380b238ea093d2190c16028603c8665003a074c045835117f6019c29380a1089a13f425a819328363ddc90c91dd0df2051426a849906be1cdc093869d09cf192426c44d5a3ba3ddc332808b06a2149c7e581270d3a02540ba44b5812e074a105c69d1eee05d637c88d4824f164410540a180f219940e9808b06a2019c29381750142064ca0d8f770ba2143c32484b48143149c0e98079003a05d495e81450cca022c1a884fd01421744287858b096a193428e85308143149c04d807903a605d400e92bd028a13f403381c70cca022c1a8941b0142049c285857b09ce13545508b0b0a5a2c2226ac0670a75049e03c81750a4e007495e814528360284332859f024e12d43e291d68143074c03c801d02ea4af403380a0824f149c04d807902ea007495e814509fa019c0e38126892f1924250417580f219940e9808b06a2019c29384fd02ea064ca0d8f77243247742e88fcb0a1e16c40a284d482eb019c03c866503a6022c1a8809909ca3dda050c1750c5a0284769420b8b3614c20e9c067151a064403c86650a4e026c24b85170c8609fc0a285d30d163d9495281c503a612847f4864d0415074e0e98aa10b3a2c1a345c6650cf6194c25045d380f2019c0c88a8d0ba6125a13fd2bd0039056e2b694570b3216541e18fe904fe056a321c0790a4e019c24b85171f962a340c885d38cca12a42e988ef06a1174e29384fd0b1e459a28bd04d0039125e2938079092e190a20bc41706a1125e2938517028a125c04d8067038e13f4546819100f212a43e585d2892f125c03c86650cf6145c2508527028a019c54681910b3f026c03381c70a4e13f43298127824e14ee0cf81a71c69125e04d8067038e149c27e8a8d032201e43328645092e14ec1a88949127a067c2cf453b8ebe007433294630af6139c9f294570f8212a224bc09b00ce071c54681910a4e0514113812715422c243e592a50a76125a331c323064e0b8c13d4645a3ba01e231fd41b00f1174e11381268147028c33d45b1a8ea18948ed458b895a4eba26ad3a50969092e59a821c814751d43c8850f06de3f22033c24b251a019c02c852709aa0514051863f1c19135690c824b8c16019e125806700f20f2c94680a18a4e13f403c9219028a02846958e0709e604744f640a18b62069c05088270e0e18b4674424b80f20f2c1258d750c5a337a125c0790796086a050cf5110ae02842c582cd0eee469a10dc079003a086c978824a80cf13549468079079635d403c80670796149c322866280cf13546ae8079003a0f2c293809b00ce174a331c62d1a1d145e29384fd00f200745e985d3043612bc53c44d580f2145c26a801d07964a2c7698df31a1e136408b8031092a50b226ac51700f20f2c26a8ed3282a436468744d580f2199404783510796149c0a28079003a199427e92930ba2143c7bb84d50c9213147e593a48a2f01e41e58079003a149c97886450a2e3b4a322c6652526190e2e884a88497092c6ba41bf9a623a4c0df8eb28c7f149c27e92ce8c1701646bd459d821e078c24b4547832a4204500451791363b320dfc04d0b39019e257806721ca4f9405a8185235247cc2a3851706f606fc7d445d39aea226c6af4517807e49d49f287130c16145c28f837b0aee46022cec265258608ba2a9c333065a2c640784547807e04949b291352669128e0788395254d125e5538b4103be2c32167c5b11df509061908241064d0226284808880f301e412bd2191af1086e24b84a30e06357a03ccd7924fa149c0a28d2f0a4e13f408e807884170f0c34e411f89e633a2051c5270eaa045c6764089890221fc43e854680b3149c04d805b00b2082c32182d30c7e028c90c8ce9011233c202cc20b0c860b4c31f80a300b216743428527013613f408f821b04ae37ac6748553012a37d41678de08437149c27e82571bed047e10585d30116190c31f80a300b21a1404d866b04361dec90c8d2b19d2343c0bc811e8c87026c293805d0146016490c8d0a8c7f49f410545d38416028c260d2191a5d095e293811709e629644f693e305f60dc41b08146825f024433592328147174c12b84a5006a0164293809b023a028c316812f204e0b540cf805d1d82388c74c857507f107be79093291ddd027e888923280b3082c04a80590ba6082c2608035012e05c4252811d009a45243f787f51ea2412426d809f0b5a0b3438f81ee8b3f1dfc6e944c18b3e082c02c85d3023a01a42ce85271d0200cc252862d025e409c77d82d5033e3a7c714866b251a) (q (ReplayFast.packedGroup 6 0x1647068ec71af6046407181be804300440338059004204867d38d7a8043026c02c806700220344010806500d2048497984a5017201347068ef11d2635ec78e811909e6025c9148171091d048632f82fd1af502e60088059012a35ea032c01100b234c490c8d7a80430164780801181a2019c0088019a3ba0074938905101160e247ec8f768023004406880670a4e12a400e86650b8617340fe82da8023034400e806725e60344254838d01a2007403385cd0246048401080b90022149c0c5908f03fe03bc61087450402128424a806500320a4c332819682470344250838d003a019c2e6812100ca02e42938f770be2192412580110042423c251412181a2048425440bd82fa062c05e412180ce034400e85cd0cca0d44032850f094219247bb406581a2007403392f301a212a406880651eed04366bb85e71a95019603381230172062c068801d0b9a1954293806701a202e4091818b03fe07d41008065003a17342f9838d1fb20d3c1c4844105523b22032c4a1003a173417f81210662131432a84a10cca2fec2f985ed23ba0d3c19386630d3a3ce405980650219048e068801d00ce173405c85270246080c7bb866527822fec098930b27da2cd45e1869d0bae082a09cc6fb1e6d048e068809b00ce02e40918f768263011c2f98749068e47747ec8aed223e0e22091c527024600742e6866517f6128409884c5041e081409c81cf26164fb49638bc30d3a182410541cf803a199409c85cd17f6011c2f992ff0e9208e48ee81a523b6074c0e7420f8942149c09884c5003a173433281f904364c2c9f682811f8e1e441078f4909ca18248b285f9004200448f342818cca1a7413fc17523b9086e00e85cd0be6086c7e393ef0501086e00e85cd0d2504c600e85cd0cca4f74a3a86250b62072c4938d7c8247048c1028f77003a136409084c50b9a086c35891dc82470bfc198866517f6048c09882df0645086e17f8331003a17343328bfb234e2f0c34e82e31e6618241058aed0dfe4fb436e91dd04363fba105c3430ace03b2090c01d0b9a19945fd93dd024208da05cc0d1003a019c97980b883fb1284332864d0ca64ddc7a487bf0cf502e60fe80d101723ddc068801d09b2199432493771e92476c8ee40b983fa02e406885271f96082c13f829f1aee512c6ac8d7d0e321ab45c2427f83fa02e4068801d0cca4bc410e420b81a207f405c801d0cca019c11b92f104fe47748ed820a846f199410ec65b1eed07f6068801d20a2019a05cc0d124b602e20cbc4870a4902e606884a100ce03441c3841d0a4e47747e580b9046e13147bb866517f6026c7ec85f30daa0e240fe8745111a065c31e821d128e35f211bc66517f60bfc7bb8331089e3f640d291db0712065c31e895712a2254c3d08d7c8173034429384fd00ce0e1c20e8fcb23ba1d8c3328f770b6208fc5fd876b0bda02e431086dd0496128411b84850042133c276424b8cca1a747a49304846f03447bb86650a4e026c1a882850a1e13ac244802d06b2085c1258d591afa0c0480682a881730bfc97b83312486113c11b827b0dba456c05c851b09f11076068801d0cca4af4978838d0b623dda1c6d1dd01a10e1e828801c81a33bfc03392f3070e35e40338fa7071a49c476b8e0b1d223c6c71c93eb007202c419b80d0871b0e1c6bc80671f4e149ca1392711dae13f47058e911a5e0cdc9f5811913da4a1c5314387812a35e2138d37904e20d42190c6c5275509fe60990a284f32fd49518bf28437115c337866280f31b14869406780b2019c03c8e6c82b7181c256848d0d3a2f94882407980f2086c0ad827f0382477437c9219241e31441da867117f6019c67a8e4f1cd2129401a832924b617ac7338e43222209e42a5407982b609fc190821b00f2149c1c3832100ce393c7238cf51cd2129492d92c51c850e1e045866506a20bfc26c84db06060cc47bb91dd0bde17ac32b864908be0c9c3e7850e864301e403392bd1cd109fe03c815b0a4e185c13f821b0607022c3328351012a136426d8f8b098a3ddc8ee800f02ea124c34e8f490f82303213fd21902b5086e0338e6a834b023c30a801682b7019c6a040a184f22e8450e8639143d01e6033801d1cb9019e050927d0c1601e403384a8820319945fd900128e9019e03c8f7700f2086c33280670202164424b869c820301e4332835100ce185c02c84a10cae192432988f70d3a246c48f892311c223ec186838d1fba1c2c12886b3034a241442d88c280cf09fc050927d00cd03ae7ec91dc80cf01e47bb8079043600742e085270cca03ac2c8869d0c0e3f2c304858f0ae615c42678bfb0142019c2508387091204048ee876b02ea1b74023838e82030654840916681d701e400e916500320a4c7bb807922ca086c00e85c101d6406448f88fb060611047f088fe81d701e48b286450df2086c00e85c10a4e3f2c0ad866517f6028403384a101d606547e0841d064e040499a91f111d5040628c8fe52276498c60a40eb80f2459432286f9043600742e085271f9600442be815b0cca2fec05080670c0a03ac576933527da439c2378a7d24860d1c1bd87490202248c470819f1aee1c642f040eb802218140108fe501e203ac9158f851fd10a061a791dc8437028493e821a84ff056c03c8527098a128210dc21b0136019c0e38227210206544fb421b80f2) (ReplayFast.packedGroup 6 0x4477b8ecf060a3a7c335927d1bee04540b58179045e38a4130826b28463bf477d817b034e458478181e50b5a0c7c390402980ca1ffc42c90210ffa21cc41d882d103603cc72c92191a3a00cc0338f011946329c111809b0a1a126c6189211021e045408d811117da09443018df7251a063c0148e291d9e067c8838e9f24f2070412785e5042211e4277815724720ea41d68335252a4c3495487e3046607142f183d3168501960798e59243234740338f0122c63dcc96a8e2905aa3bec2ba83f91d3d00960798e5900ce3c040088ef71d7204b468e802501f63dc404240259d7204b468e803d00ce3c0416980f31cb2004477b87fd1006206c41d886310964a3c74f866b012605c409b8ecf031e00946fb80a1006e019403941379952329411182cb086e079c46882670d563bf433f8f03046a1d641fb83350d4204dc27b85fa825b019c78082d301e6396413281cd219604544018df71096063c0f38ece81e7038c74f921924e23e9c04b8d1d1d9e37dc0bf804d0259017602e82690439021677d8073a3163b7a02ec21d012a35e4008809b00e60174102407380ce35ec2c280f31ab206246bb9473277205f46ba8d4f010a337c02680352196200c3ff889320420ef46be925326aa357c1308072810b019c0798d7b0b0a35640c480851aed06260338d7b0312337c25c8ff524ae35046ba91ab10061ffc4498859185e357c93a92530bfe16f46be40f380ce35ec2c28c4b046203cc66f828904823d52079c0671af608dc6be925301e508de25380671af61a9c11b84ab01e703cc6af42378f2e019c6bd9257176a1de46ba423180ce35ec6bb9473096e4ee40428ff90cfa4afc145924d272e35d466f85ad0cd23f4c6be862707d234ea10ec21d1d025114118421d9d0208746a5423180223a1a10ec0111d0e08749598e42843b3a3410e809702e23e2c017921919f6089e026943f022a12549db9160843b49f46f0421b8716027c2d142158cd61dec22690e9049d083e935834d07220c9a105c26503cd02ee3698573013e1b8c2d1409f8ae61d341a84073893601ca048c66b01223edc97c92790baa19f43b4875f20fe08fc05d809e840b019c6b940f381e64ca20e9c8b1224e1a02042c5f1052212e4020924d045241dc10a867d0cce021204fcfb7042e1754016825d05f5023e047809e834316cc64641838c26303a0bec66b21e504f66988d2d19f6342c18a8d0080ef36ec027cef7009e02947808d1d1ace496474f813d1dbe0674029903d012a38a47408fa71bee119403b413d9ace029468e817d287a1cac72c85cf059e047493e814509fa04f456d417d9ace236c0cd8e2924fa37dc0be91531cb105f66b3927d1bee38a492c8e9f012a3a044478077a4e23b3a028c1ad215e15141e3817d08ae0eec102404f9dee074c6b39219009e396468e811d028a13f409e89ec809f34746b38eff1d7239640c78ecf086e02fc08e8f01094a080c74f863105a2013c0c180991d024d0c13291a4809f0b442528e591d9e10dc08e8ca3194e38a4014847d107a20fc157902120922194841807703ca0fd4028804f04da09940d086ed1f89080e33580951d020b2c13280770fe21fdc416884b04060c4c1088c68840700cc1328f970461074e37281d283fb023420241d39dfe09a477b8e8103a63b3c06f8d671d72347476f903d1f4e099424f80531c521e2c6fb41d39d023b3c6b3903d1f4e1cfc7148df7111e3a7a0e7c063248e478c46d9463067228320dfc2650066408441792cb2805028602c8df680cf02840338173802207520adc3ed1eed048e7fa80de8243106c2dc40a181424acc03380a11f4e0c22050c0a102460482050c121032e028205cc0950cca00740458351031e139433d84170cc23fba050c121003a02e401a809b02b606fc0e384a10952198496884950ac205cc6a180a11a8905ce332822711e605ca0dfc12102b60074332808f0cc24b440b9c4cb1eed056e40a801c824304846bc40b98172048693e8066817302e40b98cde81d703ac7bb40b9898235e2033c0110242019c05c81231c01048603380b9003a4bcc03381210172048c1e58665002204c4045835102b639840c5c01122fa38c20adc01d0cca129c24d8ee502b63c2a05cc0b90022380405c8067032e34da05cc067031602e400c81308173062c09080670cca0044098808b06a2398400e86650022045405c81bf02b63c2401a8011287e129c78541bf80223b920c5c067003a4acc033818b032f007433284d9012a12dc25586610439062e6a08067003a048408a80b9094200d424a84ab287e3baa05cc665017105ce8c6801c824304840a9c0111a4a4864098c0111add04860338121024700742dd84a88243019c00e8121094212e42558d148243019c254806708f600742e384a1097212dc66f8095046d019e0338eff00220346a228f0c80cf3bfc03380d10242384c0088e03006a385c253812324be4acc6ed412384d6379404a8d3882433bfc033812100224acc786412189b2125478d8035287e39aa068ce0b1dfe019c00880d120663c32068c03509b2004424a84b71cc650fc78940b997f21542033cd2f1dfe136425c80111e19019602a8e29016205cc0cf9159103e1ff4108881b02a60b0202ccefb230638a2010c17908450046008806700b204840108065017201a4068801100ce))) (q (q (ReplayFast.packedGroup 6 0x95490c808b05a602540d3816b048205b421b826505be071c33f87650ebe08520e3c257034e060c0e381a31672425459f42df834e090421b846903aa1aac5d142db84aa0b4c04a82d584820b2c0b642d3a4e2069c0268255043e1a1404a866b012e3d8c0b681d522820b04132843f07f628aa167c1bf059605ca159c2d1147d01360268254855f001c110428ba1ae400c33d4289830a03b2117c7310e5a0a82110c2c91fad032e767862903a2064c6fb8e291d3e02642e58e8080ef0ddc36586a5044101be8c181a30b662062001c33702f200dc1658265022a001c001822d0eea00243fa806e800f045441888330eea1fdc0658007045d00460088076850f004423942858022122a0a6c01102990a060088c6084db004467242678022372a12bc0111b2906ae00881aa84ab00446da425180223642127c0111b0d09060088db6847f00446d64239802236c211bc0111b1908ce0088db88463004467142278022369a10ec0111b51086e0088d88840b00446d241ef802233520f5c0111b8907960088dc883ab00446e741d38022364a0e6c0111b9907160088dc2837f00446cd41a78022367a0cfc0111b31062e0088d8a831300446d041838022371a0c0c0111b3905fe0088da282e700446cb416d802236aa0b5c01118c9055e0088c5e82a70044631413d8022370209bc69f174d04c63558460825b04b455d8baf0a7a2eaa096c12d157214dc5d6412d8a5a14ac55f411f823e2a2429b89ec823f14b429589f2823700446dd4111837e2122083c18f084d03ce00d800f01d102863548ab0813b02a417291d924f64714055905b0bba0c948ba82950c21026e026809b00ba48646ac405d8022026c052805c8137347426d8d2f0022338c68e804d1a16337c93e80971f1633a400780a7033607d467a809b0b761c6c2bf915319e1026e0088ce31a3a013468584d919be49f404b8f8b001e029c0fa922719ea33a404d8d151a5602742bf86b509fa1424279811715b102760088d2b1a3a01346858ce309b2026c68a84e9011a1a142e384b71a661a440c18532813701346858cdf0022347467184d9095615fc32f8533092a136c46d819b012a49f404b8cfb19d249842f38cf50276454c2d2408589d2482484e81b90ba20a1c23b407380c64fdc46d84e9095a48c408484f080cb018c9fb88db23c619ac1fc8f6305ce0f54160809702c2106429c90fd268e1392026c06500e601345278073a4321aa46b392bd1aed019e0088d3480cb019c69686a900c9019e68e80670b5a337c32f84d91a2a12dc6928073012a33ea039c01100e6340468e8ce309b21254947883d107e019442c88910d5634cc8268d2b0a12448423f804b0d0e4cac05340738022338c6978f8b0cd63d8c0078097058219fc42880a680cf136c68e4065809a293a02acd1d087210dc699905119e9013602680551a5e019467d82cb058a337c6878d0124e2087c67a843f1a65019604a8cde80ab095c185805500ae023434292191ace3124625904520c64af49fb8d7700ca010408384af1abe46243008a3509be4d8410b841480cb0c2c02a92191ace4af46bb808d05fe1a1459b8747021a19ac10f83511afa10fc6a081811fea4bcc0e78d6f1aea12746af405580220172026c011009a015402ed2191a69015612b921900ae02343428c491896359c95e904520c64fdc02a84df04aa19ac1a8805d26c2040c644405d85fe44e45384055a432359c51b868524324af48318d7704ce352c02092831abe46243008a92809b013466f8d251f16010c27e811f150d01366978d1d05fe1a1466f8815012a04f4a25829f012e3d8c515866b07f20cf4160403384360d42012c8b50b1900460399219004a00cc00880f319e90096008803300ce02146988025288a4b446958d15034e015404e87ff10b230bc40a8d2c8067054c008c0670136004408d8033009a04c4700404d82e600ce04d811b25aa1ffc810805d00660134012812d00ca125425b943f1efa3822032c12d0136046c08880a1004a0194098c05d006601cc012809702e2089a096d27d00e501962be931d25a2211470780651be9046e088811b025a009402e84b70956511478c8d491dd504b604d81d100d201cc02e82230022046c24a91931d7e07547008145022a062c9458ed1041e3cf208dc4d9004904460088f0f013601740198073004a49f404b94451c1a05c41138f1c81370094008809b0222019c9598f0e8223019c736409b8136016c01288150136016c079802525a23954a228e671cd21a3426d80fb8b8e39ba079d2b3004902860088f0d004a5114033802500e649f40508ff5287640cc7938e0b1e3634bc0f7887b1036025c0b8817f177638e2050cf1b004a01cc93e805d1cd6382c0d38037010a34bca1f92d5092a1ff4400931d10364124794918303d638e49458ed6810b4864039cd7902620094039918d19bd01ce0128131288a35d49688d5f00ce35ec02e8d491aee12dc46c8d7d108a01963bc849b150100a60e98b48804b359c033805d1dfe3c046528ca901e6396490c8d1d009a01943fe87ff103620ec8108025031e37dc08a822f04d63bf40148e9f04260b5429f82b3015e02c41d38e29030e176c0b64029831e32a46528beb06520282012c0291dbe019440090490ffe40843fe883b0fe603cc72c80252432347402680671e02) (ReplayFast.packedGroup 6 0x3ac0998aff159209dc57e41338d6e1a1c45e8afb25022b1a075c15701d6111a08dc11d022a46e4636919c81d701f434387a115f501f65718b0315823f54565407197122e143cc8b8680b300147c5800f0cca19ac026c5df06ee0dac02680051f16003c0538013031e136c26c86830b2e1dac03e91d2809b0014332866b1f16003c2ef8363014e063c93880950cf23ef48268ff3081900ce01786650cd613340028ecf24e2063c90c8f011a3a00d40268059014200cc72c8df71dbe3a7c75c811500a6126c1f780711dfa1fc42f8883b251e3a02050cf01033a3b7a019cedf1d3e3ae493892191a3a126c029818f1bee396408a80351e02022c03887f10fde1fd4922883b10f24124781928f090210fc74085070132138401940598cca19ac00292191a3a49c40c78f010236505c72c8df71dbe3a7c740944900a6126c75c914510724a3a026c665000a49c40c78f0124320044333866b009a19e407580a100b24d2c3ca813280b30014938818f194a4cdc90c8d1d027648c4288900100b104ee25880588267001490c8095278e314c274822e8143018c68e8f010022461435d91871f223cec1ba8363276a050c72c8df71d723bf408a826f014103ae00280630cca0044781817b230a1aec7c891e2809b001403192190cca0044333804d230a1aec8fc91e2809b013434140599cb237dc74f8eb91dfa045418a8bf71d021fc4a0b881b00b101363b48064805f0014017801d00223b3c02680eb266e4b4c25892310a2219f4800867f02f61da465840eb809a486468e818f24e2022c945867d01d6046e72c8df71dbe016408a881d20421432075c3510ae23294654900080cb05ec781404da4323474026928b003a0044002808b00ca48c490d942506a1019600e80951e023a0477e8d491dbd013694580052432130c99b806301160d440c79271003a004402685710d76144c367867d21ae3e4487e85d7015a0d8c36e859327661bcc2b5404d80c615eca3186c50db60bcc8fc860f096602b2017c08b005e1b1436b844d00ca013200ac063002902462ef805f03920bd40554065a4e2025426d84d90cfa19fc2fc876928b901360458351005e15dc02d804d1d6a3a6c045800506a215dc712844d1da6025426d84d90b5a019482885c71ca63b440d191531be6010c7d2858302e23b3431a90ed1daa4af468740659cf63b4c36b86c51fde3b6c33d81310bf23b64324850e809b0014052809709b6019421392611dd900be0458351009a00bc21380050122038e93780a68123058404b406589b6136433e867f0cae1e047ec405b81160d447b182c10b0e058c04b404d800a40f4979857a8063136c26c867d0cfe13142e38fd8805f001404b8f8b030e003c2bd9419014d00a604d8d308033001404a8065002b4e1c249400b898a19842b686110a1d001602d8241005e022c3328351012215e41be805b0016005400284d909b6065c8ee80eb0f821f3c02686f70d39001604a82550032016c90c802905aa08c40b6803104ca0cdc0038221000a4f4c11c40b98326025a048c01903a2025c02d8029017e064a00cc019005d016e0178f7723ba1dac332808b06a2002c00a805b02a610942eb869d0b22136a02dc05b012a00bc7bb91dd0cca022c1a8800b002a092c27384e480b700bc8ee876b1eee49c4045866506a22fec1be81d72222175c125404da4320c0a00cc019034d00be00581cc802b00740e2400d896e02e2005d27d04a2003433580971f16005416092790802090408d800b012a00340e085e524f2025c7c580150cd60b0415e82d716ee05b40b1812f01c648640d3823104660454459849b03ca04ec40a81ea801b046c00681d12566016a006d2190462069c014800b023649f404a800d041e486408a816d048208e419b82c9156e0514968802f046622cc0f2402f902a046a014d27d04a1003693e8251243208c408d809524fa4864945927102da3e2c01781a7022a08e412b8213016200a4a2292d1030608cc8c18053001900a627e814503d605344f6400b812a00a4005816c805300a412a82d10471002e026825500161a1401482f70472099401a928f058a20f441791af0bca2e4c92286ab03a9002e04a802904aa09040b6823905960b440268255005202540b682650d0a0bdc5a3811b04aa013490c8029012a49f400581d1053e40cc02d400b8d0a0bdc005821d047e0b14159400b8d0a0bdc00582d1058e0244127817304ca0cdc5a3926b171d024621b8b91212a42145a38ab504ca045410d400b806a067c0c58227022a05e413282cb066e001c0018005045a11d4004800b101100a604a804d04aa00a40b5811b011619ac3bd928d0122038c90c944d053e19ac342867d0cfe1be40ba92fb02660f0487f82fb06ea0d8c12e814302ae045414381d3247e08dc6a4821a82af2acc5578687156104de045808d00cd024602682550cd605ac5f5920f0cfa17bc2f5817d012205b41328a2305960a0488883f8812319ac3428f63228100a60b58beb251a038c335920f009a09540df8157049e024433e85ef0bd605f4893808f059e05cc0c08265066e126c014865717310246071815702d62fac026825524321a140bf86a904de04dc04882cf0ead04de12a866b011605ac3bd80e303122fac0df868508d2081421c8779026e0254167416b85b6038c335920f009a)) (q (ReplayFast.packedGroup 6 0x4fc1cc8208824305cc00881b50b7e16a428a91ad0ae645e49bf817b226205b407a81d10afa05d40908f4b0a0a05f20bac6ab1e0e00046b641218a4e2cf45ba8b15171205d45c38c2116aa05fc2dc812111322d5c4678b77080249041b0876f170a1c9c7fb417f8f461eac5c28b610de230d20bac79d0b6e0e020b6c17302da00442df817482db1b5407a817306d21e3c1b681b5248e05b47c940f58b8a136c0bf80f5241e3bfa0bfc0f506620bfc1b4812a81eb05cc0bf80f5002104ae0b981b5218a0bd498a40f5825606d42e2937f0a2603d42a6820c82fb1cf41bd40f582f604ac289852702fe05f42e28797226206d40e8857d01ea0604177829f09862dac5b88b3b16d22d9c2dc8899112e233c41291e106ae0d6c0d5418189fe05fc0da85c526fe08d477f40f582f604ac289852702fe05f40da85c50f2e44c40e8857d0aaa1cb42ac82ef053e2dac59d8aa916d22d9c07a85b91132225c409882503b606ac5a983571f9e0d4a095c1b50b8a4dfc106817302fe06d42e280110b521e249bf812b00c246f2089d44d022505fe2e284da82fb4144134417b85fe0cc4773417589b632920b9d2f30a8505b636d806520f905ae36b80b708a10566378876c82a710841fd833d076a06da004c0090ea5053604684cd0d32027c2d54143800a09b209dc06311b648c49fb810904e9028e2fb909e80170f9c33280a90aee15e41d7866509b213140058661014504ce3008c02809b013404b411b83864cea083c44d268103ae00281ee81bf184c8c49312819702340de8edd28421dec05582b908a502b62ba81bd0b4d01be3c781c300dd0196a2292b3102a0cc417f80650db21b54363836b06d20d7c26d918d09b2198496882a30ac21e44235861128ae19943b685f501ba2de4668406580ca136a050c4ab260501962e383690daa1e5466283310b8e17241b4835f05fe11ac022cc45055100067d380008073359c01bc0011f4e000c083402180023e9c72c80031c52004c314806905fe0a9c0008fa700060f3c1d58095004242547e88e8104ca28a2010c013075610dc5348013054e000c1e7808b04e1000604a8000803b02c401c8159019900060228003002601946fb801d1c3239047228021220e0cdc1648465107a202c4178001280e33ca00ece81008a3a7c6fb801d002600dc75c80050026000c02283cf1f16003c0d98b6509ea38a201bc037066e0bfc06f8d1d04ca08844158f89251e3c02032c0450006004c1e780ca808b000c003c013079e14ba001c005207a396494680130c52019475c84371bee04540228df7002618a40328eb9086e025409980ad1d021a84003800305960cea022c0651d7200747808005207a00d40098e9f0c620284168804501d6046a099c065000a40f40098e591bee3ae408a820282370c4c42388491076408484d82ac81d7098400e8f0100223ae474f826f1dfa17c411482451e06084418b40a1814202b674082651d71028601a8e591bee3a0474f86a1055d0196002903d003a004c1e7808b05fe025492c8f8b06624a3438d8097001e028499b88db27ee13a460d81b902c20d440568065079e3e8c107802a815b199c33482ff06620074008817b1e063e8c3b2832725b23cec179406b8cca01aa02ec4310395004e009866901160e2433f4033a53e0f3421580ac805f1d6c7ca40138066004c01780050e36046a017c05d00260014019802f0cca01c404a86650cd639ec76c8e9b1daa03ac18a8eb481d7199476c809b000a025473d8ed504d601a42f380eb09b6326c64c81d10cce49f426c84e91f164c0421392271be64d140078115014e22cc0ab909d1d9a0c6c1d092d1249e3b442e884f30faa19e456e40eb9da6001433292191db2394c6878ed520a23b6c3468ecd012e498426d405d80260014019805d207a1c6c7698e5309b212dc32f92bd012a03ac73d405d8066004c02e811ba5e6109a02ec03309b212dc32f92bd00260254769805d1f4e39ec72980eb9a1e3b342228ed080e347543ca806f886202aa02ec00509b6025c0c9804d83ea038a009c0050066025401786670cca19ac2669271031e025c7c581870026003c7ca93f7014e066c026868f0f2a0d941b6837506f2042407e936909b613649a2849300ba12dc50d860c80bb16b404b818702e248640c79271054213149e383270ab6158421a840723ca01f4075813b00ba383408d81331e560454037405d82ae017470480711c1d04ee78e815700ba384470a80718d4e01c202ec11500b903ae09d8f1d064e10d402e8143022a07a44138879029a03ac797414d84d64ca473f41439c2209ac6f1413b823604cc09d8e9304d63c8a09dc27d04d638240d08f248267389c71d8e370d1a38f208dc05d050901f67338e6d1cd239bc6078e54809b00bc00280331f16003c0538f950cce1994026865f23f20166249859709b50136017800500663e2c00780a70cd6025c0c38f95253e004c90c818f0cca133402c804d05fe136c26c94450662165c27e84c509da330c3064059806600147c5800f1f2a00bc33386651e7e029c0cd866b012e061c94f93f7002648640c79271099a016417f84db09b2511482685990b2e489c27e84c509da01f41988c7d0c1901f617f807d052a0cc48ce8c7918e2454c65a407d8c2e13f495d8327080e4794341865300ba0bfc08d815700fa) (ReplayFast.packedGroup 6 0x13642b0854125a2184c04280c50a9e156c263855f005200c4896802b0e0251445bc8f248063001401d80a502d204f49688030818b0d9c35f86c90c66119c150876f16f205b46694085800a136c26c803b0ac2171c0ce81ad01d605a404a808506ce1afc36484670ede05ba042c00509b613642a7855b098e01940ce81b902d213a430a827b01160c9c3348ef924c6090a01dc005033a06b407584db0ba200140ce8169027a13642a084e9014a13149a6803b01160ce4249844b0cf900ee00284d9014a05a409e84c5266e11ec9a6855f005206740d681b901d61504274800b099a199c7b48493285e40a428f8fa307061b1404281290bf2035493e8013028a0d5419380c5007606247348dd70232039201dc005014a0514005816b01ca38247478f0b00763aba0b5c11d08b903961e880e5021b18643158afa81cb2af456283e515a5035600281370d8a199c2fc84d9014a4d3427485411ed219a4038855f001606640b580d501ca35040868d6f1af6357408e83d115ee1a1c5784085800a0674075808509b503aea22804e818300142a080a501d63d9c9e3876908b2030413d419d826e0014053800f1f1605a409e854109d2236c30984d909b6029426285bb0b8e1a446ba8d771abe35ec6078d7c82d3001417081bb015504f60028815009e197c35a84d909b61504052800b02d2482405381b903460d9c388814b034e4a2c0ce8657278e311c6208c39189e316462e8509023a04f20d3c005034e05a405381b92412029440a81a306ce052c027865f0d6a3dbc2af93cd0e1e32446458c9b059204b20d3c1a3102a32d20d1c00502d2029c0dc84e9102a067c904804f09b613c42e8419f85fe0cc20b4c2ff033e0cc40b4419f801e3e2c625419da48a17420b7c16d18b905a6002805f0036157c26d84e906f60a0c95d8029033a41440d6845b02de05a426685770af207fc800867b1fa61dbc37883a4833b00142af805f09d20dec14192bb001e3e2c40a804f1ede197c26d80a5001617447d18325059a06746ba8d4f1abe352c6ae916d108106760078f8b032f20546b7418b800a398481e8d6e83130014772943d1cc103460fb8e908173034400080b881a305340684105800204140c840b980260f3c05c414d829a48640a9414d800a054c071800b029a0474000817b8232375a0a6c153012e053400081930a4e051427e84db13da00140a985930116165c1e780130386466c0bd818924b23e2c00790b3257600142748fbf0cee1b2c36c88b88313000429385970b8213f40a280cf03023fcc1ce8183823e27ba0c0c9f102fb27a418889e082f717040008527028a05ec4f9902309b105ee0008527028a14ac4f74153800205340c88a8d0a4e13f45e98a04829b149c08280cb81960012082c04f015a00140008edd171a06a49a840ad800a06040c1817b05e20bb490e80ad0796013c2ba81bd0002022c0a68105216e05bc0be8153036e42d40a2852313c627d44f4849113e1060e00281bd015506061e58efe82fb1004433404f800a05f402781bd15d105f60be800502fe4d3426c417d82fa05fe990800482fb00142ba81bd20823fb400d805f02de046c055828305b24fcc014417b8e560016002826682f312bc00541758b5e12f20b9caf10c3e2bd20b6c0dd124e072a0aac50915b10546378873882874fdc1c28f94827f02d405380ab2572003c02f832f08520e540fe413d8ef22baa099c42b02ce0722095c4ad2715048682684e905ca136c05592c90b323132039d33700e5042e16e83cc820309ec19340f58cd2022a075c4e90ed24a4c22c93c7269619a415083a121910236046806517f6132c2878609262e0502045c08d06a1016e332856e8017002c66f40558ef204ca014c1b7037610a4055400b801600a4685400780260f3c33583f900b615e40034029828634bc2a0802880770b24085400b812a002c67d40218a1227ba006c2ed26be19c48cc400b9a5e03ac0098121001640f47d382130596015467880f519d1002e17f808b01d604840068d2500420a9c01d80130596088c67a84370256040482684d9092a34ac005813d09e633a4946804319e2160c0aa8d14827b00a423c85e51eed002e0148c2b185a084c16583cf10ee21c441985291ec233c4696865f001504ae009817102f23e94674410180260f3c2348d2504260a9c075808b005230ac1f38665095212842e884d3079612642b8858f07861b7c67888db02021a741d58529098a19ec5df864d0ca221843ac84bf244a17f2090c02901d6094c680400d80260f3c0108065001a00a433284a917f64b442dd800b19e1003600982a7079e053c1388029029e008400983cf0952198425092b30b76003467a846903262b4207ac33702ee0eac294935680cf1314008c08d00c6236c2cb859309263da49ed4005800a019a000c00100ce4bcc00080050279000697980f502e60234000809f00dd00060b9801102f63ae40b98f0122623474090800104ca3a02090ceff02e600442df91ad036a05b4266937f07da19f2000c173002206d42df85a90a2a144c090817102ea04ac1b7813f0aae15646b382e902a20004782413f82e205cc00881b50b7e081a095c121027e05cc00881b50b7e16a428a937f02f605b4640812a827f05c40b980110b7e06d409f820682eb06d42df937f02f605b48988f4b02fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c5800f1f2a029c347819b0212136c2d684d90116124c77790ed1e35012693e8003017100ee6bc80050072012403e84d909b6149c27480a50076019c01c80e38cbe357a01dc0e3189604dc00282ff00720cc4024800100fa149c26d84d90076046c82684d30f1e000c2af810b233613a41bd8283257603ac2b6876f1fb24d1439440eb80020654840852701d6238c6be40eb832a420489e839d07b23572071c00508f600e403e84d90a4e029426240d5800a018c46d91e30d1e022c0848f34809300e403e80490cbe03546af8d75000a000c052800b245221fc4488d41272a34ea06ac0050092312c17f833126610126002803909b201f429380a5098a001401c84d909b601f429384e900060bfc031933711b6478c9fb808b0662124c084902921ea4c24451868f08b61b1482892610e66040409b80050072136c00181090d1e07e482886d70d8a13a417f833127ee4c2422d855f014a008c2fc802d00921c8c0768fef206205b406a407d80fa038c6ba803901c651146b740e38072013493e807d000602e478d404d800a49f4001804c80fb001401c800301d649f403e804d89b6004c04b804d079e064a03ec03909b600140758f2701c6001409b803901d61364079809524fa15f42748003014a03d49598661102a158403986910c2611b4150807d16f2385c71f81a11e6103d6002927d014a002c04a858924b2000c7748e891d5638cc7018053042602c444787e11dae207493891831cc103ce01c92d11e1903ae0758d6f007213642558d5e81d735ec0758197007103ae6bb8005014a11ec01c86eb1afa0014052868d001503565bc8d82809f00148f682ff0662157400084db20a2013a01dc00502a60bfc198811b233613a4055803b018a312c8ba40c5800a3e54274800306ce0a5412d8325032a3be407940a1800a49ec090408f800a13a400182e5216602ac02f86a2811700149a285dd0113518c045408584d628ca01cc0391dfd01ce1b2916e80a3047472c401791b60012001c003002e359a001c01700063bfa012c341051100860f18a00802f00940108017102a3c82012c169002e008426d80050c2e029400585ad0b76171c78d8f29009e3c9c353868d0ef23bbc050814111b617fc283819b004a48f2027c00509d249ec17280ab25921844368866d25d9008601080171e1900ee00280a507c640b41924031807600c4557862f15e100ee57c8ab10c3a2bca018c6190c462ab2010c0050062013c060803b0042018c03984ad00a250bc367849280a30014010806311b6478c00b80c1009e00c401d8073095a014424992e9287a4d143688c07011604cc36180a50016021493e928b012a05143b9835501924fac76b8ac3159a0f745704051800a03040189337002e013c039851f090a1b1436b8051011d01ce00284e924624c0ca17851f00e64fe2010c00500620294010808524fa41440a24085802e35e2010c04f002e022493e8d7f000a013c0188085011249f46a080a50016047435a80211abd02260028031010a02940058089023a05ea044c005009e00c40cf80a5002e136426286b5018205a427480890e5e13f40c1408999820dea042c005035a0a5a01dc005006203040b484e9014a49ec172824d033e3e8c852808480630014027803b05ca02ac0d6803080a3001403190f9217a124a01dc03b002e067c0288f29000a04dc02780c1002e05a405284d909b60f8c193828320461afc1ef816c80a3001407580d50112005c02781690f2600ec0cf80a50016031407a80510ba239c480d86b51afe1de45fe8aef023a395a028c00506ce005c22d8051276213f43b893eb178903d600b8f2681d703540b4804f0f26005c0c581d1273217447898c851e2d035600b8f28818b001481e8030811300140b4819f018213a41bd8cc7000a03042748017009e05a43c9819f06f61c3c36686bf1f7e02246419209035a1db427d818b003602ac06e83eb05b2115c10091c927f5022604480c1800a017c0dc80a68113001400b8169033e13a47df837b19760014387871502d2013c3c98017014a002c08e85b50182332c00293370e2a12943bc8c9f00a61424573808881832c045718b030f5a2c74582403b800a00ec46d80a5010b131426c403b800a06b402780318ba2136a00bc00502d2136c09e80eb033a06e40d68031018217440028137033a06e40758031251606b426c84db09d201942a7855b098e021401d836708aa0e4c8959307002e0584099840a807700ec0024085800a13a4032819d00624a2c95d803b98964272018c005026e03940ce81ad037203ac0b4813d09b2136c2af854109d2029401d806525a2171c2b086130d220214062837b00620e6477c80f524fa004c0b58fd90252035478f81af1e39035609b800524fa0294005854109b6171c34884e925a2184c26c85610ac60354135827d1d2503560ab81af01aa278408a8e0c82af39bc7078f2b022a055a094c137000a004c93e84db0a82171c348855f025105ae5bc81299e323c947918e8f0ef23abc3738b9c81eb35dc6bd8b791fb206bc6be40e5800a15e407a4031800a04dc075854109b600ec2e3869109b21584154803081ab39546078e6c806300ec26d85c700623f4c002855f09b600ec2e38edb0052100a018c00509b600ec2e38edb033a06e4274806502d2029409e80eb035a) (ReplayFast.packedGroup 6 0x16408180b3034600dc00b810b000206f40ea8331095a04ac9ce81db09ba06bc0ff8f8d0a3e4d3c0dc81f903f60c8406e8bc5072e03b406740b38132185c08d80b301cd046e30b80990189039e04c861708da01a4094805901ce2dea051c2b70059021603181c080b3032c03180370526028c081801709260ce410481a3006e032c03180a3092601a4149810300b2005c084851f01320ce4104812f00f204a4042811a825f032c0318037052602ca090c03720a207ec0b6411b8132046a051c0cb037a1a5c01b806900c60a4c08180590132005c097846d024249f426d8097040e05840fa80a328aa091406780d115b904be13f867c8243032c04c8063006e0a4c126822908da01a409481a3024203145a74103806e4b4406540b38462048204cc0cb006e4b440ce80370196040c059805901321742059c1a90196005c01b812f0166165c00a412f8cbe00ec0de801700c604bc97c85930672059c0d34103806e06a406581d50662170408180b3043e2232081c0370352414406581d506620864104866502061b840e640b3819608fc02380b2839b032c0d481d5066208641048665239e040c2f99110838f1cec7c792a31f960d8c85581c68167026405941cb819600dc25684d9006d026606581b901320222081c0370196081c02c80cb002e018c11c810300d2515404a80b326ba14020e0c4930672081a02cc059036b005ca0c820680b306f400b80630d2e01620b6c16d03fd06a604a81a8834f022c24941a1894e129478540b380d213f41228145019e27b2038c0710cea1d3c0c5409f803602cc11c406f813e01ba0cec4db006d032e044927d019505d62c88599038202aa086c10d06f9032e065819c82871de40da40cb819602fc01b81a101720222065c14301960222093c49b09e605d2065c053093615f4a1580cb032e45143f788792076073401b806902ae067c0e58095034e08d43308129040a049c96d41cd806e20540cf40cba85600dc0659033033d032e01b80691dd902e606580b8821b043412d81cd057202aa135c18b041219ac12a426984d2357c01f8f8a84d3357c7d38e550072357c021809302e2002c1328eef002610dc26c84db092a16b44144101844e080201bc101006e3bfa133ca111ffe27f2130c5d91f650976330816a827f074411b816b14550246113820113cd001609f80048007000c0488004827704ec002402f800600bc002407180e2001200ac003002a001209bc13705b900a6014800484b7000c9a8800480df01bc00242578992001200cc003003104ae001812b000901de03b800484ab000c2ef800480230044002403380660012046c08d0009041e09b810684a704dc26940bb826e02ea04fc137013d094635a80048247000c09141cf839e0012127c13704e109369a9800484971e1400242478b060012122c003085d090609b8690847f001400181370dd108e63478004846f000c238423580061522119d0470009003600680048463000c1ae40db8006036a073c00301cd08be0019142845b000c598422980062302113ccbf0009087609b844c843704dc20a4215826e104a108c003166d083e9048004841b0fc4002420987ce0012103c13724650816001944a8407000c75a42018006414a0ffc0031d9107f6161800483ef43dc00240cf8006033a07fc0ff000907be9fb800483d70ee400241e9a33600120f2c32b0009076e918800483af327400241d5a66e00120e9d35f0009073676e80048397000c9c041c780063b8400241c5a13a00120e1d34d0009070609b83b6837f433400241bda3c600120ddc2bb000906e69308004836b42c400241b3826e0e3a0d8c137071106be8458004815302a400241ada10e00120d5c13706b1018603080048353000c6ad41a780063b120d1c0031d9506860018ec0833f000c75f419d800637c20cbc0031c9d062e09b83508313000c17a418385ce00120b9c2ed000905be001846282d7000c2344169800611aa0abc0031d85054e17580048287000c75b414180060a7209ec003054504ce001829a80af015c002412980060a7a090c0031cf1046e0018e76805b04dc01640ab81560012053c0a70009044e7ca8004821b06f4002410b83620012080c0031aad018e031800480db27a4535806d1455013e0018aab16e6013c21786a90ea903de98380a481eb000c23484430a8d00c6001800b028a10bc01840df81be0012079cd851aca0fbc6aa40eb87b64ca2062c003289a044c76540a5800603da050c3a31849027600281370285023e00280610bd102260018d5880fb000c1b1836f08d5017609b8005068a0174055405f86f20dcc0e4404f823a04646ec404d809a2be457e861b15e501360868172809700143368088809304dc16e8167277a1b7201dc005026e48c498191e311b60ce43ae4021941200844ef4003807201240019445000a012400180390076013c93d8815011d012600282470075000e0028003007200ec17280ab033642cc0258541009e49ec12684e9014a002c6b88c551ac6351c8ba849f21d635fa001c005007200ec859805f001e0b940558541009e0934001835f06c201cc04e80a1214a096c7c5922f1ae203140a9403b800a00e401d800324fa013402492711dae496404a8e391d221a2475840679dae382c0bb8e388093001401c807d007601240268003014a)) (q (ReplayFast.packedGroup 6 0x2549f592711dae053401a8011094a382c71c8e91023209941658337019a0024241407188da01240628a3280cf015c05381ef025600f40038067012501560008f0d20a2017402a808b005600ec0258070811701547188f0d1ade3e9c0098007012a380475482631d0d0156069805480e3026c787404b8cca012ca2b405583a235bc059804f81b600446a080bd00e235dc06186a9094e1a1405e80e301be4144120809f1abe022c02787170e32354402a85c91add01c66a0801101b6030c34280bd01c6037c828807101da129c35480f11ade01a412881011ac249dc6b2410181162f6c38c8f1e81e3030c35484a70d0a01c482880bd01c6037c2e48d5f01161c5c6be8d7500ab1804012877900aa2e0c5e7839901c103b66a080db002202f46bb40e3817a50ec6b7905100c6030c6ba8d771afa1aa42d78142818702f46bd80c3002e35dc6bc9051041212a49598fcb1afa017419c81f903f635bc356871901ba2ffc57e8759027214b413c40c39af602f46bc84a1256601a205ec0e3018635d403290331ade312c0fb8d7920a2082426c84a91afa143c2d6812721da192469b819b239e07940d880bc818735ec23d903320a235bc128805d1aea0d246be407b82b60822032c07b00ca2c640768a8706620dac1af8c49012a0424517830d148d01ee07680c300ca2c641b5835f00ae06cc053803d007e0414a178a8300f6470c0c889ed02c209ac07880d514f214d46b740f18d8e0d7c39c811f197101ee02b80a7036603b40618065163207d40f984dd00f60402076c065265e03b402b803f036503b6032932f16320d7c1b6832d066603b409080ef00863122076c065265e3e9c62440c380ca2c6419680f101864bfc076800f0292029a080c331150e040451740c380ca2c641af836d065a4cbc50281550246030c637415580ae06cc1b580f100021b5436d820f0af609ac01e8065285e02b458c8d6f1abe4cbc5418509199103c61af806506da0ccc1968b1901e2051c0aa8c6f265e030e53180c313d905561af836d06660cb458c80f1265e2812078c0ed01e2048401f40e1811e042a011c0231dfd02c60368a3d0f3e1e9451d8a3903620562048c11b13c1019e11781f10061008e01180911f4e034c033814d1dae382c71c86b901624dc440e880b256603842b48f0c812339ac0a6801100463b5c09d8437012209745224091829a008c0148091251a046c06484fd01c227b2048cf0d1dae004421b811d0d720244534414d807a3e2a0a5c0f5027b03cc0184023812a063c09e8057007a029c0499269030e02e425982390046086a09ec095002204f474882650cc22054794804908da034479086ad16f5051646c8f28827b004404a813d04ca3a4209ec13d031e05147868e0b09fa0464555811b031a06fc0a4c1f909b505160c780e0827b063c070818f09fa02540478109073e012432f818f1e1a02e47058eef1e36094408c8154827735e47c5803d002202549c2409d80ae03d404e400b80ae04ac07380410016029a09bc0e709ad04d609b803280ab1de430080550f763042099c0c101520dea086c88d1a9504061888a6c815b05e40ed405180a202b40864051807200040ca908100a235bc080813502662cac82682371a8104ce02b80a7025643bc1bf83c4820335bc06d811d0002065484080890202357206dc0011a810146099800101b635bc09a812f02d60654840904d00a2277a09ac00100ae18a40a6803f03de08040b78399006104ce099813500ae34ec6ae8d7b0756074c6a74135800206548408d6f026a02246ae8d41086e047455141358002043c0ca9081011235740808d40826700040ca90811ade022404d8d5d1a820474080c437020104be1cd8120820300044ef8101140103ae1b18361031100de02080eb01aa00da095c057022504a602b803f014e044c005c0372536002a01dc1790075049610b877c80d301a4262412380d20522090c0690295046e0348144821701a409e410980d204ca024c0690251002e024800a806f00dc00540318062002a043c0870015040e092800a81eb04d400540f3851a002a075c291001501ee03d800a81cf12e400540d58976002a059c123001500f601e800a807f00fc00540418082002a02bc057001502860e880f4813f03cc008401d82ee007204cc2c525b9022e01280ea810716040084081816a027a037c06f048101fe38780a0805300a412740798cf2098200fc3d7003d016604a9472809f0fbc008404980ae020201bc057010500c602b807e80574af4005402584de004200cc063092500561cc81688023032c0318069006e040c02c80b3003205fc01284db095a06f400b85970022060c00a40258276137200cc0190166016408180990196018c0f781bd002e01a402481090392072c084851f00f21b5c36986c5269e04a48fc81a300622de494b88c70e720e7401280ed04061dcc1e4802a80930164065803703b612b400a81bd00c6124c9748b5b23f21b5c19886c303aa005c04580490581006606580370032136c32f81bd002e018c2cb86410369006601b80cb09b202cc02c80d500d2026432f81290206005c0318205033e022400c928d269e033c0a2804e8167016408180990196018c01b81ef037a005c0348001041e02cc32f905109b2136c0458129039e071c09082070cf22de40ab40b38196) (ReplayFast.packedGroup 6 0xc201ec057014e0644546823901a604ec4fd402180ae007400281d1086a02e42e081e902fe06445468021007a13f40a38a05073e27e4067403d8b8204da00ec01d005f0534014401d8006383c001801d017235f200ec003000a07fc21b801d022a08dc0e88029012a008c7c58beb041a003c11c836501fe04244f1830b255d00a60018d7c803b000c0098d7c800b040400283cf1a82004c73540179cce39849148e54800b065c72c800509b6005c6a08e6b012a001c00e80090b8e39b401a8e431c8e3984132928f013220f42f388591cd248a432f8e54803b000c9df8e6e802f000c26d80fb1a82394c00284db0012170463e8065015207f401180290412199404a81ad1cc2390c13280171c3204cc2bb928d0182019c1cf8dd705164dcca288c26802f008c04a8e4304ca391c7308209015213641d5801d1452375c02481090726195c0218081073e473c09c80ee8013000c7374005829a3502001c797007201bc0018005027647740048057025607bc1178017013e021c2b28136802f00e400080090256001402c40098f2e00e403780050276000c8ee800100220114113807d001206241834005807201bc001800500021e5c00b8f8b012e001c007803d0086029c00880b9020a00bc0c3815f1cd6148411b8a7507c239ea017c797007201bc00180050002005c04b8f8b001e029c02180b9020a00f400881ef02260174003820d032601cc18e8109005e0d4c20682b9077e062c2bd86c50e6e1cd425b806d061602c2017c01700723e2c02180b9001e029c00180010f2e025c0828130802f000c93c8d78800b00e400080050072000c3cb802f00ba037400b800909c50166001806f00721e5c09d91dd00ba03ac00b80dc805f00140378039000601943cb870f0126016c02c821700ba092489e800b005e004202dc7970126011402040598d0604ea022c011000601bc01c879700ba00be097830f0865001601c80030f2e01740178005008208f402c4005800a0114812802f0f2e00e402e800300ca0aa4387913d001601660918010808b00bc3cb803900ba0392017c039000a1e5c017804500020022022c0390f2e0164812402f8f2e00e4037805d0006010411e8011005e0e741d8830d088d00be01c879700890016037813b0be617c40028797007201bc09d805d00064774047901504aa015c070839901b9001601c800300de04ec8ee85f10f2e00bc12a9067118a001402cc391008b000400b40058f2e0012017c03900de04ec00085f30f2e17c41b18735005d000e02d879700060d8c7fb8101005f01f4002c03900ba0aa2001c05b007201bc002813b0f2e017404180950202018403c85ed00b2000c5fd860f0e1e03f41258c59008a503c6b74003807201bc002813b03621e5c041805b00c2136403c86f900ba04040329263034a01ec10e802f0386000c113804480c33ddc030825480b71e5c01c806f000a04ec02e80830202205432f85f1087619f402d82a880f7019492d8f770952082403d8665011a1742002c0390106025408080650f2e083410b80a10166001404440b3812a3502050c37106e60d840a981bb222a1dc2002c43f010602540808797014202cc0b5877125f207740028163140102ce006808302021e5c9328c8f04ae05643b686f90dfa031412140a1801a1e5c17c843f0106025408080a1191e03c40c88a8d140202cc0048f8525f24ea412140f1810604043cb9359246e0024072cffb055100160b892f903ba039493290e321ce50546258004816710041fe8a00810702cc041821100dd016e03e80090126016c32e40b380de020c09d81b102021e5c7c580970026003c0788c21079e044c43382be8107040401c8797001a020c7c58097000e06c402180f102b202e43cb842c810700340598089007235ec355809b102a020a059c089001a04043cb8d411af61aac04d80e3023202cc4f8413180ba0372043c0e7010d049e0128a2c8247048c09340458072011426d412f824629d2093c43314760c4453a412388661ecc3cd8a76823f136c01c4119802210fc538410582d608b40c38a9080df01bc52a8105148a1ea4527410580de29540808797002e0e7452887a1149d01be01c879700bb0174037817509b50406000803881fb0d9c1b9816881e3101c0b540ed8622293a071cd6f023a350206fc259044a4f8a06dca4913c6078c52240d38082085c10d40cd80ae11b40d5804100610316004842c818703f409040bd807e00c2059c22d025d027e015812b01d61cea049c39d002d0186030805723de41dc1c9810a8117004c1e78095000e149c26c81c303de029c0a68049289a01a40338073063a091c0b7804302f605f2033c527251a375c08c809080ab03f4025c3a30241005e1138168802b01940f79309014d0026113801480034acc00480170002015c107802b20a2017401d804b00ce026c6bd401783a2005c7d3804e802f07440278009012a001c069801120a20154000808b1c6a386c70e8dd31c7a046409381311c4e38ec00b865f095207ec0fc80490301022e0048095000e004c9388011006a0004828805d00aa00747038de11c1e37ac13282cb042604c41d58e0d234e0b34155883d105e21641108d5324521b9c32f8df4803b129401a84f30232033400e880f075620cc739826505960cdc5d28482801301546bc8fa701a6))) (q (q (ReplayFast.packedGroup 6 0xf3c0f382c7021a353a00cc09524fa007a00ac65f0071003601c8019002a00346bc80950cbe413400d8e911e1a3bbc2228f1a803700e40008e6a8033000c79440159af202540688070801b000c01c8d790046003404a80151e4e3c847948e911a92494c77740158072000c0a2400f80ca00e2005c00500925134515400580720054002800b086e0534044400b802a015c053800b007e04ac007801d004200140e8801900264134040802d04b209ac84882b10206312c04e4019801e3b5a00ac00f000a004421b8ed700263572007c019002a003c024801a801f005400d80030c2e001400a8019079e007400580bf03a2023c084872f06820e7c0188fff13ca04740f181df03b2003c1338027142d00c600a8019011e04241cf800b068200141e7801d017e07444f9811d03c6077c0ec800f1422287c013c5c1030a01ca00dc01b00220c2c1878a368037501400840158056015c05381ef001600fc00c801d004200140e88015004e006c0c28037006600c201bc057014e023c02e8140804f04ac0328341004e00dc05e808f028100de02b80a703de00ca00dc01b002a015c05381ef001600fc0958019003a0084032800503a21d2407a80270067413418e4027807e015c022822500ee016a00dc00b007e1afc1a5801b016a0614060809d01d1006e005834b003a1d9c360801500ae10d4019840c802b015c053800b007e04ac00c801d00ca10d410f820d08da005435f86c30ece0d2c207801b004e036410a87250079006e01f8057005a0ad420640158032007410f846d025605cc02b800b007e0084032800503a200541b2836701ea0d0409480bd0e9205e41528185229a08e42e0803f0256015c03280bb0dba02dc051821c802b006400e821f08da04ac0b9820d00ae029c005803f031e0084032801502821ce40568031231228546124019803a00840058065086a011c020804b246e006402b812b006e052c0f586bf27410066005804b26b2008491b83ff046604941068435003a01040c78c3700423e6400e800b000a074421a810b28160e7c280801b0102029c2e0805500d200642d087d700f2021202ac0050042068453d89ea8097000c00583470446063c1e78021000a07446b7805901c601542528a6113d603fc025812114fe0e7c093920480ab000c010800503a2002c0c7805901c600441a38223079e10d402a861700be03fc0258121051e01849028a270622299a030c01114720c4454a405f8006185c4f28181240a19644f94055804200140e8800b031e0164071801d0386029c02a92e51aee00944f080e100bb413403940558042070c053805900d2044c002800b068e011c00e81d1086a03fc02a80c301d6413411c818526360fcc00c86970d36062c09c87d480b30084005818f086a0074020813b008e019400281d1025600dc0a5805900b635dc02b80a703de0074010800b000a07448268081063a033405e8b631f05016e02b81ef0266011202cc057014e4f3498d904d00bd01063c3804103861362026d28f1af501061a387692446061410f8135081900760018005003a002a010c00300160014330801d846e063c6be400f951e29940018fff04e6185c11180488017003c002800b003a074426d85c701c6001400e800b001e136c2e381d1023613f431b89ec803f0044024944d0121003e002800b003a074405c8011086e004c0118095041a007c5f58f8b001e07bc0538073063a0424010846d289a28cc4f0811d03c628c42e393928043002c0028011086e004c011820d012a02e400e801f17d607447c5800f014e01cc08481ef063a10d446c80c90301007e0098ed68017053426c80e70c6e136407384fd00ae029c0958065000a0224625800b0c96077c54389ed06224a6c517400b80ae029c005801d09b2039c6b78005011207bc09581d1086a06640c88161043e0824135822f27c6060408b8d368017010431b800b008213f4543830f0111002e02084fd00ae029c0958065000a074400593c52536291c51180ed019d002e02084fd000a07440058191151a191a005c0030016010427e8057014e00140e8814f148e278c52880cf03be2db421b89fb119623340cc815f10ba213c521801f083e294c2048a40801701040058057014e04ac00e8065000a07441a9804d00b2007402b80a70016010400281d100ca04ac026805b041a05cc1a9870f09fa0084052805d0f9613740bc80d504a2184c2368151229a01cc263876080bb029400281d1086a103c07b819080b313f400281d1086a016202dc35309fa00140e88435027601665208a47019e10dc4f180db03be031c3e589fb280237ca026d3e300fd010600e85c7026d00f63b387048017007401e80650b8e039c00586bf0d9a140c07c403d800600140e88021006e00f40a7804100ae029c095806509fa01641538173042e0834016815d02ca40a40568613009a28144ff80cf082210f421b83b310be233c06b870f00fe04f40e2404d800a074421a94151aee077c92a8673081608ac11d833f252e470c026405989fa00140e88021007a0304020812b0276011402c89fb0112077c31b89ed150e051c188839f145d016605484fd018200dc02b80a703de04ac032800503a205745238a4f019e0c4451181ab01e6292c099930904be470c3878a4d025a1864785404580ae07bc12a822f01be) (ReplayFast.packedGroup 4 0xe001811e800300040064015807600e2007c8150071002e0158038800f413401c4005800a29ba001c5c700710006005800f002a000c01c8007012a004c23d80cb00a6000401a849b1cc239bc7218e47209a09941658213002e21ec441882d10761f7c3fc8221263e4a3c057864f00ea0cd42f28e6d1bae043c2858209251a010c84f80ee802b013c01c400f8006003c01c800b08f6032c02980151ade312c6be9083006a1fc435e883b1aea4924129805100d21da410f8787020e353c6a58665009900560018039000e0254009847b019600547888e871d52136c8268f6b0b5a3c243fa9069209238c414c8448802b000c01c8035012a004c35e80151d2a413474640158072001402990830fea41243fb884b023a11ec065826503ce0b3405584db033616b40f6400b8072000400580cb1abe3b9472a8095023a39f4134811b09fa50cc4f6400b80c6005400582cd0379002e00180390002004400c8d7d002602541e7816b0015006601c801b0022000400c8d411cc2004c04a8007209a07bc04583cf0092391c0db8b5700ce078200cc01b0342004400c8d6f1e16004c04a8e870bce0b2c088820a80370044012944d012a35da00cc039000a04740d080110002075c83787f710960c6400c8d7700361aa46ae941b1af5006e002800f0626)) (q (ReplayFast.packedGroup 1 0x26c6ba8d5f1af60824284806b00090036000814c801300bc000c0090002000c01440098002003400980950022003c1e7944d0092000c09f81010011) (ReplayFast.packedGroup 0 0x346bc80090002002c08f8003000e00540a682511ade))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27243 : (runProg 6 (evenMask 217) (s27243,get4 s27243 0) p27243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h86 h98 h103 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,(R (R Z4757 u8 8) u72 72),Z819,Z819⟩,⟨Z1536,(R Z5834 u120 120),Z1536,Z1536⟩,⟨Z2600,(R (R Z7272 u46 46) u110 110),Z2600,Z2600⟩⟩,⟨⟨(R Z189 u72 72),Z3649,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1021,(R (R Z4867 u8 8) u72 72),Z1021,Z1021⟩,⟨(R (R Z1787 u33 33) u39 39),Z6334,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z7540 u40 40) u46 46) u110 110),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3996 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,(R Z5053 u120 120),Z1202,Z1202⟩,⟨(R Z2167 u98 98),(R (R Z6812 u46 46) u110 110),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2981 121),(R (R (R Z7806 u40 40) u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z700,Z4452,Z700,Z700⟩,⟨(R u27 Z1396 27),Z5409,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R (R Z7031 u6 6) u54 54),Z2389,Z2389⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z878,(R (R Z4783 u8 8) u72 72),Z878,Z878⟩,⟨(R u91 Z1580 91),Z5974,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2653,(R Z7335 u40 40),Z2653,Z2653⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3776,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1039,Z4904,Z1039,Z1039⟩,⟨Z1828,(R Z6602 u40 40),Z1828,Z1828⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7607 u40 40),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z589,(R (R (R Z4036 u8 8) u72 72) u120 120),Z589,Z589⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z5098 u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2220,(R Z6859 u40 40),Z2220,Z2220⟩,⟨Z3076,(R (R (R Z7837 u46 46) u54 54) u110 110),Z3076,Z3076⟩⟩,⟨⟨Z727,Z4588,Z727,Z727⟩,⟨(R u91 Z1429 91),(R Z5452 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7077,Z2427,Z2427⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u86 86),(R (R (R Z4800 u8 8) u72 72) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1627,(R Z6068 u6 6),Z1627,Z1627⟩,⟨Z2670,(R Z7403 u40 40),Z2670,Z2670⟩⟩,⟨⟨Z462,Z3830,Z462,Z462⟩,⟨(R Z1093 u86 86),(R Z4965 u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z1866 u98 98),(R (R (R Z6664 u46 46) u54 54) u110 110),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u121 Z2931 121),(R (R Z7673 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z611,(R Z4132 u86 86),Z611,Z611⟩,⟨Z1345,Z5261,Z1345,Z1345⟩,⟨Z2243,(R (R (R Z6940 u6 6) u46 46) u110 110),Z2243,Z2243⟩,(R u57 Z3112 57)⟩,⟨⟨Z768,Z4668,Z768,Z768⟩,⟨Z1487,(R Z5668 u120 120),Z1487,Z1487⟩,⟨Z2469,(R (R Z7149 u40 40) u54 54),Z2469,Z2469⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z4828 u8 8) u72 72),Z989,Z989⟩,⟨Z1652,Z6128,Z1652,Z1652⟩,⟨(R Z2698 u120 120),(R (R Z7468 u46 46) u110 110),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z498,Z3879,Z498,Z498⟩,⟨Z1182,Z5027,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R (R Z6728 u6 6) u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R Z7772 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z648,Z4264,Z648,Z648⟩,⟨(R u91 Z1379 91),(R Z5369 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2266,(R Z7004 u6 6),Z2266,Z2266⟩,Z3188⟩,⟨⟨Z793,(R (R Z4735 u8 8) u72 72),Z793,Z793⟩,⟨Z1509,Z5776,Z1509,Z1509⟩,⟨(R u121 Z2532 121),(R (R Z7209 u46 46) u110 110),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z826,(R (R Z4761 u8 8) u72 72),Z826,Z826⟩,⟨Z1545,Z5854,Z1545,Z1545⟩,⟨Z2632,(R (R Z7279 u46 46) u110 110),Z2632,Z2632⟩⟩,⟨⟨(R Z193 u72 72),Z3729,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1027,(R (R Z4873 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1801,Z6374,Z1801,Z1801⟩,⟨Z2813,(R Z7549 u54 54),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4006 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,Z5064,Z1210,Z1210⟩,⟨Z2175,Z6822,Z2175,Z2175⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7818 u46 46) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z708,Z4468,Z708,Z708⟩,⟨(R u27 Z1401 27),(R Z5414 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7039,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R (R Z4787 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1590 91),Z6002,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2657,(R (R (R Z7371 u40 40) u46 46) u110 110),Z2657,Z2657⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3793,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1044,Z4942,Z1044,Z1044⟩,⟨Z1838,(R (R (R Z6608 u40 40) u46 46) u110 110),Z1838,Z1838⟩,⟨Z2866,(R (R Z7612 u46 46) u110 110),Z2866,Z2866⟩⟩,⟨⟨Z596,(R (R Z4044 u8 8) u72 72),Z596,Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5125,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2224,(R Z6866 u54 54),Z2224,Z2224⟩,⟨Z3093,(R (R (R Z7841 u46 46) u54 54) u110 110),Z3093,Z3093⟩⟩,⟨⟨Z739,(R Z4608 u120 120),Z739,Z739⟩,⟨Z1450,(R Z5464 u86 86),Z1450,Z1450⟩,⟨(R Z2433 u103 103),Z7084,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3273⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3547,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z934 u86 86),(R (R (R Z4806 u8 8) u72 72) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1631,(R (R (R Z6078 u6 6) u46 46) u110 110),Z1631,Z1631⟩,⟨Z2676,Z7425,Z2676,Z2676⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1100,(R Z4987 u120 120),Z1100,Z1100⟩,⟨(R u101 Z1898 101),(R Z6678 u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),(R (R Z7677 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z615,Z4154,Z615,Z615⟩,⟨Z1351,(R Z5314 u86 86),Z1351,Z1351⟩,⟨Z2250,(R (R Z6951 u6 6) u40 40),Z2250,Z2250⟩,(R u121 Z3137 121)⟩,⟨⟨Z773,Z4688,Z773,Z773⟩,⟨Z1496,Z5724,Z1496,Z1496⟩,⟨Z2479,(R (R Z7159 u46 46) u110 110),Z2479,Z2479⟩,Z3300⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1003,(R (R Z4838 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1656,(R Z6202 u40 40),Z1656,Z1656⟩,⟨(R u101 Z2734 101),(R (R Z7475 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,⟨Z1187,Z5033,Z1187,Z1187⟩,⟨(R u121 Z2106 121),(R (R Z6758 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R Z7779 u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z665,Z4308,Z665,Z665⟩,⟨(R u91 Z1383 91),Z5375,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2270,(R (R (R Z7013 u6 6) u40 40) u54 54),Z2270,Z2270⟩,Z3199⟩,⟨⟨Z800,(R (R Z4740 u8 8) u72 72),Z800,Z800⟩,⟨Z1513,(R Z5785 u120 120),Z1513,Z1513⟩,⟨(R Z2563 u54 54),(R Z7219 u40 40),(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z830,(R (R Z4765 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1554 27),Z5867,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,Z7283,Z2644,Z2644⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3754,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1031,(R (R Z4888 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1814 u103 103),(R (R Z6428 u46 46) u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R (R Z7554 u46 46) u54 54) u110 110),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z570,(R (R Z4018 u8 8) u72 72),Z570,Z570⟩,⟨Z1219,(R Z5073 u86 86),Z1219,Z1219⟩,⟨Z2198,(R Z6848 u40 40),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7822 u46 46) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z719 u110 110),Z4528,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1421 91),(R Z5420 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R (R Z7047 u46 46) u110 110),Z2411,Z2411⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,(R (R Z4792 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1597 91),(R Z6030 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,(R (R Z7377 u46 46) u110 110),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z411 1),Z3820,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4948 u120 120),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1852,(R Z6626 u40 40),Z1852,Z1852⟩,⟨(R Z2881 u54 54),(R (R (R Z7620 u46 46) u54 54) u110 110),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z603,Z4072,Z603,Z603⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5146,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2230,(R (R Z6872 u46 46) u110 110),Z2230,Z2230⟩,⟨Z3097,(R Z7850 u54 54),Z3097,Z3097⟩⟩,⟨⟨Z755,Z4624,Z755,Z755⟩,⟨Z1467,(R Z5493 u86 86),Z1467,Z1467⟩,⟨Z2442,(R (R Z7101 u46 46) u110 110),Z2442,Z2442⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4810 u8 8) u72 72) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,(R Z6086 u6 6),Z1641,Z1641⟩,⟨Z2683,Z7429,Z2683,Z2683⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨Z1152,Z5005,Z1152,Z1152⟩,⟨(R u101 Z1903 101),Z6698,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2939 121),(R (R Z7712 u46 46) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z621,(R Z4174 u120 120),Z621,Z621⟩,⟨Z1356,(R (R Z5323 u86 86) u120 120),Z1356,Z1356⟩,⟨Z2255,(R Z6966 u6 6),Z2255,Z2255⟩,(R u121 Z3144 121)⟩,⟨⟨Z777,Z4704,Z777,Z777⟩,⟨Z1501,(R Z5747 u120 120),Z1501,Z1501⟩,⟨(R Z2484 u110 110),(R Z7180 u40 40),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3309⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3632,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1011,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1011,Z1011⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6212 u46 46) u110 110),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2742 101),(R Z7480 u54 54),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z510,(R (R Z3980 u8 8) u72 72),Z510,Z510⟩,⟨Z1194,Z5042,Z1194,Z1194⟩,⟨(R u34 Z2126 34),(R (R Z6773 u46 46) u110 110),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2973 121),(R (R Z7785 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,(R Z4348 u86 86),Z671,Z671⟩,⟨(R u91 Z1388 91),Z5379,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R (R Z7019 u6 6) u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3208 u110 110)⟩,⟨⟨Z804,(R (R (R Z4747 u8 8) u72 72) u120 120),Z804,Z804⟩,⟨Z1520,Z5804,Z1520,Z1520⟩,⟨Z2580,(R (R Z7232 u46 46) u110 110),Z2580,Z2580⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z866 65),(R (R Z4776 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),(R Z5954 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2648,(R (R Z7301 u46 46) u110 110),Z2648,Z2648⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3760,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1035,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1035,Z1035⟩,⟨(R u34 Z1821 34),(R (R Z6510 u46 46) u110 110),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2847,(R (R Z7572 u46 46) u110 110),Z2847,Z2847⟩⟩,⟨⟨Z580,(R (R Z4028 u8 8) u72 72),Z580,Z580⟩,⟨(R Z1226 u8 8),(R Z5089 u86 86),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2207,Z6854,Z2207,Z2207⟩,⟨Z3069,(R (R Z7833 u46 46) u110 110),Z3069,Z3069⟩⟩,⟨⟨(R Z723 u110 110),Z4548,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1425 91),(R Z5433 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,Z7069,Z2418,Z2418⟩,Z3265⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3517,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z918,(R (R Z4796 u8 8) u72 72),Z918,Z918⟩,⟨Z1621,(R Z6044 u6 6),Z1621,Z1621⟩,⟨Z2665,(R (R (R Z7385 u46 46) u54 54) u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1083,(R Z4957 u86 86),Z1083,Z1083⟩,⟨Z1862,(R Z6642 u54 54),Z1862,Z1862⟩,⟨(R u57 Z2915 57),(R (R (R Z7661 u40 40) u46 46) u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,⟨Z1329,(R Z5193 u86 86),Z1329,Z1329⟩,⟨Z2235,(R (R Z6914 u6 6) u54 54),Z2235,Z2235⟩,Z3102⟩,⟨⟨Z761,Z4644,Z761,Z761⟩,⟨Z1475,(R Z5577 u120 120),Z1475,Z1475⟩,⟨(R Z2460 u40 40),(R (R Z7139 u46 46) u110 110),(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),(R (R Z4817 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,(R Z6096 u6 6),Z1647,Z1647⟩,⟨Z2693,(R (R (R Z7462 u40 40) u46 46) u110 110),Z2693,Z2693⟩⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,⟨Z1177,Z5021,Z1177,Z1177⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R Z6718 u6 6),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z7721 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4196 u86 86),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1364 27),Z5363,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2259,(R (R (R Z6976 u6 6) u46 46) u110 110),Z2259,Z2259⟩,Z3158⟩,⟨⟨Z783,(R Z4720 u120 120),Z783,Z783⟩,⟨Z1505,Z5760,Z1505,Z1505⟩,⟨(R u121 Z2519 121),Z7198,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3642,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1015,(R (R Z4859 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z6272 u46 46) u110 110),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2784,(R Z7509 u54 54),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3988 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1198,(R Z5047 u120 120),Z1198,Z1198⟩,⟨Z2159,(R Z6798 u40 40),Z2159,Z2159⟩,⟨(R u121 Z2977 121),(R Z7799 u40 40),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z683,(R Z4408 u120 120),Z683,Z683⟩,⟨(R u91 Z1392 91),Z5403,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7024 u6 6) u46 46) u54 54) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219⟩,⟨⟨Z810,(R (R Z4752 u8 8) u72 72),Z810,Z810⟩,⟨Z1527,Z5816,Z1527,Z1527⟩,⟨(R Z2591 u98 98),(R Z7267 u40 40),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z822,(R (R Z4758 u8 8) u72 72),Z822,Z822⟩,⟨Z1538,Z5846,Z1538,Z1538⟩,⟨Z2606,(R Z7275 u54 54),Z2606,Z2606⟩⟩,⟨⟨(R Z190 u72 72),Z3651,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1022,(R (R Z4868 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6338 u54 54),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z7544 u40 40),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4000 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1205,Z5055,Z1205,Z1205⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z6815 u54 54),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z2982 121),(R (R (R Z7807 u40 40) u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z702,(R Z4456 u120 120),Z702,Z702⟩,⟨(R u27 Z1397 27),Z5411,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,(R Z7033 u6 6),Z2392,Z2392⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,(R (R (R Z4784 u8 8) u72 72) u86 86),Z883,Z883⟩,⟨(R u91 Z1584 91),Z5978,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,(R (R Z7337 u46 46) u110 110),Z2654,Z2654⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3780,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1040,Z4910,Z1040,Z1040⟩,⟨(R u34 Z1832 34),(R (R (R Z6605 u40 40) u46 46) u110 110),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7608 u40 40),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z592,(R (R Z4038 u8 8) u72 72),Z592,Z592⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R Z5099 u86 86),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2221,(R Z6861 u40 40),Z2221,Z2221⟩,⟨Z3077,(R (R Z7838 u46 46) u110 110),Z3077,Z3077⟩⟩,⟨⟨Z728,Z4592,Z728,Z728⟩,⟨(R u91 Z1430 91),(R (R Z5460 u86 86) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),Z7078,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z931 u86 86),(R (R (R Z4801 u8 8) u72 72) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1628,(R (R Z6070 u6 6) u40 40),Z1628,Z1628⟩,⟨Z2672,(R (R Z7405 u46 46) u110 110),Z2672,Z2672⟩⟩,⟨⟨Z471,Z3832,Z471,Z471⟩,⟨Z1094,Z4982,Z1094,Z1094⟩,⟨(R Z1867 u98 98),(R (R Z6668 u46 46) u110 110),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u121 Z2932 121),(R (R Z7674 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,⟨Z1347,Z5265,Z1347,Z1347⟩,⟨Z2244,(R Z6941 u6 6),Z2244,Z2244⟩,(R u57 Z3118 57)⟩,⟨⟨Z770,Z4676,Z770,Z770⟩,⟨Z1493,(R Z5713 u120 120),Z1493,Z1493⟩,⟨Z2470,(R Z7150 u40 40),Z2470,Z2470⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3599,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,(R (R Z4829 u8 8) u72 72),Z992,Z992⟩,⟨Z1653,(R (R Z6146 u46 46) u110 110),Z1653,Z1653⟩,⟨(R Z2699 u120 120),(R Z7471 u54 54),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1183,Z5028,Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R (R Z6742 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),(R Z7774 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z654,Z4292,Z654,Z654⟩,⟨(R u91 Z1380 91),Z5370,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2267,(R (R Z7006 u6 6) u54 54),Z2267,Z2267⟩,Z3193⟩,⟨⟨Z796,(R (R (R Z4736 u8 8) u72 72) u86 86),Z796,Z796⟩,⟨Z1510,Z5780,Z1510,Z1510⟩,⟨Z2537,Z7210,Z2537,Z2537⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z827 u72 72),(R (R Z4762 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1547 u86 86),(R Z5857 u120 120),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2639,(R (R (R Z7280 u46 46) u54 54) u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3750,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1028,(R (R Z4876 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1811,(R (R Z6380 u46 46) u110 110),Z1811,Z1811⟩,⟨Z2815,Z7550,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4008 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1212,Z5065,Z1212,Z1212⟩,⟨Z2193,(R (R Z6823 u46 46) u110 110),Z2193,Z2193⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7819 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z709,Z4472,Z709,Z709⟩,⟨(R u27 Z1402 27),Z5415,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7040,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,(R (R Z4788 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1591 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,(R Z7372 u40 40),Z2658,Z2658⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3794,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1063 u5 5),Z4943,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1849,(R (R Z6618 u40 40) u54 54),Z1849,Z1849⟩,⟨Z2868,(R Z7615 u54 54),Z2868,Z2868⟩⟩,⟨⟨Z598,(R (R Z4048 u8 8) u72 72),Z598,Z598⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2226,(R (R Z6869 u46 46) u110 110),Z2226,Z2226⟩,⟨Z3094,(R (R Z7842 u46 46) u110 110),Z3094,Z3094⟩⟩,⟨⟨Z749,Z4612,Z749,Z749⟩,⟨Z1455,(R Z5473 u86 86),Z1455,Z1455⟩,⟨(R Z2434 u103 103),(R (R Z7089 u46 46) u110 110),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3274⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨(R Z935 u86 86),(R (R (R Z4807 u8 8) u72 72) u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1632,(R (R (R Z6080 u6 6) u46 46) u110 110),Z1632,Z1632⟩,⟨Z2677,(R Z7426 u40 40),Z2677,Z2677⟩⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,⟨Z1106,Z4990,Z1106,Z1106⟩,⟨(R u101 Z1899 101),(R Z6680 u54 54),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2936 121),(R Z7682 u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,⟨Z1352,(R Z5316 u86 86),Z1352,Z1352⟩,⟨Z2251,(R (R (R Z6953 u6 6) u46 46) u110 110),Z2251,Z2251⟩,(R u121 Z3138 121)⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨Z1498,(R Z5734 u120 120),Z1498,Z1498⟩,⟨Z2480,(R (R (R Z7160 u46 46) u54 54) u110 110),Z2480,Z2480⟩,Z3302⟩⟩,⟨⟨⟨Z149,Z3616,Z149,Z149⟩,⟨Z1005,(R (R Z4849 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1657,Z6206,Z1657,Z1657⟩,⟨(R u101 Z2736 101),(R (R (R Z7476 u46 46) u54 54) u110 110),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z507,(R (R Z3974 u8 8) u72 72),Z507,Z507⟩,⟨Z1188,Z5035,Z1188,Z1188⟩,⟨(R u121 Z2109 121),(R Z6761 u54 54),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),(R (R Z7782 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z666,Z4312,Z666,Z666⟩,⟨(R u91 Z1384 91),Z5376,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2272,(R (R Z7014 u6 6) u40 40),Z2272,Z2272⟩,Z3202⟩,⟨⟨(R Z801 u8 8),(R (R Z4741 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,Z5789,Z1514,Z1514⟩,⟨Z2568,(R (R Z7221 u46 46) u110 110),Z2568,Z2568⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z836 1),(R (R Z4766 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1558 27),(R Z5869 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2645,(R Z7284 u54 54),Z2645,Z2645⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3756,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1032,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1032,Z1032⟩,⟨(R Z1817 u103 103),(R (R Z6470 u46 46) u110 110),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2831 u39 39),(R (R Z7555 u46 46) u110 110),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z574,(R (R Z4020 u8 8) u72 72),Z574,Z574⟩,⟨(R Z1222 u8 8),Z5083,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2201,Z6849,Z2201,Z2201⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7824 u54 54),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z720 u110 110),Z4532,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1422 91),(R (R Z5427 u86 86) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z7049,Z2412,Z2412⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R (R Z4793 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1598 91),(R Z6034 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,(R Z7380 u54 54),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4951,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1853,(R (R Z6630 u46 46) u110 110),Z1853,Z1853⟩,⟨(R (R Z2882 u40 40) u54 54),(R (R Z7621 u46 46) u110 110),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨Z604,Z4088,Z604,Z604⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5183 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2231,(R (R Z6873 u46 46) u110 110),Z2231,Z2231⟩,Z3099⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1468,Z5542,Z1468,Z1468⟩,⟨Z2445,(R Z7110 u40 40),Z2445,Z2445⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4811 u8 8) u72 72) u86 86),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,(R Z6088 u6 6),Z1642,Z1642⟩,⟨Z2687,(R (R Z7438 u46 46) u110 110),Z2687,Z2687⟩⟩,⟨⟨Z485,Z3862,Z485,Z485⟩,⟨Z1158,Z5006,Z1158,Z1158⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6700,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z7718 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4178,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1357,Z5342,Z1357,Z1357⟩,⟨Z2256,(R (R Z6968 u6 6) u54 54),Z2256,Z2256⟩,(R u121 Z3149 121)⟩,⟨⟨Z778,Z4708,Z778,Z778⟩,⟨Z1502,Z5750,Z1502,Z1502⟩,⟨(R Z2485 u110 110),(R (R Z7182 u46 46) u110 110),(R Z2485 u110 110),(R Z2485 u110 110)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3633,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1012,(R (R Z4856 u8 8) u72 72),Z1012,Z1012⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6222 u54 54),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2745 101),(R (R Z7495 u46 46) u110 110),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z511,(R (R Z3982 u8 8) u72 72),Z511,Z511⟩,⟨Z1195,(R Z5043 u120 120),Z1195,Z1195⟩,⟨(R u34 Z2132 34),(R Z6785 u40 40),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u121 Z2974 121),(R (R Z7786 u46 46) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z672,(R (R Z4356 u86 86) u120 120),Z672,Z672⟩,⟨(R u91 Z1389 91),(R Z5386 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z7020 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3209 u110 110)⟩,⟨⟨Z806,(R (R Z4748 u8 8) u72 72),Z806,Z806⟩,⟨Z1521,(R Z5811 u120 120),Z1521,Z1521⟩,⟨Z2585,(R (R Z7242 u46 46) u110 110),Z2585,Z2585⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z868 65),(R (R Z4777 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1566 27),Z5962,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2649,(R (R Z7314 u46 46) u110 110),Z2649,Z2649⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1036,(R (R Z4901 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u34 Z1822 34),(R (R Z6512 u46 46) u110 110),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2850,(R (R Z7582 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨Z582,(R (R Z4030 u8 8) u72 72),Z582,Z582⟩,⟨Z1232,(R Z5090 u86 86),Z1232,Z1232⟩,⟨Z2211,(R Z6856 u40 40),Z2211,Z2211⟩,⟨Z3073,(R (R (R Z7834 u46 46) u54 54) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z724,(R Z4576 u120 120),Z724,Z724⟩,⟨(R u91 Z1426 91),(R Z5441 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,Z7071,Z2420,Z2420⟩,Z3266⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3519,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z924,(R (R Z4797 u8 8) u72 72),Z924,Z924⟩,⟨Z1622,(R Z6046 u6 6),Z1622,Z1622⟩,⟨Z2666,(R (R Z7386 u46 46) u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1089 u86 86),(R Z4958 u86 86),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1863,(R Z6644 u54 54),Z1863,Z1863⟩,⟨(R u57 Z2917 57),(R Z7663 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z608,Z4120,Z608,Z608⟩,⟨Z1330,Z5198,Z1330,Z1330⟩,⟨Z2236,(R (R (R Z6926 u6 6) u46 46) u110 110),Z2236,Z2236⟩,Z3103⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨Z1476,Z5587,Z1476,Z1476⟩,⟨Z2466,(R (R (R Z7146 u40 40) u46 46) u110 110),Z2466,Z2466⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,(R Z6098 u6 6),Z1649,Z1649⟩,⟨(R Z2694 u120 120),(R Z7463 u40 40),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨Z1178,Z5022,Z1178,Z1178⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z6719 u6 6),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2944 121),(R (R Z7722 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4204,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1365 27),Z5364,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2260,(R (R Z6979 u6 6) u54 54),Z2260,Z2260⟩,(R Z3180 u54 54)⟩,⟨⟨Z784,Z4724,Z784,Z784⟩,⟨Z1506,Z5763,Z1506,Z1506⟩,⟨(R u121 Z2523 121),(R Z7199 u54 54),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z1016,(R (R Z4861 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1765,(R Z6318 u40 40),Z1765,Z1765⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7516 u46 46) u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z3990 u8 8) u72 72) u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,Z5048,Z1199,Z1199⟩,⟨(R (R Z2164 u98 98) u110 110),(R (R Z6800 u46 46) u110 110),(R (R Z2164 u98 98) u110 110),(R (R Z2164 u98 98) u110 110)⟩,⟨(R u121 Z2978 121),(R (R (R Z7803 u40 40) u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z694 u46 46),Z4428,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u91 Z1393 91),(R Z5404 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2325 u110 110),(R (R (R Z7025 u6 6) u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3220⟩,⟨⟨Z813,(R (R (R Z4753 u8 8) u72 72) u86 86),Z813,Z813⟩,⟨Z1529,Z5820,Z1529,Z1529⟩,⟨(R Z2592 u98 98),(R Z7268 u40 40),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z824 u72 72),(R (R Z4759 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1539,Z5851,Z1539,Z1539⟩,⟨Z2616,Z7276,Z2616,Z2616⟩⟩,⟨⟨Z191,Z3716,Z191,Z191⟩,⟨Z1025,(R (R Z4871 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1799,(R Z6340 u54 54),Z1799,Z1799⟩,⟨Z2806,(R Z7545 u40 40),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4002 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z5056,Z1206,Z1206⟩,⟨(R (R Z2169 u98 98) u110 110),Z6820,(R (R Z2169 u98 98) u110 110),(R (R Z2169 u98 98) u110 110)⟩,⟨Z2998,(R (R Z7812 u40 40) u54 54),Z2998,Z2998⟩⟩,⟨⟨Z703,Z4460,Z703,Z703⟩,⟨(R u27 Z1398 27),(R Z5412 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R Z7036 u6 6),Z2401,Z2401⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R (R Z4785 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1585 91),Z5986,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2655,(R (R Z7347 u46 46) u110 110),Z2655,Z2655⟩⟩,⟨⟨(R Z347 u72 72),Z3786,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1041,Z4914,Z1041,Z1041⟩,⟨(R u34 Z1833 34),(R (R (R Z6606 u40 40) u46 46) u110 110),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2858 u103 103),(R Z7610 u40 40),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z593,(R (R Z4040 u8 8) u72 72),Z593,Z593⟩,⟨(R (R Z1252 u72 72) u120 120),Z5115,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2222,(R (R Z6863 u46 46) u110 110),Z2222,Z2222⟩,⟨Z3091,(R (R Z7839 u46 46) u110 110),Z3091,Z3091⟩⟩,⟨⟨Z729,Z4596,Z729,Z729⟩,⟨Z1446,(R Z5462 u86 86),Z1446,Z1446⟩,⟨(R Z2430 u103 103),Z7081,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u86 86),(R (R (R Z4802 u8 8) u72 72) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1629,(R (R Z6072 u6 6) u40 40),Z1629,Z1629⟩,⟨Z2673,(R Z7415 u40 40),Z2673,Z2673⟩⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,⟨Z1096,Z4985,Z1096,Z1096⟩,⟨(R Z1868 u98 98),(R (R Z6670 u46 46) u110 110),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u121 Z2933 121),(R (R (R Z7675 u46 46) u54 54) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z613,Z4144,Z613,Z613⟩,⟨Z1349,Z5297,Z1349,Z1349⟩,⟨Z2245,(R Z6942 u6 6),Z2245,Z2245⟩,(R u121 Z3132 121)⟩,⟨⟨Z771,(R Z4680 u120 120),Z771,Z771⟩,⟨Z1494,(R Z5721 u120 120),Z1494,Z1494⟩,⟨Z2471,(R (R Z7152 u46 46) u110 110),Z2471,Z2471⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,(R (R Z4831 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1654,(R (R Z6148 u46 46) u110 110),Z1654,Z1654⟩,⟨(R u101 Z2729 101),Z7472,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z502,Z3881,Z502,Z502⟩,⟨Z1184,Z5029,Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R Z6745 u54 54),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),(R (R Z7776 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z656,(R Z4300 u120 120),Z656,Z656⟩,⟨(R u91 Z1381 91),Z5372,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2268,(R Z7008 u6 6),Z2268,Z2268⟩,Z3195⟩,⟨⟨(R Z798 u8 8),(R (R Z4738 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,(R Z5783 u120 120),Z1511,Z1511⟩,⟨Z2541,(R Z7212 u54 54),Z2541,Z2541⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3417,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z828 u72 72),(R (R Z4763 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1548 u86 86),(R Z5863 u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2641,(R (R Z7281 u46 46) u110 110),Z2641,Z2641⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3752,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1029,(R (R Z4882 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1812 u103 103),(R Z6390 u54 54),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7552 u46 46) u110 110),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z560,(R (R Z4012 u8 8) u72 72),Z560,Z560⟩,⟨Z1214,Z5066,Z1214,Z1214⟩,⟨Z2194,(R Z6826 u54 54),Z2194,Z2194⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7820 u46 46) u54 54) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z711,(R Z4500 u120 120),Z711,Z711⟩,⟨(R u27 Z1403 27),Z5417,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2407 u39 39),Z7044,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,(R (R Z4789 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1592 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2659,(R Z7375 u40 40),Z2659,Z2659⟩⟩,⟨⟨(R Z352 u103 103),Z3799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4946,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1850,(R Z6622 u40 40),Z1850,Z1850⟩,⟨Z2877,(R (R Z7618 u46 46) u110 110),Z2877,Z2877⟩⟩,⟨⟨Z600,Z4050,Z600,Z600⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5136,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,(R (R Z6870 u46 46) u110 110),Z2227,Z2227⟩,⟨Z3095,(R Z7843 u54 54),Z3095,Z3095⟩⟩,⟨⟨Z752,Z4616,Z752,Z752⟩,⟨Z1457,(R Z5478 u86 86),Z1457,Z1457⟩,⟨Z2435,Z7096,Z2435,Z2435⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R (R Z4808 u8 8) u72 72) u86 86),Z936,Z936⟩,⟨Z1635,(R Z6082 u6 6),Z1635,Z1635⟩,⟨Z2681,Z7427,Z2681,Z2681⟩⟩,⟨⟨Z481,Z3859,Z481,Z481⟩,⟨Z1148,Z4993,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z6684,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2937 121),(R (R Z7699 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z617,Z4158,Z617,Z617⟩,⟨Z1354,(R Z5317 u86 86),Z1354,Z1354⟩,⟨Z2253,(R (R Z6956 u6 6) u54 54),Z2253,Z2253⟩,(R u121 Z3142 121)⟩,⟨⟨Z775,(R Z4696 u120 120),Z775,Z775⟩,⟨Z1499,Z5737,Z1499,Z1499⟩,⟨Z2481,(R (R Z7161 u46 46) u110 110),Z2481,Z2481⟩,Z3303⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z1006,(R (R Z4850 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1658,Z6208,Z1658,Z1658⟩,⟨(R u101 Z2738 101),(R (R Z7477 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z508,(R (R Z3976 u8 8) u72 72),Z508,Z508⟩,⟨Z1190,Z5039,Z1190,Z1190⟩,⟨Z2112,Z6762,Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R (R Z7783 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z669,(R Z4320 u86 86),Z669,Z669⟩,⟨(R u91 Z1385 91),Z5377,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2274,(R (R Z7015 u6 6) u40 40),Z2274,Z2274⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z802 u8 8),(R (R Z4742 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1515,Z5793,Z1515,Z1515⟩,⟨Z2574,(R Z7230 u40 40),Z2574,Z2574⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z859 65),(R (R Z4767 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1559 27),(R Z5870 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,Z7286,Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3757,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1033,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1033,Z1033⟩,⟨Z1818,Z6488,Z1818,Z1818⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z7556 u46 46) u110 110),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z576,(R (R Z4022 u8 8) u72 72),Z576,Z576⟩,⟨(R Z1224 u8 8),(R Z5084 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2203,(R (R Z6850 u46 46) u110 110),Z2203,Z2203⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7827 u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4540 u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1423 91),(R Z5431 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z7062 u46 46) u110 110),Z2414,Z2414⟩,Z3263⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3509,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z909,(R (R Z4794 u8 8) u72 72),Z909,Z909⟩,⟨Z1606,(R Z6038 u6 6),Z1606,Z1606⟩,⟨Z2663,(R (R Z7383 u46 46) u110 110),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z437 65),Z3822,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1079,(R Z4952 u86 86),Z1079,Z1079⟩,⟨Z1854,(R (R Z6632 u46 46) u110 110),Z1854,Z1854⟩,⟨(R Z2884 u40 40),(R (R Z7637 u46 46) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨Z2232,(R (R (R Z6895 u6 6) u46 46) u110 110),Z2232,Z2232⟩,Z3100⟩,⟨⟨Z759,(R Z4636 u120 120),Z759,Z759⟩,⟨Z1469,(R Z5547 u120 120),Z1469,Z1469⟩,⟨Z2454,(R (R Z7112 u46 46) u110 110),Z2454,Z2454⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),(R (R (R Z4812 u8 8) u72 72) u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,(R (R Z6090 u6 6) u54 54),Z1643,Z1643⟩,⟨Z2688,(R (R Z7455 u46 46) u110 110),Z2688,Z2688⟩⟩,⟨⟨Z486,Z3863,Z486,Z486⟩,⟨Z1164,(R Z5008 u120 120),Z1164,Z1164⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z6713 u6 6),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u121 Z2941 121),(R (R Z7719 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4180,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1358,(R Z5348 u120 120),Z1358,Z1358⟩,⟨Z2257,(R Z6970 u6 6),Z2257,Z2257⟩,(R u121 Z3150 121)⟩,⟨⟨Z780,(R Z4712 u120 120),Z780,Z780⟩,⟨Z1503,Z5753,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z7190,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z165,Z3637,Z165,Z165⟩,⟨Z1013,(R (R Z4857 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u34 Z1726 34),(R Z6224 u54 54),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u101 Z2746 101),(R Z7504 u40 40),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3984 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1196,Z5044,Z1196,Z1196⟩,⟨(R u34 Z2137 34),(R (R Z6787 u46 46) u110 110),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2975 121),(R Z7791 u54 54),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z674,(R Z4360 u86 86),Z674,Z674⟩,⟨(R u91 Z1390 91),(R Z5399 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z7022 u6 6) u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3210 u110 110)⟩,⟨⟨Z807,(R (R Z4749 u8 8) u72 72),Z807,Z807⟩,⟨Z1524,(R Z5812 u120 120),Z1524,Z1524⟩,⟨(R Z2588 u98 98),(R (R Z7259 u46 46) u110 110),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z872 65),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z5966,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2651,(R (R Z7326 u46 46) u110 110),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3763,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1037,(R (R Z4902 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1826,(R (R Z6580 u46 46) u110 110),Z1826,Z1826⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7599 u46 46) u110 110),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z583,(R (R Z4032 u8 8) u72 72),Z583,Z583⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5091 u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2217,(R (R (R Z6857 u40 40) u46 46) u110 110),Z2217,Z2217⟩,⟨Z3074,(R (R Z7835 u46 46) u110 110),Z3074,Z3074⟩⟩,⟨⟨Z725,Z4580,Z725,Z725⟩,⟨(R u91 Z1427 91),(R Z5442 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,Z7073,Z2421,Z2421⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z925,(R (R Z4798 u8 8) u72 72),Z925,Z925⟩,⟨Z1623,(R Z6048 u6 6),Z1623,Z1623⟩,⟨Z2667,(R (R Z7387 u46 46) u110 110),Z2667,Z2667⟩⟩,⟨⟨Z455,Z3828,Z455,Z455⟩,⟨(R Z1091 u86 86),(R Z4960 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1864,(R (R Z6656 u46 46) u110 110),Z1864,Z1864⟩,⟨(R u57 Z2929 57),(R Z7665 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,⟨Z1331,(R Z5204 u120 120),Z1331,Z1331⟩,⟨Z2239,(R Z6927 u6 6),Z2239,Z2239⟩,Z3105⟩,⟨⟨Z765,(R Z4660 u120 120),Z765,Z765⟩,⟨Z1481,Z5596,Z1481,Z1481⟩,⟨Z2467,(R Z7147 u40 40),Z2467,Z2467⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z979 91),(R (R Z4826 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,(R Z6100 u6 6),Z1650,Z1650⟩,⟨(R Z2695 u120 120),(R (R Z7465 u40 40) u54 54),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,⟨Z1180,Z5023,Z1180,Z1180⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z6724 u6 6),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u121 Z2945 121),(R Z7769 u40 40),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z645,(R Z4240 u120 120),Z645,Z645⟩,⟨(R u27 Z1377 27),Z5365,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2261,(R (R (R Z6986 u6 6) u46 46) u110 110),Z2261,Z2261⟩,(R Z3181 u46 46)⟩,⟨⟨Z787,Z4732,Z787,Z787⟩,⟨Z1507,(R Z5764 u120 120),Z1507,Z1507⟩,⟨(R u121 Z2525 121),Z7200,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3317⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨Z1018,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1018,Z1018⟩,⟨Z1773,(R (R Z6328 u46 46) u110 110),Z1773,Z1773⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7533 u46 46) u110 110),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z3992 u8 8) u72 72) u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1200,(R Z5051 u120 120),Z1200,Z1200⟩,⟨(R (R Z2165 u98 98) u110 110),(R Z6803 u54 54),(R (R Z2165 u98 98) u110 110),(R (R Z2165 u98 98) u110 110)⟩,⟨(R u121 Z2979 121),(R (R (R Z7804 u40 40) u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z698,Z4436,Z698,Z698⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨Z2382,(R (R (R Z7026 u6 6) u46 46) u110 110),Z2382,Z2382⟩,Z3233⟩,⟨⟨Z815,(R (R Z4755 u8 8) u72 72),Z815,Z815⟩,⟨Z1530,Z5822,Z1530,Z1530⟩,⟨(R Z2593 u98 98),(R Z7270 u40 40),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z825 u72 72),(R (R Z4760 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1542,(R Z5853 u120 120),Z1542,Z1542⟩,⟨Z2626,(R (R Z7278 u46 46) u110 110),Z2626,Z2626⟩⟩,⟨⟨(R Z192 u72 72),Z3722,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1026,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1026,Z1026⟩,⟨Z1800,(R Z6370 u40 40),Z1800,Z1800⟩,⟨Z2811,(R (R Z7546 u46 46) u110 110),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4004 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,Z5062,Z1208,Z1208⟩,⟨Z2170,(R Z6821 u40 40),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7816 u40 40) u54 54),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u27 Z1399 27),(R Z5413 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7038,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,(R (R Z4786 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1586 91),(R Z5998 u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R (R Z7364 u46 46) u110 110),Z2656,Z2656⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3787,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1042,Z4930,Z1042,Z1042⟩,⟨(R u34 Z1834 34),(R (R (R Z6607 u40 40) u46 46) u110 110),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2864,(R Z7611 u40 40),Z2864,Z2864⟩⟩,⟨⟨Z595,(R (R Z4042 u8 8) u72 72),Z595,Z595⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z5116,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2223,Z6865,Z2223,Z2223⟩,⟨Z3092,(R (R (R Z7840 u46 46) u54 54) u110 110),Z3092,Z3092⟩⟩,⟨⟨Z733,Z4604,Z733,Z733⟩,⟨Z1447,(R Z5463 u86 86),Z1447,Z1447⟩,⟨(R Z2432 u103 103),Z7082,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,(R (R (R Z4804 u8 8) u72 72) u86 86),Z933,Z933⟩,⟨Z1630,(R Z6076 u6 6),Z1630,Z1630⟩,⟨Z2675,(R (R Z7417 u46 46) u110 110),Z2675,Z2675⟩⟩,⟨⟨Z475,Z3835,Z475,Z475⟩,⟨Z1097,Z4986,Z1097,Z1097⟩,⟨(R Z1870 u98 98),(R (R Z6672 u46 46) u110 110),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u121 Z2934 121),(R (R Z7676 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z614,Z4146,Z614,Z614⟩,⟨Z1350,(R Z5313 u86 86),Z1350,Z1350⟩,⟨Z2248,(R (R Z6943 u6 6) u54 54),Z2248,Z2248⟩,(R u121 Z3136 121)⟩,⟨⟨Z772,Z4684,Z772,Z772⟩,⟨Z1495,Z5723,Z1495,Z1495⟩,⟨Z2478,(R (R Z7158 u46 46) u110 110),Z2478,Z2478⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1002,Z1002⟩,⟨Z1655,Z6174,Z1655,Z1655⟩,⟨(R u101 Z2732 101),(R (R Z7474 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,⟨Z1186,(R Z5032 u120 120),Z1186,Z1186⟩,⟨(R u121 Z2102 121),(R Z6756 u40 40),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z7778,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z660,Z4304,Z660,Z660⟩,⟨(R u91 Z1382 91),Z5373,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2269,(R (R (R (R Z7010 u6 6) u40 40) u46 46) u110 110),Z2269,Z2269⟩,Z3197⟩,⟨⟨(R Z799 u8 8),(R (R Z4739 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,(R Z5784 u120 120),Z1512,Z1512⟩,⟨(R u34 Z2557 34),Z7213,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u72 72),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1552 u86 86),(R Z5865 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2642,(R (R Z7282 u46 46) u110 110),Z2642,Z2642⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3753,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1030,(R (R Z4886 u8 8) u72 72),Z1030,Z1030⟩,⟨(R Z1813 u103 103),Z6422,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z7553 u46 46) u110 110),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z565,(R (R Z4016 u8 8) u72 72),Z565,Z565⟩,⟨Z1216,Z5070,Z1216,Z1216⟩,⟨Z2197,(R (R Z6833 u46 46) u110 110),Z2197,Z2197⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7821 u46 46) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨(R u27 Z1404 27),(R Z5418 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,Z7046,Z2409,Z2409⟩,Z3259⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z905,(R (R Z4790 u8 8) u72 72),Z905,Z905⟩,⟨(R u91 Z1596 91),(R Z6018 u54 54),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2660,(R Z7376 u40 40),Z2660,Z2660⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨(R (R Z1066 u5 5) u53 53),Z4947,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1851,(R Z6624 u40 40),Z1851,Z1851⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7619 u46 46) u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5141,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2229,(R (R (R Z6871 u46 46) u54 54) u110 110),Z2229,Z2229⟩,⟨Z3096,Z7845,Z3096,Z3096⟩⟩,⟨⟨Z754,Z4620,Z754,Z754⟩,⟨Z1461,(R Z5485 u86 86),Z1461,Z1461⟩,⟨Z2441,(R Z7099 u40 40),Z2441,Z2441⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z941 27),(R (R (R (R Z4809 u8 8) u72 72) u86 86) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,(R Z6084 u6 6),Z1640,Z1640⟩,⟨Z2682,(R (R Z7428 u46 46) u110 110),Z2682,Z2682⟩⟩,⟨⟨Z482,Z3860,Z482,Z482⟩,⟨Z1151,(R Z4998 u120 120),Z1151,Z1151⟩,⟨(R u101 Z1902 101),Z6696,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2938 121),(R (R (R Z7706 u40 40) u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨Z1355,(R Z5321 u86 86),Z1355,Z1355⟩,⟨Z2254,(R (R (R Z6965 u6 6) u46 46) u110 110),Z2254,Z2254⟩,(R u121 Z3143 121)⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨Z1500,Z5746,Z1500,Z1500⟩,⟨(R Z2483 u110 110),(R (R Z7162 u46 46) u110 110),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3306⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3620,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1008,(R (R Z4851 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6210 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z7478 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z509,(R (R Z3978 u8 8) u72 72),Z509,Z509⟩,⟨Z1193,Z5041,Z1193,Z1193⟩,⟨Z2117,(R Z6771 u40 40),Z2117,Z2117⟩,⟨(R u57 Z2956 57),(R (R (R Z7784 u46 46) u54 54) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,(R Z4324 u86 86),Z670,Z670⟩,⟨(R u91 Z1387 91),(R Z5378 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2275,(R (R (R Z7016 u6 6) u46 46) u110 110),Z2275,Z2275⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z803 u8 8),(R (R Z4743 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1517,Z5799,Z1517,Z1517⟩,⟨Z2578,Z7231,Z2578,Z2578⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z862 65),(R (R Z4771 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1560 27),(R Z5871 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2647,(R Z7287 u54 54),Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3758,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1034,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1034,Z1034⟩,⟨(R u34 Z1820 34),Z6506,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2845,(R Z7570 u40 40),Z2845,Z2845⟩⟩,⟨⟨Z578,(R (R Z4024 u8 8) u72 72),Z578,Z578⟩,⟨(R Z1225 u8 8),Z5085,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2205,Z6852,Z2205,Z2205⟩,⟨Z3052,(R Z7830 u54 54),Z3052,Z3052⟩⟩,⟨⟨(R Z722 u110 110),Z4544,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1424 91),(R Z5432 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z7068,Z2415,Z2415⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z913,(R (R (R Z4795 u8 8) u72 72) u120 120),Z913,Z913⟩,⟨Z1620,(R Z6042 u6 6),Z1620,Z1620⟩,⟨Z2664,(R (R Z7384 u46 46) u110 110),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1081,(R Z4953 u86 86),Z1081,Z1081⟩,⟨Z1861,Z6636,Z1861,Z1861⟩,⟨(R (R Z2885 u40 40) u54 54),(R (R Z7654 u46 46) u110 110),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨Z606,(R Z4108 u120 120),Z606,Z606⟩,⟨Z1324,(R Z5187 u120 120),Z1324,Z1324⟩,⟨Z2233,(R (R (R Z6911 u6 6) u46 46) u110 110),Z2233,Z2233⟩,Z3101⟩,⟨⟨Z760,Z4640,Z760,Z760⟩,⟨Z1470,(R Z5555 u120 120),Z1470,Z1470⟩,⟨(R Z2458 u46 46),(R (R Z7122 u46 46) u110 110),(R Z2458 u46 46),(R Z2458 u46 46)⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),(R (R Z4816 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R Z6094 u6 6),Z1646,Z1646⟩,⟨Z2689,(R Z7458 u54 54),Z2689,Z2689⟩⟩,⟨⟨Z489,Z3864,Z489,Z489⟩,⟨Z1176,Z5012,Z1176,Z1176⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6717 u6 6),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2942 121),(R (R (R Z7720 u46 46) u54 54) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4186,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1363 27),(R Z5359 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2258,(R (R Z6974 u6 6) u40 40),Z2258,Z2258⟩,Z3155⟩,⟨⟨Z781,(R Z4716 u120 120),Z781,Z781⟩,⟨Z1504,Z5758,Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R (R Z7196 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3639,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1014,(R (R Z4858 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u38 (R u34 Z1729 34) 38),Z6266,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2748,(R (R Z7506 u46 46) u110 110),Z2748,Z2748⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3986 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1197,Z5046,Z1197,Z1197⟩,⟨Z2147,(R Z6790 u54 54),Z2147,Z2147⟩,⟨(R u121 Z2976 121),(R (R (R Z7797 u40 40) u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z677,Z4382,Z677,Z677⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z7023 u6 6) u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211⟩,⟨⟨Z809,(R (R Z4751 u8 8) u72 72),Z809,Z809⟩,⟨Z1526,(R Z5813 u120 120),Z1526,Z1526⟩,⟨(R Z2590 u98 98),(R (R (R Z7266 u40 40) u46 46) u110 110),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z875 65),(R (R Z4781 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1572 27),Z5970,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2652,Z7327,Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3775,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1038,(R (R Z4903 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1827,Z6596,Z1827,Z1827⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R (R Z7606 u40 40) u46 46) u110 110),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z588,(R (R (R Z4034 u8 8) u72 72) u120 120),Z588,Z588⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5097 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2219,(R Z6858 u40 40),Z2219,Z2219⟩,⟨Z3075,(R (R Z7836 u46 46) u110 110),Z3075,Z3075⟩⟩,⟨⟨Z726,Z4584,Z726,Z726⟩,⟨(R u91 Z1428 91),(R Z5443 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,(R (R Z7076 u46 46) u110 110),Z2424,Z2424⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3522,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,(R (R (R Z4799 u8 8) u72 72) u86 86),Z929,Z929⟩,⟨Z1626,(R Z6066 u6 6),Z1626,Z1626⟩,⟨Z2668,(R Z7392 u54 54),Z2668,Z2668⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨(R Z1092 u86 86),(R Z4963 u86 86),(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨(R Z1865 u98 98),(R (R Z6658 u46 46) u110 110),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u121 Z2930 121),(R (R Z7667 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z610,Z4124,Z610,Z610⟩,⟨Z1344,(R Z5211 u86 86),Z1344,Z1344⟩,⟨Z2242,(R Z6931 u6 6),Z2242,Z2242⟩,(R u57 Z3106 57)⟩,⟨⟨Z766,Z4664,Z766,Z766⟩,⟨Z1482,Z5657,Z1482,Z1482⟩,⟨Z2468,(R Z7148 u40 40),Z2468,Z2468⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),(R (R Z4827 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,Z6112,Z1651,Z1651⟩,⟨(R Z2696 u120 120),(R Z7467 u40 40),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨Z1181,Z5026,Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R (R (R Z6725 u6 6) u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,(R (R (R Z7770 u40 40) u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z647,(R Z4256 u86 86),Z647,Z647⟩,⟨(R u91 Z1378 91),Z5366,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2262,(R (R (R Z7003 u6 6) u46 46) u110 110),Z2262,Z2262⟩,Z3186⟩,⟨⟨Z789,(R (R Z4733 u8 8) u72 72),Z789,Z789⟩,⟨Z1508,(R Z5775 u120 120),Z1508,Z1508⟩,⟨(R u121 Z2529 121),Z7208,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3319⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3647,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1019,(R (R Z4865 u8 8) u72 72),Z1019,Z1019⟩,⟨(R (R Z1786 u33 33) u39 39),Z6332,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7534,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3994 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,(R Z5052 u120 120),Z1201,Z1201⟩,⟨(R Z2166 u110 110),(R Z6810 u40 40),(R Z2166 u110 110),(R Z2166 u110 110)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7805 u40 40) u46 46) u54 54) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z699,Z4448,Z699,Z699⟩,⟨(R u27 Z1395 27),(R Z5408 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R (R Z7028 u6 6) u54 54),Z2388,Z2388⟩,Z3234⟩,⟨⟨Z816,(R (R Z4756 u8 8) u72 72),Z816,Z816⟩,⟨Z1533,(R Z5832 u120 120),Z1533,Z1533⟩,⟨Z2594,(R Z7271 u40 40),Z2594,Z2594⟩,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27243 ok27243)
