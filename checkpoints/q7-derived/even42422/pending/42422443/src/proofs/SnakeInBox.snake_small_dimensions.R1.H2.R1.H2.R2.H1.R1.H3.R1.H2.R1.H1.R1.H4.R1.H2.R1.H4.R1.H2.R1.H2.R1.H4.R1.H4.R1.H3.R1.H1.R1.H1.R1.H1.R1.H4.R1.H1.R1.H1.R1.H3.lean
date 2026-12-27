import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s39361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358887647) (lf 8781650059574266019860) (lf 57349)) (node (lf 10625756967207516225564) (lf 1008898684836642856) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1135012671898730676) (lf 954848890426392604) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025113761) (lf 16577691740) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 92368171745412) (lf 3260687) (lf 7305703374689027883040) (lf 92368171745412)) (node (lf 92919941079177) (lf 117657073221718) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200121538) (lf 864786793483468846) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500738601) (lf 122054918258696) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546515) (lf 3514795) (lf 1062946276330831914) (lf 10671546515)) (node (lf 855780697969049742) (lf 105563719991326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241820693) (lf 1008923971792142422) (lf 6241820693) (lf 6241820693)) (node (lf 62129856946225) (lf 990868890009813004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 103914386186389) (lf 1597552) (lf 120959567364166) (lf 103914386186389)) (node (lf 4362543157) (lf 16912449648) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 1112477078823108628) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950943288) (lf 7305703364793423233038) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1138823) (lf 70927023808625) (lf 792718200034115610) (lf 1138823)) (node (lf 1008911880453079196) (lf 1008913530995081268) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 999907980940656710) (lf 15504007331) (lf 15504007331))) (node (node (lf 112160656171146) (lf 3440927) (lf 129753110380576) (lf 112160656171146)) (node (lf 8560118009301034123428) (lf 1035953271707844708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745539) (lf 7896161328929044070458) (lf 745539) (lf 745539)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227))) (node (node (lf 101715094446217) (lf 3424633) (lf 1062958370958917674) (lf 101715094446217)) (node (lf 62126769446953) (lf 102266258800686) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951382) (lf 1135033558256975974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 111225898279995991999184944) (lf 108861046964236) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8117288054694580748428) (lf 107212585173016) (lf 140752253354076) (lf 8117288054694580748428)) (node (lf 16711622809) (lf 783709905562746904) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976408625308) (lf 1112511164086730778) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599003) (lf 8781587005880947834894) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483134469) (lf 116061638510497148659695712) (lf 114359544709146) (lf 2483134469)) (node (lf 125906229436579) (lf 1144016569262653498) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288176160) (lf 9372080983420424912926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008066820260004) (lf 8781280757807751200776) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14161191059) (lf 3391803) (lf 990882084149346340) (lf 14161191059)) (node (lf 2885984269) (lf 1144050657881211000) (lf 2885984269) (lf 2885984269)) (node (lf 15906611405) (lf 9372080998813587701818) (lf 15906611405) (lf 15906611405)) (node (lf 8389533805) (lf 7305604284502109274124) (lf 8389533805) (lf 8389533805))) (node (node (lf 6862900449933387776138) (lf 3277185) (lf 8707709976285125509168) (lf 6862900449933387776138)) (node (lf 33538661720085) (lf 136351925076026) (lf 33538661720085) (lf 33538661720085)) (node (lf 991317) (lf 1112516660436992008) (lf 991317) (lf 991317)) (node (lf 1859763) (lf 9445723834631716569100) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 1008913529384468508) (lf 8707854109065387671632) (lf 88521357615247)) (node (lf 1548349) (lf 9150611964845915668504) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 16577232932) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658288700) (lf 8707583860102396117012) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134560903) (lf 1157563659344150720) (lf 9445777885523826507802) (lf 10134560903)) (node (lf 11342766215) (lf 1135014321366990912) (lf 11342766215) (lf 11342766215)) (node (lf 141300197630113) (lf 8265105207707556298792) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 6936714436824497684488) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339658901) (lf 3211601) (lf 122056797306916) (lf 99516339658901)) (node (lf 26941189349391) (lf 92369446043676) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513271053890756686) (lf 8412724220483030745172) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 69826438324271) (lf 8560009903114404757516) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143888187405) (lf 13087752250) (lf 8781641067768174051376) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 139652204838996) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 990890333708189708) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 87970459942926) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191075032088930599054) (lf 837756396606275614) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 9371702679952213475356) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689952801) (lf 16577331248) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527037) (lf 108861583835156) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 155655) (lf 140204578824383) (lf 6493974574551758274586) (lf 155655)) (node (lf 106113677910173) (lf 107213658914856) (lf 106113677910173) (lf 106113677910173)) (node (lf 1135012671898681500) (lf 9371909845535072895004) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 141302345474209) (lf 15570722920) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 106507) (lf 3195157) (lf 8707655924293503942688) (lf 106507)) (node (lf 128104447402121) (lf 1135024763170685014) (lf 128104447402121) (lf 128104447402121)) (node (lf 663623) (lf 9150539919346505515054) (lf 663623) (lf 663623)) (node (lf 7584161833) (lf 140746616209416) (lf 7584161833) (lf 7584161833))) (node (node (lf 14429642887) (lf 3424615) (lf 1044938474622779434) (lf 14429642887)) (node (lf 8781505959783715618958) (lf 10604118046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960574963860) (lf 1144031961552912470) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926084202545) (lf 1152998479011069964) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121508719730843) (lf 16913031292) (lf 130855172161606) (lf 121508719730843)) (node (lf 4362543129) (lf 139654889193596) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 846775146168942612) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284712) (lf 8707655914397899292686) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1204363) (lf 70927023743041) (lf 1071941381091835930) (lf 1204363)) (node (lf 2885984291) (lf 1135014320561684532) (lf 2885984291) (lf 2885984291)) (node (lf 17114325179) (lf 9150341752166807830558) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 1062963873282097232) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593097067773902854) (lf 3326241) (lf 8191291205416773091360) (lf 9961593097067773902854)) (node (lf 8560118009301034107016) (lf 1144039662764933220) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1794253) (lf 954865383100809274) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 7305577262904345001996) (lf 7449960547) (lf 7449960547))) (node (node (lf 828750302635278484) (lf 3219847) (lf 1044949469739221034) (lf 828750302635278484)) (node (lf 11879694504) (lf 11677859886) (lf 11879694504) (lf 11879694504)) (node (lf 6510272597) (lf 1135043453861691504) (lf 6510272597) (lf 6510272597)) (node (lf 2056437) (lf 127552744914956) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615890572) (lf 1144021517937393688) (lf 140752387571806) (lf 8117414157133615890572)) (node (lf 94902964506261946789871642) (lf 9298023787849274884120) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 69825498701855) (lf 12013797408) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 84672327663636) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074084997) (lf 141304359002305) (lf 129752707727386) (lf 11074084997)) (node (lf 810740302977712260) (lf 963875882702389312) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115691323553) (lf 810740299420041256) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 7674512142180183867400) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 96768029491236) (lf 7748434236364146507923)) (node (lf 7315218445) (lf 86871619387416) (lf 7315218445) (lf 7315218445)) (node (lf 5436465223) (lf 9371900858127027437632) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413930598604) (lf 8559982881516640485388) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 8043618172539877081226) (lf 10470121500) (lf 122057602613296) (lf 8043618172539877081226)) (node (lf 103916265447573) (lf 123158187999296) (lf 103916265447573) (lf 103916265447573)) (node (lf 794649) (lf 806225706555179020) (lf 794649) (lf 794649)) (node (lf 8389599349) (lf 8707908114877520871436) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326807) (lf 107212853608476) (lf 8781650092559614853200) (lf 122606352326807)) (node (lf 68723839311931) (lf 7895918118056491204636) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621479582) (lf 417834) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224768221) (lf 9932455956) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 6493992592248802672672) (lf 11208351879)) (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 8486529186987256873000) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274597) (lf 846751500763217928) (lf 7047274597) (lf 7047274597))) (node (node (lf 99516339626117) (lf 3342673) (lf 140748495257636) (lf 99516339626117)) (node (lf 61026049810447) (lf 105563585773596) (lf 61026049810447) (lf 61026049810447)) (node (lf 15034097868) (lf 9371954912317672259668) (lf 15034097868) (lf 15034097868)) (node (lf 110621361578709332567638062) (lf 6493992581253686394892) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51129505521677) (lf 14227767363) (lf 108864268189756) (lf 51129505521677)) (node (lf 1515671) (lf 125359358771296) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1112518859728715788) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 8191093037137563779086) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 1008893184392585246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 783712104586002460) (lf 8389107741) (lf 8389107741)) (node (lf 6510321697) (lf 12617932860) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345131196) (lf 127553281785876) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548883) (lf 9445881521099733975230) (lf 8117288053041151606810) (lf 548883)) (node (lf 123708011454623) (lf 95666840666158) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 9371954881531346681884) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 15838666860) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 3162395) (lf 8191201133424225517600) (lf 1155211)) (node (lf 101716168319113) (lf 123152819290179) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047012361) (lf 1144009971320356910) (lf 7047012361) (lf 7047012361)) (node (lf 136904835915945) (lf 8191291192222633558024) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214797333) (lf 3309935) (lf 13959299114) (lf 2214797333)) (node (lf 4362477615) (lf 95668786282536) (lf 4362477615) (lf 4362477615)) (node (lf 134155184283796) (lf 1144037459111051360) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129722695729) (lf 8117360102938608271372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 103914654638221) (lf 878287699444989976) (lf 127557308317776) (lf 103914654638221)) (node (lf 12416622761) (lf 7822122132363240767512) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218701) (lf 999897533499818004) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315186360) (lf 120955809267726) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597587) (lf 70926889590849) (lf 8191147086930162090010) (lf 1597587)) (node (lf 1017911383462019235) (lf 954865384912748602) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 954849989938020382) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 1112516666074136668) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 86871016292486) (lf 3359023) (lf 8707854082677108604960) (lf 86871016292486)) (node (lf 7181131819) (lf 136348770959472) (lf 7181131819) (lf 7181131819)) (node (lf 1925315) (lf 1035930176393625658) (lf 1925315) (lf 1925315)) (node (lf 16846266603) (lf 8781316788803793485836) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 3441021) (lf 1071977664975962154) (lf 1269787)) (node (lf 434227) (lf 105565196386356) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 806221308240166920) (lf 8120967255) (lf 8120967255)) (node (lf 2056439) (lf 8117459182130410602508) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 837755301926486044) (lf 130857722298476) (lf 52229017165851)) (node (lf 138001528627387) (lf 9150539907251877609496) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664121374) (lf 1112516662047604768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 9445426601454356086804) (lf 2072701) (lf 2072701)))) (node (node (node (lf 738671712145571973) (lf 141304224751841) (lf 8191291202118238208026) (lf 738671712145571973)) (node (lf 1026919682161262724) (lf 1008913531800387648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557171361) (lf 864783494948585512) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 6493947543058389352456) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801155093) (lf 3547567) (lf 8707655926492527198244) (lf 46732801155093)) (node (lf 4094042125) (lf 105563317338136) (lf 4094042125) (lf 4094042125)) (node (lf 6375989319) (lf 1116998268758130752) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413930598604) (lf 6051252709085342334988) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 33537319477275) (lf 13087522846) (lf 140749300564016) (lf 33537319477275)) (node (lf 134702859460773) (lf 139650862661696) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 98415686270988) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 81373390077966) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 1134992877333479452) (lf 9445777921807710224476) (lf 87421577519247)) (node (lf 4094124061) (lf 6862945485923151052828) (lf 4094124061) (lf 4094124061)) (node (lf 6510338141) (lf 114361222430762) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 6936768486617095995412) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 792721498568998944) (lf 7305658333200028598407)) (node (lf 1384489) (lf 116561319690324) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 9150620980841263448104) (lf 680003) (lf 680003)) (node (lf 62129454243881) (lf 96766150443016) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230220957885309074) (lf 3244381) (lf 8707800041680603316260) (lf 7822230220957885309074)) (node (lf 91277957943850287122169894) (lf 10469900316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 7674584201973245181964) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384569877) (lf 15033524320) (lf 127555966140476) (lf 51131384569877)) (node (lf 1466519) (lf 139653010145376) (lf 1466519) (lf 1466519)) (node (lf 68725987057755) (lf 12013649934) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040503) (lf 891790796242894862) (lf 1040503) (lf 1040503))) (node (node (lf 35736342749209) (lf 1116979578335592478) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665309) (lf 9297969746852769595420) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838161) (lf 1112516663926652988) (lf 8657838161) (lf 8657838161)) (node (lf 9445872510601273245884) (lf 8117459186528457113620) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1138821) (lf 70927023841401) (lf 738675004102967322) (lf 1138821)) (node (lf 123708011454617) (lf 1144009972192886830) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341883) (lf 1116978477548830748) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 17181335680) (lf 6913040483) (lf 6913040483))) (node (node (lf 1206980094170578948) (lf 3326235) (lf 114359947362336) (lf 1206980094170578948)) (node (lf 128105521225897) (lf 1135030264486920288) (lf 128105521225897) (lf 128105521225897)) (node (lf 860169) (lf 9297996781644673400884) (lf 860169) (lf 860169)) (node (lf 128108541542568) (lf 6051171644292049518604) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 84122774184073) (lf 3539315) (lf 15838576682) (lf 84122774184073)) (node (lf 62126769446959) (lf 11275206696) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976631447) (lf 1117018059967430756) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926084153425) (lf 7305757406889440149516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121506572181645) (lf 954846689523949592) (lf 122060555403356) (lf 121506572181645)) (node (lf 12953526425) (lf 9297861658262689251352) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 16577151002) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523833403) (lf 130851414065166) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 872488965) (lf 70926621089889) (lf 8560136011600552755226) (lf 872488965)) (node (lf 55528894308389) (lf 107214866874426) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567457) (lf 8412724190796216795166) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611234) (lf 1112519965414375528) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1543675923) (lf 3522869) (lf 846766893926006820) (lf 1543675923)) (node (lf 4094042155) (lf 139651063988336) (lf 4094042155) (lf 4094042155)) (node (lf 1053962173263921290) (lf 1135009369001164858) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 68727060930667) (lf 693631311247785996) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 85232590957989897477251082) (lf 3383707) (lf 1071986461069115434) (lf 85232590957989897477251082)) (node (lf 1532083) (lf 105565599039546) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 12013600776) (lf 8120885273) (lf 8120885273)) (node (lf 2056419) (lf 8191345237617185357836) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 954848888547205148) (lf 8191291226307494019142) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 9150548914451132366872) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 98417296883748) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 87970862596116) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1543626759) (lf 1157564759124410592) (lf 8560280126788628873242) (lf 1543626759)) (node (lf 6912548903) (lf 107215269527616) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 954855487496159272) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266394310) (lf 6936696422425988169736) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 83418980840616371656237074) (lf 3195211) (lf 8781496945983028166692) (lf 83418980840616371656237074)) (node (lf 7315365925) (lf 10201464856) (lf 7315365925) (lf 7315365925)) (node (lf 6375989263) (lf 9372081002112122585152) (lf 6375989263) (lf 6375989263)) (node (lf 62129856929839) (lf 87970325725196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 51129237069845) (lf 13087653934) (lf 8781587024572645507120) (lf 51129237069845)) (node (lf 9002857885867424759972) (lf 126458065109076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 846775145632071692) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 84671925010446) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592731) (lf 783713205909569566) (lf 9445795942803289505896) (lf 122608365592731)) (node (lf 35738221977629) (lf 8486258964412544385052) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338129) (lf 135804584968234) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653533) (lf 8560081965106489327636) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 92919001325703) (lf 3326221) (lf 1044923081459843104) (lf 92919001325703)) (node (lf 89464347826477860678582308) (lf 1135023667417153620) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1859779) (lf 9298275998224501112872) (lf 1859779) (lf 1859779)) (node (lf 66528037642341) (lf 8117414143935113560072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893331) (lf 3211615) (lf 11811553322) (lf 10268893331)) (node (lf 131404458762415) (lf 92369580261406) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 1144030862041284692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139654017630382) (lf 792710503452721164) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 88521223397517) (lf 15302418532) (lf 8117459208518689669180) (lf 88521223397517)) (node (lf 1368215) (lf 138553766936676) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 990890333842407438) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 1062927584633110542) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293661) (lf 1144021518340046878) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 9150422815860589019164) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 16577511494) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634616894) (lf 8560280123490093989908) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 155653) (lf 141304358887615) (lf 8781713109969049321492) (lf 155653)) (node (lf 10625756967207516225560) (lf 1008913530189774888) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401697948) (lf 9150539909450900865052) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490593) (lf 14899634270) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 756688309476966532) (lf 3293455) (lf 7674638256163890004000) (lf 756688309476966532)) (node (lf 128104447402149) (lf 117660831318102) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661100425350) (lf 9298023799943902789678) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258153) (lf 127552476479496) (lf 7047258153) (lf 7047258153))) (node (node (lf 14429642899) (lf 3391845) (lf 1071953475719790634) (lf 14429642899)) (node (lf 1071961176731410598) (lf 116558836432926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785941) (lf 9150593984532266614870) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202601) (lf 1044912086343565324) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 121506572230805) (lf 16644137080) (lf 122059079008326) (lf 121506572230805)) (node (lf 3825639465) (lf 17046683760) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 806234503185203220) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141303956283625) (lf 7674638246268285353998) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1204359) (lf 70927023808609) (lf 846761396367867930) (lf 1204359)) (node (lf 1008911880453079192) (lf 1026927929504596020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 9372080982320913285148) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 1112516664597741638) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095354028164) (lf 3178785) (lf 130852622024736) (lf 918820095354028164)) (node (lf 8560081976655523119240) (lf 125357412712548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 876635) (lf 8265096210403906191418) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 6493920523659648335884) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715631349897) (lf 3449251) (lf 1071965570347876394) (lf 101715631349897)) (node (lf 106114751783081) (lf 105564793733166) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 1144040757645934694) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007733) (lf 114358605185036) (lf 1007733) (lf 1007733))) (node (node (lf 8117414157133615939732) (lf 1116999920173121560) (lf 127558247841886) (lf 8117414157133615939732)) (node (lf 9150449853405299277976) (lf 7822284261949826400280) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 1112516661644951578) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 5903651739295679725588) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483200005) (lf 116061638510497148122693696) (lf 120956614574106) (lf 2483200005)) (node (lf 125906229469349) (lf 1144021520219095098) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421873) (lf 7822203205952626606120) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008067021611172) (lf 78074452492296) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10403111059) (lf 3440955) (lf 1062939679261016100) (lf 10403111059)) (node (lf 7315218469) (lf 1144052853146370172) (lf 7315218469) (lf 7315218469)) (node (lf 14832738445) (lf 954868681635692608) (lf 14832738445) (lf 14832738445)) (node (lf 8389501029) (lf 7674539165976971395084) (lf 8389501029) (lf 8389501029))) (node (node (lf 8043492070650799079562) (lf 3309953) (lf 108863462883376) (lf 8043492070650799079562)) (node (lf 93091568025198314593337380) (lf 138550948364346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 696345) (lf 1062947927477813256) (lf 696345) (lf 696345)) (node (lf 1728691) (lf 8707863078881247084556) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282395) (lf 1026927927893983260) (lf 8781641085360360095824) (lf 105014166282395)) (node (lf 35738222026805) (lf 1116976278525575192) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 891811143516471332) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672121417788) (lf 8781370836397368541204) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 8781713113267584204826) (lf 11208302727)) (node (lf 15503532199) (lf 1144019867797536832) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 9150548923247225389096) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 3244369) (lf 127554355527716) (lf 117108525703317)) (node (lf 61026184060971) (lf 95667980976156) (lf 61026184060971) (lf 61026184060971)) (node (lf 15034097868) (lf 1008922872280514644) (lf 15034097868) (lf 15034097868)) (node (lf 69826438291503) (lf 8707583855704349605900) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 33537319477269) (lf 12886040640) (lf 8707863098672456384560) (lf 33537319477269)) (node (lf 1515699) (lf 123159664394326) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 999897532962947084) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 738668407033200654) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 864777999202385950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074909) (lf 6862972507520915324956) (lf 4094074909) (lf 4094074909)) (node (lf 70925010329633) (lf 1112510066051481648) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664395965) (lf 114359142055956) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286727) (lf 140203773386943) (lf 6936696432321592819738) (lf 286727)) (node (lf 123705863954589) (lf 1116985075893731368) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 1008892085954936860) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 15570231400) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 122891) (lf 3227925) (lf 8781442900588476366880) (lf 122891)) (node (lf 101716705222821) (lf 1135024766928781398) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436399625) (lf 1008901981559586862) (lf 5436399625) (lf 5436399625)) (node (lf 8121032745) (lf 7674737322161552801800) (lf 8121032745) (lf 8121032745))) (node (node (lf 7895918115861830975622) (lf 3162479) (lf 1062952873400696874) (lf 7895918115861830975622)) (node (lf 1071961176664227982) (lf 136350046027806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 9372081014206750490710) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856716849) (lf 6936768482219049484300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223348365) (lf 17046790270) (lf 140750776959046) (lf 88521223348365)) (node (lf 8120705081) (lf 6420169582758764707864) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 12013699092) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445854497302812360888) (lf 103363622961166) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335435) (lf 70927023611969) (lf 6936768489915630878746) (lf 1335435)) (node (lf 11208532131) (lf 1144021519816441908) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132963) (lf 1153057308252569680) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 9961593105863866925062) (lf 3375401) (lf 9445669802431304302624) (lf 9961593105863866925062)) (node (lf 3959808043) (lf 126456924340326) (lf 3959808043) (lf 3959808043)) (node (lf 1925325) (lf 9150539925943575281722) (lf 1925325) (lf 1925325)) (node (lf 7449960491) (lf 7674512144379207122956) (lf 7449960491) (lf 7449960491))) (node (node (lf 828746454143238280) (lf 3375485) (lf 1062963868517138474) (lf 828746454143238280)) (node (lf 12886352046) (lf 136351119769646) (lf 12886352046) (lf 12886352046)) (node (lf 712789) (lf 1144050653250650224) (lf 712789) (lf 712789)) (node (lf 2007267) (lf 129751768203276) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 711654512359882780) (lf 129757942218856) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 7896161310237346398232) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418591) (lf 10738393120) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 7305604288900155785236) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 141304358969569) (lf 130852219371546) (lf 10000375941)) (node (lf 1026919682362613922) (lf 963877535526600768) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197744817) (lf 7822257249148155150376) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 8707529810309797806088) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1220629) (lf 3408193) (lf 7305703376888051138596) (lf 1220629)) (node (lf 4094042149) (lf 92369177608216) (lf 4094042149) (lf 4094042149)) (node (lf 6376005711) (lf 1008911877164236864) (lf 6376005711) (lf 6376005711)) (node (lf 138554371817700) (lf 8707556834106585333772) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1286173) (lf 13087506460) (lf 127555160834096) (lf 1286173)) (node (lf 101716973625493) (lf 12885819456) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967193) (lf 806229005090111500) (lf 8120967193) (lf 8120967193)) (node (lf 8121131109) (lf 9445777877827245113356) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 1116978478823964700) (lf 9445732879214366670928) (lf 105014166282383)) (node (lf 4094124085) (lf 8264852999531353325596) (lf 4094124085) (lf 4094124085)) (node (lf 1144037465621446814) (lf 1466410) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768189) (lf 936830091722571796) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 90170691190816) (lf 13355835527)) (node (lf 15503581351) (lf 1026937276360065108) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 1026913081534218280) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498665) (lf 9127149576) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 3227993) (lf 8707755005684329529380) (lf 117110136348821)) (node (lf 61026049777679) (lf 116558702215196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1835217) (lf 1026937270790029396) (lf 1835217) (lf 1835217)) (node (lf 110621361578709332299202606) (lf 6936714439023520940044) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 51131384602653) (lf 14228676692) (lf 114361826410556) (lf 51131384602653)) (node (lf 2023609) (lf 15033303136) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 1071955127001006092) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 792711602964348942) (lf 16443416757) (lf 16443416757))) (node (node (lf 1318945) (lf 86870747643934) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 9297942725255005323292) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 16577429564) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 129752305074196) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 548899) (lf 9445881518900173848766) (lf 8191075029336124031002) (lf 548899)) (node (lf 106113677893785) (lf 95665028358190) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 9150611967044938924060) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397716005126304) (lf 16577822828) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1171595) (lf 3195163) (lf 8560136014899087638560) (lf 1171595)) (node (lf 128105521160357) (lf 123158389456992) (lf 128105521160357) (lf 128105521160357)) (node (lf 860241) (lf 9298276001523035996206) (lf 860241) (lf 860241)) (node (lf 136904835899561) (lf 8781650052977196253192) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1677893641) (lf 3441009) (lf 14764703786) (lf 1677893641)) (node (lf 7583703087) (lf 102265856147496) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 70926084186193) (lf 8191147079233580695564) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506840682637) (lf 711652313336627224) (lf 129756331606096) (lf 121506840682637)) (node (lf 12416622745) (lf 7895909108658213191704) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 135800021139482) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 122055320911886) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597603) (lf 70926889525345) (lf 103364428267546) (lf 1597603)) (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 35738222010401) (lf 9150539910550412492830) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307766132901) (lf 1071977669606621276) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95667109314694) (lf 3375413) (lf 9445723845626832846880) (lf 95667109314694)) (node (lf 58827831861283) (lf 136352529055856) (lf 58827831861283) (lf 58827831861283)) (node (lf 1925339) (lf 9150620990736868098106) (lf 1925339) (lf 1925339)) (node (lf 16040943843) (lf 9445399575458545303564) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437673631771) (lf 3473789) (lf 1071978764487606314) (lf 32437673631771)) (node (lf 483379) (lf 123157382692916) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 806225706286743560) (lf 6510272537) (lf 6510272537)) (node (lf 2023651) (lf 8707754992490189996044) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 864776899690758172) (lf 140753327095916) (lf 18144022421519)) (node (lf 138001394393243) (lf 9298113859841822457880) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424395685918) (lf 1062947929088426016) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727732019293) (lf 6051252713483388846100) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1105927) (lf 141304224751809) (lf 8707800036183045177370) (lf 1105927)) (node (lf 1026919682362613892) (lf 1026927930309902400) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 141300197728441) (lf 7896161319033439420456) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608413863) (lf 84671522357256) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801187861) (lf 3162439) (lf 103365099356196) (lf 46732801187861)) (node (lf 7315365937) (lf 116558433779736) (lf 7315365937) (lf 7315365937)) (node (lf 7449731143) (lf 1144019866925006912) (lf 7449731143) (lf 7449731143)) (node (lf 138554371768524) (lf 720652909012058124) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 51129505521691) (lf 13087604776) (lf 8117504237917893689392) (lf 51129505521691)) (node (lf 134702859460757) (lf 117661971955796) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376104027) (lf 135799081615372) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 5903651735997144842254) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218076311) (lf 1135014318951071772) (lf 8781713149551467921500) (lf 122606218076311)) (node (lf 8389107771) (lf 7084306414808068325404) (lf 8389107771) (lf 8389107771)) (node (lf 53332690051153) (lf 114357195898922) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 96766955749396) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3195149) (lf 10737762336) (lf 1122313)) (node (lf 26940786647049) (lf 1117009265149542484) (lf 26940786647049) (lf 26940786647049)) (node (lf 811075) (lf 1116985074618597416) (lf 811075) (lf 811075)) (node (lf 8121032807) (lf 7674638242969750470664) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 8707854084876131860516) (lf 7822230218758660702340)) (node (lf 97318524477583) (lf 136349911810076) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 9298194957620464107604) (lf 14698602707) (lf 14698602707)) (node (lf 139654017663206) (lf 8117306059743079727116) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 51131384569869) (lf 15033172035) (lf 129754989428796) (lf 51131384569869)) (node (lf 1564839) (lf 126459138850916) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 9530433550) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 936826793187688462) (lf 974951) (lf 974951))) (node (node (lf 53328528793625) (lf 1116999920575774750) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021045) (lf 7822257242551085383708) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 13288128563) (lf 6510223393) (lf 6510223393)) (node (lf 2089087) (lf 8117504222524730900500) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 70927023841393) (lf 6493992588950267789338) (lf 1204357)) (node (lf 864779649745649816) (lf 1144021519413788718) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341871) (lf 1134992876326748188) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 17181892736) (lf 15504023779) (lf 15504023779))) (node (node (lf 85771370446980) (lf 3375389) (lf 120957017227296) (lf 85771370446980)) (node (lf 128104984289417) (lf 1144037459983581280) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 8265006135112823734324) (lf 745551) (lf 745551)) (node (lf 1117020816129425576) (lf 6493893502061884063756) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88520954929289) (lf 3252619) (lf 15972810794) (lf 88520954929289)) (node (lf 4362477609) (lf 136350717116456) (lf 4362477609) (lf 4362477609)) (node (lf 118211661586583) (lf 1135032458745348196) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084153393) (lf 8117414146134136815628) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 121508719730837) (lf 963877532842246168) (lf 127558113624156) (lf 121508719730837)) (node (lf 16711688377) (lf 7822176175558769311768) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 891811142845382682) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8255266875) (lf 140747018862606) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1409359877) (lf 70926621089857) (lf 8707709964190497603610) (lf 1409359877)) (node (lf 6778429477) (lf 1116994971498381370) (lf 6778429477) (lf 6778429477)) (node (lf 70922862469153) (lf 9298194927933650157598) (lf 70922862469153) (lf 70922862469153)) (node (lf 9003074085041039229092) (lf 1153057309863182440) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812111379) (lf 3359031) (lf 11006197796) (lf 1812111379)) (node (lf 3288686605) (lf 1135043454868357240) (lf 3288686605) (lf 3288686605)) (node (lf 14832771277) (lf 1144016568390123578) (lf 14832771277) (lf 14832771277)) (node (lf 7584194667) (lf 6493947545257412608012) (lf 7584194667) (lf 7584194667))) (node (node (lf 85232590957988797898440714) (lf 3408255) (lf 103365904662576) (lf 85232590957988797898440714)) (node (lf 1466531) (lf 116560715481146) (lf 1466531) (lf 1466531)) (node (lf 794709) (lf 16577003528) (lf 794709) (lf 794709)) (node (lf 2056403) (lf 8560280119092047478796) (lf 2056403) (lf 2056403))) (node (node (lf 52228882882575) (lf 954870333855924252) (lf 9445777909713082318918) (lf 52228882882575)) (node (lf 9224227824150620029082) (lf 1008889886931681304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 792723702357032996) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 7305631310497920057364) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617368583) (lf 1157564759124410560) (lf 8707854079378573721626) (lf 2617368583)) (node (lf 6912598055) (lf 1116998270033264704) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 9150539916047970631720) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 87970057289736) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371656237060) (lf 3260747) (lf 108862657576996) (lf 83418980840616371656237060)) (node (lf 7315169293) (lf 138548666662936) (lf 7315169293) (lf 7315169293)) (node (lf 7449731087) (lf 8265105231896812109908) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574823) (lf 7674566187574735667212) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537051025421) (lf 12080734260) (lf 8191345257408394657840) (lf 33537051025421)) (node (lf 9002857885867424759956) (lf 14227996756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967087323) (lf 12013633548) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 720654008523685902) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 810734803673841694) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 756690506821730332) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838175) (lf 129754385449002) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 103364025614356) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 92919001325701) (lf 3162383) (lf 1062937480237760544) (lf 92919001325701)) (node (lf 89464347826477860678582280) (lf 1144030866671910996) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 9372062974519473537064) (lf 1630279) (lf 1630279)) (node (lf 7584161893) (lf 108860778528776) (lf 7584161893) (lf 7584161893))) (node (node (lf 10671562903) (lf 3277151) (lf 891809487940616234) (lf 10671562903)) (node (lf 131403519221903) (lf 95668115193886) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 846753699786473484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103914654638235) (lf 15436636262) (lf 8560280145480326545468) (lf 103914654638235)) (node (lf 2023591) (lf 15435956326) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861204) (lf 999897533097164814) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 1152999578522697742) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293657) (lf 783718703467708456) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 9297996768450533867548) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 13960110160) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457101795695841518534718) (lf 8707854076080038838292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 6051252716781923729434) (lf 286725)) (node (lf 10625756967207516209176) (lf 1035935127954047016) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1135012671898730652) (lf 9298113862040845713436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345474257) (lf 16577708126) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92369178402950) (lf 3326223) (lf 8117360113933724549152) (lf 92369178402950)) (node (lf 97318121824393) (lf 1117010364661170262) (lf 97318121824393) (lf 97318121824393)) (node (lf 126457193447558) (lf 9371810776238875213870) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098345) (lf 129751499767816) (lf 8121098345) (lf 8121098345))) (node (node (lf 10671546503) (lf 3457381) (lf 12616957994) (lf 10671546503)) (node (lf 1071953480082833550) (lf 117658348077086) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206549) (lf 9371954913417183887446) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 1062926485121482764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386186381) (lf 16644595832) (lf 127556637229126) (lf 103914386186381)) (node (lf 8120639541) (lf 138555109113976) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 98416223141908) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 8117360104038119899150) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335431) (lf 70927023808577) (lf 10335109146) (lf 1335431)) (node (lf 1008911880453062808) (lf 107214464221236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325103) (lf 7822176178857304195102) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 999913478498795600) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3211553) (lf 140748226822176) (lf 1171471)) (node (lf 8560118005452542083208) (lf 1117018065000661092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328519692063621130) (lf 8412670162993851039802) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8255283307) (lf 6936642381429482881036) (lf 8255283307) (lf 8255283307))) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 990906273405468714) (lf 6789122479188201341064)) (node (lf 105564995961000) (lf 116559910174766) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553853078) (lf 9298276032309361573990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395718072385586) (lf 120955675049996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8117414157133615939724) (lf 1134990677303123992) (lf 129757271130206) (lf 8117414157133615939724)) (node (lf 1531963) (lf 864774698855563288) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1112485875721568288) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 6493947549655459119124) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9463472261) (lf 141304359002361) (lf 122056126218266) (lf 9463472261)) (node (lf 125905424130181) (lf 954868683447631936) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691421857) (lf 9297942731852075089960) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3522875) (lf 1071946878649974820) (lf 14161207443)) (node (lf 4093992973) (lf 1144052856904466556) (lf 4093992973) (lf 4093992973)) (node (lf 15906480269) (lf 9150539929242110165056) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639781) (lf 8117261023746805940236) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8043618172539944263818) (lf 10201686040) (lf 114361021104176) (lf 8043618172539944263818)) (node (lf 93091568025198314593337364) (lf 139650460008506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120868889) (lf 1153019920025387016) (lf 8120868889) (lf 8120868889)) (node (lf 9224480056518695862450) (lf 8781650055176219508748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606352326811) (lf 85771236016156) (lf 9445723872015111913552) (lf 122606352326811)) (node (lf 4362575931) (lf 1143997876692451352) (lf 4362575931) (lf 4362575931)) (node (lf 1144037465621479638) (lf 1062947929356861476) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852675792886373586534460) (lf 738671705568083988) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 9445804907121590779930) (lf 13355786375)) (node (lf 11745419427) (lf 1144021520621748288) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545776) (lf 1008898683024703528) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129454243941) (lf 7305649318299359805448) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516071190661) (lf 3260753) (lf 129753378816036) (lf 99516071190661)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097868) (lf 9150593983432754987092) (lf 15034097868) (lf 15034097868)) (node (lf 110621361578709332567834702) (lf 8781370831999322030092) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51129505521685) (lf 13087801408) (lf 8781650074967428808752) (lf 51129505521685)) (node (lf 1564857) (lf 136353804124246) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 1044933529236733964) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 6936714440123032567822) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 954870333990141982) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107765) (lf 7084333436405832597532) (lf 8389107765) (lf 8389107765)) (node (lf 6510321745) (lf 1112518862144634928) (lf 6510321745) (lf 6510321745)) (node (lf 139104127525053) (lf 120956211920916) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548871) (lf 9445881521099734106334) (lf 87971265249306) (lf 548871)) (node (lf 106113677910169) (lf 1116999921246863400) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 9150593952646429409308) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564942032) (lf 16577790056) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 221195) (lf 3277077) (lf 103364830920736) (lf 221195)) (node (lf 97318121808009) (lf 1026943873429831776) (lf 97318121808009) (lf 97318121808009)) (node (lf 860231) (lf 1116988373153480750) (lf 860231) (lf 860231)) (node (lf 136904835916005) (lf 8117459179931387346952) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1253401) (lf 3260783) (lf 1071960072789655594) (lf 1253401)) (node (lf 1450033) (lf 138549069316126) (lf 1450033) (lf 1450033)) (node (lf 134154714497172) (lf 1117015860944175200) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084186217) (lf 96766418878476) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914654638229) (lf 17047249022) (lf 120960238452816) (lf 103914654638229)) (node (lf 8120639529) (lf 6641530511643681980440) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 16577101844) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284664) (lf 108861181181966) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597579) (lf 70926889590897) (lf 96767358402586) (lf 1597579)) (node (lf 15235063971) (lf 864793392365174842) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 7896161313535881281566) (lf 17114325167) (lf 17114325167)) (node (lf 128108474425509) (lf 999920075568562268) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9961593105864873598986) (lf 3457321) (lf 8191345248612301635616) (lf 9961593105864873598986)) (node (lf 7181033515) (lf 1117019164512288870) (lf 7181033515) (lf 7181033515)) (node (lf 1679499) (lf 9298113878533520130106) (lf 1679499) (lf 1679499)) (node (lf 16040960235) (lf 8117234002149041668108) (lf 16040960235) (lf 16040960235))) (node (node (lf 828750302635278472) (lf 3391869) (lf 1153035862406725674) (lf 828750302635278472)) (node (lf 105564995961000) (lf 138550143057966) (lf 105564995961000) (lf 105564995961000)) (node (lf 8120885333) (lf 1144052852273938544) (lf 8120885333) (lf 8120885333)) (node (lf 2007251) (lf 130851279847436) (lf 2007251) (lf 2007251))) (node (node (lf 18144022454287) (lf 756690508633669660) (lf 130857453863016) (lf 18144022454287)) (node (lf 94905178124558541550665754) (lf 8265096191712208519192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 1112497970349654048) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 7674539170375017906196) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074117765) (lf 141304358969537) (lf 140747824168986) (lf 11074117765)) (node (lf 1026913085091496068) (lf 1008911878976176192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744801) (lf 9150422822457658785832) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643271) (lf 8781316786604770230280) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 29139004497941) (lf 3440961) (lf 7674638258362913259556) (lf 29139004497941)) (node (lf 3288637453) (lf 95667712540696) (lf 3288637453) (lf 3288637453)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 130307833233612) (lf 8781343810401557757964) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 18143888236565) (lf 10604339230) (lf 129754184122416) (lf 18143888236565)) (node (lf 134702591025317) (lf 136352327729216) (lf 134702591025317) (lf 134702591025317)) (node (lf 991257) (lf 1112477078286237708) (lf 991257) (lf 991257)) (node (lf 8121131093) (lf 8781713105571002810380) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326799) (lf 1116978477548462108) (lf 8781650099156684619868) (lf 122606352326799)) (node (lf 33539064504349) (lf 9371657643955939688476) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 974890) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067180253) (lf 1044916484390076436) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 8117306070738196004896) (lf 13355901063)) (node (lf 15503515783) (lf 116555749425163) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 9150611973642008690728) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66528037642343) (lf 936823494652805128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 8117504231320823922724) (lf 6641530511650192507012)) (node (lf 61027123585039) (lf 123155772080156) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 90169349013516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537050976269) (lf 14362435670) (lf 120958896275516) (lf 33537050976269)) (node (lf 1564851) (lf 136354475212896) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 1153019920293822476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298276040562678857908) (lf 846754799298101262) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18144022470681) (lf 86868935335966) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187741) (lf 6862999529118679597084) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 990895284127760444) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513899808129212) (lf 130851816718356) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 8560009910810986151962) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 107214061568046) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341807) (lf 9150620974244193681436) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564843680) (lf 15973376110) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1269899) (lf 3244315) (lf 8707709967489032486944) (lf 1269899)) (node (lf 128104447385737) (lf 1117015862219309152) (lf 128104447385737) (lf 128104447385737)) (node (lf 663561) (lf 9372080992216517935150) (lf 663561) (lf 663561)) (node (lf 136355080093924) (lf 9445777875628221857800) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214797321) (lf 3457393) (lf 14898937898) (lf 2214797321)) (node (lf 35737416622121) (lf 105564391079976) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376054855) (lf 1035953266137808996) (lf 6376054855) (lf 6376054855)) (node (lf 70926084186161) (lf 8707655913298387664908) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719763613) (lf 864774700667502616) (lf 130855843250256) (lf 121508719763613)) (node (lf 16711622837) (lf 8264843990133075312664) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 1112485875318915098) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 127552879132686) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 70926889525313) (lf 7305757414586021543962) (lf 7158066364012550996100)) (node (lf 3557105701) (lf 1008913531397734458) (lf 3557105701) (lf 3557105701)) (node (lf 35738221944865) (lf 9298113863140357341214) (lf 35738221944865) (lf 35738221944865)) (node (lf 134705812644005) (lf 1062971569863491678) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 95668115988618) (lf 3391797) (lf 9445732852826087604256) (lf 95668115988618)) (node (lf 90068884532267569981440010) (lf 138551552344176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794187) (lf 9298194943326812946490) (lf 1794187) (lf 1794187)) (node (lf 16846282987) (lf 5903651734897633214476) (lf 16846282987) (lf 16846282987))) (node (node (lf 85231410240267290920763402) (lf 3539325) (lf 1062977062656868394) (lf 85231410240267290920763402)) (node (lf 417811) (lf 12080513076) (lf 417811) (lf 417811)) (node (lf 991319) (lf 98415417835528) (lf 991319) (lf 991319)) (node (lf 2023635) (lf 8117504218126684389388) (lf 2023635) (lf 2023635))) (node (node (lf 34636831121423) (lf 878307490923020316) (lf 140753461313646) (lf 34636831121423)) (node (lf 138001528610971) (lf 8265105198911463276568) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025195735) (lf 1112518861070893088) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 6493974571253223391252) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1006706695) (lf 141304224555201) (lf 9445669799132769419290) (lf 1006706695)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 8265096200508301541416) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 8191047997842755108872) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83417800140907063963435012) (lf 3260743) (lf 7305757420083579682852) (lf 83417800140907063963435012)) (node (lf 7315267597) (lf 117657945423896) (lf 7315267597) (lf 7315267597)) (node (lf 5302181903) (lf 9298276011418640646208) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 15944730714125) (lf 11678081070) (lf 8191291214212866113584) (lf 15944730714125)) (node (lf 134702322458773) (lf 123159530176596) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255152219) (lf 806241099718197260) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 6493947546356924235790) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014032031887) (lf 1144000076588236828) (lf 9445804943405474496604) (lf 105014032031887)) (node (lf 68723570860061) (lf 7822176177757792567324) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 120958292295722) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 7674638249566820237332) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2751668233) (lf 3244301) (lf 936836688792338464) (lf 2751668233)) (node (lf 57727112224777) (lf 1117009268907638868) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 1134999473396514856) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 8117360100739585015816) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 8781641061171104284708) (lf 7822230220957683957892)) (node (lf 131403519221927) (lf 138548935098396) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1117009263874408532) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 8707601870102859120652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 130854501072956) (lf 85837127663781805736280084)) (node (lf 1564823) (lf 15301738596) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 16577052686) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 990869989521440782) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293663) (lf 1134993976845107230) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 8264979100320919928860) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838113) (lf 13289021510) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 8191291198819703324692) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1335429) (lf 70927023841377) (lf 90170288537626) (lf 1335429)) (node (lf 1008894837821505688) (lf 878304193998700596) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575611) (lf 1144000075715706908) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 936857586157355078) (lf 15369789603) (lf 15369789603))) (node (node (lf 918820095354028164) (lf 3490077) (lf 122056528871456) (lf 918820095354028164)) (node (lf 128105521160329) (lf 1144037459110920259) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 9298113875234985246772) (lf 876623) (lf 876623)) (node (lf 136355080093864) (lf 78074720927756) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 88520954912905) (lf 3375481) (lf 17180917802) (lf 88520954912905)) (node (lf 7583703081) (lf 138549740404776) (lf 7583703081) (lf 7583703081)) (node (lf 122609976533143) (lf 9372063007504822370404) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129454063665) (lf 8560136003903971360780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121508719730829) (lf 1008889888743620632) (lf 129757136912476) (lf 121508719730829)) (node (lf 12416524441) (lf 7084333434206809341976) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811278492) (lf 936847139119169562) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114833147) (lf 8191246159524894654478) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483101701) (lf 70926620958785) (lf 8781496940485470027802) (lf 2483101701)) (node (lf 99517145063587) (lf 1116999922454822970) (lf 99517145063587) (lf 99517145063587)) (node (lf 96716463925156082222497824) (lf 1116979577060458526) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1062977070778040484) (lf 6493884492663606050824) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10134659219) (lf 3424567) (lf 891802890870800420) (lf 10134659219)) (node (lf 7315267627) (lf 1135043458626453624) (lf 7315267627) (lf 7315267627)) (node (lf 15906513101) (lf 9298276008120105762874) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930661) (lf 6936669403027247153164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 102815008792731) (lf 3441023) (lf 8117414165925346115632) (lf 102815008792731)) (node (lf 1466515) (lf 123157785346106) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 990890333439754248) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 8707854071681992327180) (lf 2056371) (lf 2056371))) (node (node (lf 86441664369572614550798358) (lf 1008892087766876188) (lf 9445804931310846591046) (lf 86441664369572614550798358)) (node (lf 1126003273486450842) (lf 9150593950447406153752) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862815) (lf 846775147242684452) (lf 140202833862815) (lf 140202833862815)) (node (lf 68726792364093) (lf 8117288049742616723476) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4764852231) (lf 1157564759124213952) (lf 8781641055673546145818) (lf 4764852231)) (node (lf 11342766243) (lf 1116999922857476160) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695665) (lf 9298113868637915480104) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 8560009900915381501960) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516071190675) (lf 3342667) (lf 114360215797796) (lf 99516071190675)) (node (lf 7315365901) (lf 139648178307096) (lf 7315365901) (lf 7315365901)) (node (lf 1712209) (lf 963886876006727764) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 8117288045344570212364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129237069837) (lf 13087703092) (lf 8560280138883256778800) (lf 51129237069837)) (node (lf 9002839869819446395028) (lf 136353669906516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853203) (lf 16577036300) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 6493974567954688507918) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 878300893987373086) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575901) (lf 9150341751067296202780) (lf 4362575901) (lf 4362575901)) (node (lf 6510338081) (lf 1112492473865175088) (lf 6510338081) (lf 6510338081)) (node (lf 141304224522429) (lf 8117414150532183326740) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 756688309476966532) (lf 3211535) (lf 6936768493214165762080) (lf 756688309476966532)) (node (lf 89464347826477860678565896) (lf 1008923977362178134) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 98531217821735768159698950) (lf 9372080988917983051816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 114358336749576) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10268893319) (lf 3318163) (lf 936845484885409834) (lf 10268893319)) (node (lf 131403384938639) (lf 98966650126366) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820755) (lf 9372062998708729348180) (lf 6241820755) (lf 6241820755)) (node (lf 70926084202605) (lf 9395585036) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 121506840682651) (lf 1138800) (lf 8781641074365243818044) (lf 121506840682651)) (node (lf 2023575) (lf 138553901154406) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669852) (lf 1112516660839645198) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 6936768483318561112078) (lf 2039929) (lf 2039929))) (node (node (lf 10625612834976808796184) (lf 878307491728326696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971869) (lf 7822284264148849655836) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212065) (lf 16577593424) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985967) (lf 8781641052375011262484) (lf 141304358985967) (lf 141304358985967)))))) (node (node (node (node (node (lf 548869) (lf 140204578824415) (lf 720660605593452570) (lf 548869)) (node (lf 88521357631641) (lf 92368305782824) (lf 88521357631641) (lf 88521357631641)) (node (lf 1135011022429913244) (lf 8265105201110486532124) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 123709890896033) (lf 15570108467) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 92369178402948) (lf 3178773) (lf 8191147090228696973344) (lf 92369178402948)) (node (lf 128104984289447) (lf 1117010368419266646) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 954858786031042606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 130851011411976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429708439) (lf 3539301) (lf 891816085010481194) (lf 14429708439)) (node (lf 1071961176731410574) (lf 123155906297886) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134155184283858) (lf 1117010363386036310) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084202577) (lf 1071933684510441484) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506572230797) (lf 16912572540) (lf 129755660517446) (lf 121506572230797)) (node (lf 4362543145) (lf 139654620758136) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 1112485874916261908) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956185273) (lf 8191147080333092323342) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597575) (lf 70927023743073) (lf 936833390257455130) (lf 1597575)) (node (lf 1335331) (lf 1116999922052169780) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 8264898036627138740254) (lf 12819325087) (lf 12819325087)) (node (lf 59930430971941) (lf 1044949474772582480) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9961448981879698046982) (lf 3277089) (lf 8117504229121800667168) (lf 9961448981879698046982)) (node (lf 8560118009301034123400) (lf 1135032463510175844) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679555) (lf 8486457139288823463994) (lf 1679555) (lf 1679555)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763))) (node (node (lf 720660063086346376) (lf 3187075) (lf 999913472794427434) (lf 720660063086346376)) (node (lf 105564995961000) (lf 123156980039726) (lf 105564995961000) (lf 105564995961000)) (node (lf 9076798001593970114710) (lf 9372081023002843512934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 122055186694156) (lf 2023669) (lf 2023669))) (node (node (lf 8117414155484147122316) (lf 1135014318682636312) (lf 130856782774366) (lf 8117414155484147122316)) (node (lf 33539064422427) (lf 9150449835259330035736) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690001951) (lf 10737836064) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 6936669407425293664276) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10000343173) (lf 141304359002337) (lf 127553684439066) (lf 10000343173)) (node (lf 125906229436549) (lf 954870336271843392) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 8264952085320225423400) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029942616135) (lf 81372987424776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 3350935) (lf 6936768495413189017636) (lf 14161240211)) (node (lf 7315365931) (lf 85772107743256) (lf 7315365931) (lf 7315365931)) (node (lf 1062970472298815628) (lf 9298113881832055013440) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127590605) (lf 8191048000041778364428) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8043618171440365453450) (lf 13087473688) (lf 120958090969136) (lf 8043618171440365453450)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 991329) (lf 806222408020246540) (lf 991329) (lf 991329)) (node (lf 2007157) (lf 9445732841830971326476) (lf 2007157) (lf 2007157))) (node (node (lf 88521357582479) (lf 85769423708188) (lf 8560289163674697580624) (lf 88521357582479)) (node (lf 35738222026781) (lf 6862900449926877265948) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008928926708973726) (lf 103366105989162) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768237) (lf 90169885884436) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 738678302637850656) (lf 10134610055)) (node (lf 15503515811) (lf 1008922871206674499) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545760) (lf 9150593959243499175976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755045) (lf 7674584199774221926408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136316053) (lf 3293521) (lf 130852890460196) (lf 117110136316053)) (node (lf 25841409253391) (lf 102265050841116) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712332) (lf 9298167936022699835476) (lf 1712332) (lf 1712332)) (node (lf 110620845065368920025317422) (lf 9445453618654073847820) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 33537319477261) (lf 14228217940) (lf 8781695110963702595632) (lf 33537319477261)) (node (lf 1515687) (lf 139652339056726) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 1112516660705427468) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 90169483231246) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 1008893187278503966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810909) (lf 7822203199355556839452) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 1112519961656279088) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131228) (lf 122055723565076) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286739) (lf 9445881521099734106302) (lf 7674566195271317061658) (lf 286739)) (node (lf 123705863954585) (lf 1035935128356700206) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 9298167905236374257692) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714698912) (lf 15839158380) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 352267) (lf 3326229) (lf 8117414157129253093408) (lf 352267)) (node (lf 128104984289445) (lf 123154631360608) (lf 128104984289445) (lf 128104984289445)) (node (lf 581641) (lf 1135002771931398190) (lf 581641) (lf 581641)) (node (lf 128108608659625) (lf 8117504215927661133832) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 18143619751945) (lf 3285391) (lf 13288128554) (lf 18143619751945)) (node (lf 3288719401) (lf 139648580960286) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364884) (lf 1135030259722092640) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695761) (lf 7305703363693911605260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506840682645) (lf 702645114081869848) (lf 122059750096976) (lf 121506840682645)) (node (lf 12953526453) (lf 7084252369413516525592) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 990890334245060628) (lf 123709890928797) (lf 123709890928797)) (node (lf 1121531563521933496) (lf 114358739402766) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335443) (lf 70926889590881) (lf 8117360110635189665818) (lf 1335443)) (node (lf 15235080355) (lf 878307492936286266) (lf 15235080355) (lf 15235080355)) (node (lf 17114325151) (lf 8265096195010743402526) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 1044956071842349148) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 81605370723245044522893318) (lf 3195179) (lf 8560280130087163756576) (lf 81605370723245044522893318)) (node (lf 3959775267) (lf 1144040762276560998) (lf 3959775267) (lf 3959775267)) (node (lf 1794243) (lf 9371900854828492554298) (lf 1794243) (lf 1794243)) (node (lf 15906726115) (lf 8559955859918876213260) (lf 15906726115) (lf 15906726115))) (node (node (lf 828750302635262088) (lf 3416479) (lf 1062970465587003434) (lf 828750302635262088)) (node (lf 12886352040) (lf 102266661453876) (lf 12886352040) (lf 12886352040)) (node (lf 5839167513) (lf 9372081032898448162936) (lf 5839167513) (lf 5839167513)) (node (lf 2007219) (lf 140746884644876) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121435) (lf 878300893853155356) (lf 140753058660456) (lf 34636831121435)) (node (lf 105016045559963) (lf 954846691403137048) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 1112511164489383968) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 8117261028144852451348) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11074183301) (lf 141304358772929) (lf 8117504225823265783834) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 1008911876090257472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 8265006128515753967656) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 6051225685288554807304) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190542357) (lf 3522881) (lf 8117360116132747804708) (lf 46731190542357)) (node (lf 7315267621) (lf 102264782405656) (lf 7315267621) (lf 7315267621)) (node (lf 5436465167) (lf 9371954901322555981888) (lf 5436465167) (lf 5436465167)) (node (lf 138554371817676) (lf 9445426597056309575692) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 18143888236557) (lf 10603749406) (lf 130853695766576) (lf 18143888236557)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900407449786155032) (lf 806234502648332300) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8121131061) (lf 9445804899425009385484) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365609119) (lf 1116999920441557020) (lf 9445732885811436437596) (lf 122608365609119)) (node (lf 68723570860085) (lf 6420223628153316507676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 2023466) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 1071938082556952596) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 8707601881097975398432) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 116555749425219) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1035920280788975656) (lf 581699) (lf 581699)) (node (lf 7584161895) (lf 990866690986557448) (lf 7584161895) (lf 7584161895))) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 8191291207615796346916) (lf 7822122132367603810436)) (node (lf 91276186993368266130636814) (lf 125354795368476) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14698586323) (lf 1035944470044786772) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485231) (lf 7305649320498383061004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237020685) (lf 14362894422) (lf 122058407919676) (lf 51129237020685)) (node (lf 1466535) (lf 138553498501216) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 1112477078420455438) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 9529802766) (lf 991351) (lf 991351))) (node (node (lf 35736342749213) (lf 107212987826206) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472891) (lf 7822230220953321111580) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 999902483382517820) (lf 70925010313249) (lf 70925010313249)) (node (lf 9335178535360133824700) (lf 140747421515796) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1106053) (lf 2105473) (lf 8707583863400931000346) (lf 1106053)) (node (lf 123708011454621) (lf 1116999921649516590) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341791) (lf 9298194926834138529820) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214430625952) (lf 16577839214) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1155085) (lf 3277083) (lf 108862389141536) (lf 1155085)) (node (lf 101716705222793) (lf 1117015865977405536) (lf 101716705222793) (lf 101716705222793)) (node (lf 7047094281) (lf 7084387492795500675124) (lf 7047094281) (lf 7047094281)) (node (lf 1117020816129425576) (lf 5903597691702104670220) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88520954929301) (lf 3482023) (lf 15570108458) (lf 88520954929301)) (node (lf 62125695688745) (lf 126455112319016) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 9150621013826612281444) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129722499121) (lf 103363488743436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914386137229) (lf 878307490654584856) (lf 140751448047696) (lf 103914386137229)) (node (lf 12953526441) (lf 9150287705672744402968) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 12013748250) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615675) (lf 129751902421006) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1089541) (lf 70926889394241) (lf 8117414153830718210074) (lf 1089541)) (node (lf 6778331173) (lf 1026927929907249210) (lf 6778331173) (lf 6778331173)) (node (lf 70922862567473) (lf 9371909846634584522782) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081079461) (lf 1153057309192093790) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 783713206178758790) (lf 3506485) (lf 792723697592254500) (lf 783713206178758790)) (node (lf 3288686629) (lf 139647305891952) (lf 3288686629) (lf 3288686629)) (node (lf 1925259) (lf 1116994970223247418) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 6051225687487578062860) (lf 1941613) (lf 1941613))) (node (node (lf 85232590831888008332066826) (lf 3359103) (lf 1153049056546455594) (lf 85232590831888008332066826)) (node (lf 1482931) (lf 138550545711156) (lf 1482931) (lf 1482931)) (node (lf 712729) (lf 846775145363636232) (lf 712729) (lf 712729)) (node (lf 2023603) (lf 8191291194421656813580) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 954848892238331932) (lf 8117504250012521594950) (lf 52229017165839)) (node (lf 855787295844221082) (lf 963853890657894424) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862875) (lf 1112519960582537248) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 6936696429023057936404) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764803079) (lf 141303956119745) (lf 8191345245313766752282) (lf 4764803079)) (node (lf 3154452519) (lf 105562445316160) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 8486457129393218813992) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143297191) (lf 720650709988802568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 8707709969688055742500) (lf 83418980732527781374738436)) (node (lf 4093943821) (lf 123155503644696) (lf 4093943821) (lf 4093943821)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 6936696424625011425292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 33537051025429) (lf 11677491246) (lf 8560226095687728234544) (lf 33537051025429)) (node (lf 6936804533563976614036) (lf 125358553464916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241869851) (lf 1112485874379390988) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 6936669404126758780942) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076303) (lf 1144021518205829148) (lf 8781713150650979549278) (lf 122606218076303)) (node (lf 4362575925) (lf 8264898035527627112476) (lf 4362575925) (lf 4362575925)) (node (lf 53332690051105) (lf 122057803939882) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719037) (lf 8117360107336654782484) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740061028098481635332) (lf 3260685) (lf 999887084515049504) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 1135023663659057236) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 1144006672785473576) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 103363220307976) (lf 7047274537) (lf 7047274537))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 846773490995822634) (lf 7822230220957885309060)) (node (lf 105015240155279) (lf 139648446742556) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1135023662652325972) (lf 14698569875) (lf 14698569875)) (node (lf 139654017663150) (lf 8781388846397831544844) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 88521223397525) (lf 15301959780) (lf 140750105870396) (lf 88521223397525)) (node (lf 2023615) (lf 136354743648356) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 936847138313863182) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 999877188910399502) (lf 2089207) (lf 2089207))) (node (node (lf 35736342732825) (lf 1144001176099864606) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 837755300114546716) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010214945) (lf 13288529990) (lf 70925010214945) (lf 70925010214945)) (node (lf 115457138711704186634747966) (lf 8191345242015231868948) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1597573) (lf 70927023841345) (lf 7674584209669826576410) (lf 1597573)) (node (lf 8265006124671624773784) (lf 878307492533633076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 990900781685899334) (lf 15772475619) (lf 15772475619))) (node (node (lf 112159649513604) (lf 3522845) (lf 127554087092256) (lf 112159649513604)) (node (lf 6789194545579406164104) (lf 1144037463741677664) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 647179) (lf 1135006070466281524) (lf 647179) (lf 647179)) (node (lf 136355080077480) (lf 5682263784414951669772) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 101715631349909) (lf 3408249) (lf 936857579513495594) (lf 101715631349909)) (node (lf 7583834161) (lf 139649252048936) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951430) (lf 1117019159479058534) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926083956785) (lf 8707709956493916209164) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6936696433977169445004) (lf 1008913529116033048) (lf 130856648556636) (lf 6936696433977169445004)) (node (lf 16711622825) (lf 7822203197156533583896) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 990890334647713818) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980599019) (lf 8191291195521168441358) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409392645) (lf 70926084087873) (lf 108861986488346) (lf 1409392645)) (node (lf 125905424130211) (lf 1135009370007896122) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288241712) (lf 1134993975838375966) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099005867797004452) (lf 76974940848136) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10403094675) (lf 3359035) (lf 936838887815594020) (lf 10403094675)) (node (lf 4093992997) (lf 1144050654123114616) (lf 4093992997) (lf 4093992997)) (node (lf 14027432077) (lf 9372062984415078187066) (lf 14027432077) (lf 14027432077)) (node (lf 7584194661) (lf 84671790792716) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776339) (lf 3539327) (lf 8191201142220318539824) (lf 102815008776339)) (node (lf 1482805) (lf 12483166266) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 999897532694511624) (lf 6510256153) (lf 6510256153)) (node (lf 1859795) (lf 8781641047976964751372) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 1008892084880957468) (lf 8191345275000580702288) (lf 88521357615255)) (node (lf 1126004372998078618) (lf 9298167903037351002136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 12013830180) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 8560009907512451268628) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9597689991) (lf 1157564758855778496) (lf 8781650062872800903194) (lf 9597689991)) (node (lf 11745435815) (lf 1135012668542779456) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695649) (lf 9371900844932887904296) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 8707583853505326350344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 3178833) (lf 120957285662756) (lf 99516339626131)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 9150548947436481200212) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 8191075021639542636556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51131384569883) (lf 12483387450) (lf 8707854091473201627184) (lf 51131384569883)) (node (lf 9002857884217955877012) (lf 138552693194836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846135515) (lf 891811141905858572) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 6936696425724523053070) (lf 16712114357) (lf 16712114357))) (node (node (lf 7010483411371519295630) (lf 837756401438113822) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389140541) (lf 9297915703657241051164) (lf 8389140541) (lf 8389140541)) (node (lf 70925010329681) (lf 12013928496) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527069) (lf 8560136008302017871892) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 83572078723204) (lf 3244303) (lf 96767761055776) (lf 83572078723204)) (node (lf 97318121824421) (lf 1026938375871692886) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023044231) (lf 9297996778346138517550) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032805) (lf 120955406614536) (lf 8121032805) (lf 8121032805))) (node (node (lf 14429659287) (lf 3342687) (lf 990888681219162154) (lf 14429659287)) (node (lf 131404458745999) (lf 102265185058846) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852499029) (lf 9372081013107238862932) (lf 7852499029) (lf 7852499029)) (node (lf 62129856946257) (lf 891789696731267084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86322065875085) (lf 917571) (lf 114362497499206) (lf 86322065875085)) (node (lf 9076653869361316282518) (lf 16643981424) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861148) (lf 806229005626982420) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034793) (lf 96766553096206) (lf 8658034793) (lf 8658034793))) (node (node (lf 10625756950164884652056) (lf 954855489308098600) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 864795044787683484) (lf 8265096193911231774748) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345490641) (lf 14765416540) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358985951) (lf 9445723839029763080212) (lf 141304358985951) (lf 141304358985951)))))))
set_option maxRecDepth 524288 in
private def p39361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c213812912be4bac3fc83330792252449d892f11820eb4976c14f02a63c42975c095012603ec0ef840b03c2168c4c592db0ee21e543fc88c925b324e449b4757a5ce10c40f58095012206ac20892d9102e4afc76f81a503420f0406580e101c6256c4b383810eae0d14974c8cb087d4b669739151103e3d540d5843103d6025404892bf1dbe262c0d085b901c64b644b652e7a5ce17ec8a8883512f94b9e9738f87929a3d5604a80931eaa40c40d68f869eab025404981b1036e3d52973c1eb012a024c95081e10bf6454440f898aa5cb1dd41cf878aa5c715640dc8136a5c30dd423552df842e11a296ec0bb026d4b6e04a809301f603840ef895b084e10844af91db12c54b662958966a5af1084235836903bd4b5609b92d3a3ea21c2968c54b12894b3e2768522a59b10ac18092cb86f2077a964c4ad09c54b1e47b892711bd4b1646788d112694b0e0f58095005a00ac00c802101264b040f085c3085e077c5da897103f62512960c94d03ea25c295fc94d03e2251295ec939117d4aee0fa899293cf07c40fd89e6a57310ac18052ab8b263b7e4a492ab12993a5e04a809301223b7c75a81b91d2d4ade0ae8fa8a56b0c444aa52b392c6260c412898aa563098c32e52af883e48c24eac9cb104227521acc761072e0cdc1fc824306b14a5e7dc8ea7029e3ea2949cfe71f5206e47a852738c561d127d1c775073e3e8a918c25f06460c0255fc7750d261e2a558c7751f452a565588abf104e2a52633c42108d52a3e21686f494af319c5478ab1107a295a633d27318ce20e45264c67907620f45474a9b9536319a55bd2971072208c55b48bb81ce1662450c361117622aa0dec1bd06c248c44504a9ba5262a6a94fc1711d8922e6214929e90d721ac45c434586620d12956c7770f3a2032955c1ef12c5276e06689daa5530cdc1fc838f0eca0d6a953c9e3107627aa952c9871062258a951d28d04f522b648b88aca543025404985bd03c14a7e04a83390f520efa94eced31e02054c75c4a9b94c620f454d529b919a24864918920a5331d843f55297951e208454d529583e6278a1afc33706bd4a4e411882514994a4604a928186724a02947c79d0fd14a364568917124922d619b838f06b5079645a891e83c307841ba81e4a517056475a528990e641de49488a49f4f3e9c0ae8fdca027404c1d39076a50f1d943f552858eca1e743f55059a0b23cec0a790aea507186c31c5281883a0eda93fc7750eb649ec1b3878aa4fb1dd43af83950f1549ee30d865c9197232c45ac92f1169408e3d488109f471d643c54915922e2452520c1691f45286604a89d513ee2864520813307a20aac81152798e7a0dfa93bc76906b949d63bb842d1022204c39e82f506fd49ce52d883f152949c6085837ea4df05740a78fbca3d30ce48f4526d86721ddc3d48744a4d70b248875269866e0d621aec33706b9499e8a687b5228d42de04890b724cb498c88082db1df1498e16082c31e29498655d8abf103e296a92fc2dd21ed497620a82ab24b71e5c1d5c333075547a63d491e8a16f0244774d0d11dd20b2485b43078f3a203a182c30506e60c1a92cc0ff0255495e115826e911b243c446525589da1432929c56102851fc60e181bf028e0ce41dc873106fd0d5e19b83568fdb1fc439487eca4a30ce43d183bca49f1dec07f84ed0a4131563ba875b1771282e19c83b694031dd492749ff9402282c29e89fe8c870d8445d88c88c7b1dd462a446d8ef2099c310865a825f18f43958642824f04bc1b4812688d311b41b28468a49f0e7c3ae878ea49b333c688883b1a25492e6688d29103e34aa924c7670c71491e4278423102149161ce82a6a48701348f75241831648fe048804b013948f61cc820d0259117622e844b06fd48ee04884c5009a027a91cc397054e48de1b98464a46b130c0258199013948ce1cd8790a463248c45e448588ea1212917c775073e1e42633cabf152a20ac52d4c638e1a3462154c2a906ea204a288c397073a088a284c5090e5a14425dec7290e76141a154c7770a421cec40642a385460d9c1544bb9873e1e3a5dac0fb01f2171c25a803497632ed45d88bb90a522ef2630c3a10f2131561d0878e98a7314c6318c670a52316a629cc5318c214b462a4c538a6214f46294bb597562ed42968bac975714c429e8baaa45b024c059522b84d6186c32d52298eb61e22913c1070b8610bc290873b1021489604980b10166020403f810708560e748f551ef812247ba911c38f08cd488643b88f3921e23ca90fc6ad0971487608e80eca437158c3a252198d5a1b32457c929115d485e17280aaa3e347c445752158ace12e2909c7590f1902ae04580aaa423009400e920f85360202906c08100fe482e1ce82a0a4130e6423548d3924e234a459c361116622ee49c88baa40f107c1855205851a0202901c10f03fd480602e80aaa3ff0a5404051fd897a139a8f6c42f0f3a47b28fdc87123f3249c43d51f782360dfa8fac927112147ce44991f1925221f28f7c4bf013d47b63bb85bd108e20428f5c77904c60dfa8f4c429077d0eee21487a90775479e11f8245006947961cc82130251478e3bb86f123c309ac330466b8cd6347c33e8c708cd719943358c728c53098c32d46198cca186431451df81fe14828eec299050e0dfa8edc381078610fa324c6190c91) (ReplayFast.packedGroup 6 0xd4c1df840290f702440f992fb12aa25b44c9814b03f2296c3ba878d0c06089408e92c9130e25c42bb8e75092a454a436c87b124e21b252dc09103e64bec4aa896d03f2296c8a8860310c1296e0fc8a8092db3b540ae908492ab264c0a581f903e612d4256859d0b3e14144aa85fd0bf616f46d2896c92ab12b425a814b0b3e264c282859d03f2025404981e10c12454452d81e906ee10bc4aa4a5ba2a207e41be878d1501264e97d814b03f207cc25a84ad0122024c52d8ed51aae3a6c75181591e2216742cf85fd0c123c4c8a881b915020254049875d0f1a0da41b2839503d20e844c94a81a54a260a4f8c9e313ea20c44f84a5ba5f605547e949db8bfa16724b6d15112ab1e3495948dd91ba129245fc095117e40b2465c879118e23a245fc1f3012222fc76a815b20f922fe25684b50296024445f859f0b3a276c0fc80190052024c2fe860922a2232c7be8ddd227e3f440dc8505254a25344c1820f0f1a0e5407648cb83f20254048809302b6355474d8ef91e260e9c0dc88cb07c227d41db8a3e919702544f18a2d076f109c1db48bf917e057c0ae8f0a917f3c440ad913c9137108c23243ad8eea1e320fcc1f9012a25b48a889871512085c10c8211119625244a683c108a21114540856f075a257c19c88b9077e262c398872910321e344c143ad928a07cc04a801900420ccc3cb8417026640841d688bf1272226c0ba81131ca201f41558a5b12a92a064a48095012200640148a810af2259c55d895f0266408475d816f1f4a03b41a782c120352aee04a801900520ce41df83eb0e761ca4076850a9503252404a8091003200a4788902f02aa04cc5408fd69513261c4b6915112e220cc4be4a85855643fa540c95f07d603b24edc15502ae3c2a4c9c9db1325296e04992ae90df246c4374a49860a27623c8c7750f21279e1f483d3136125b60fc84592522261c4af88cb13ce08241e9894d08b2232c25a8095012640ac7be896d0372260c89f884d0b91279e4b88987096a12b42ce89490aee0f5489e496d88b2232c4b8929112be04cc4a4821325a1232e948895f012a085c1088949129a0f54099902a83f312dc04988cb12da07e4182841f133b0c0413586f283f307cc0498f5d20e212dc37b81f892db22e421192a112da2532465c1f301263d7404a9009119606e484387571172108c4b6c1f320e2025480480911daa00ac00c809312be0e9c099907d12920fdc15582c112aa41a49188248919707cc0498f5d20e202544a681e125ae26743ab880103f32554174908a83e707cc4c388cb03f207ac1fd896d08d1232e97c81f903d62924465896d93ce07e40f588490eae25b2524d2eb13cf07cc4c392f903f207ac42a88cba5ae25323abc4b50b921d5c2e241f983f207ac46589e7133a12dc25686f712fa13a44b8898b12aa1b7c2f9915893cf07cc4c389e7119602540f5809303c216ec97881f914924544428898325ee2512524c817256629163ba921293cf07e44c588cb03d6025404980fb03be109c4af87990ee207cc4c3840b06ee07842d192f10252279c8a887f90bf624dc97689391292232496d49e7902e2654959499d812a024c96648cb83f2232c4b1915103e612d44ce8f550b9a262c412877b257e260c4ca8986933b27dc4fa882513e21dd44ca92be919707e425a88cb0b9225b2465c963257e205c0f981eb012a02444b6894d1dbe261c2fd8411034206941fa88510196038c07083c112be260c4b3895b07161d348ed88cb068907e64f381f303d607e49508a45130e211c4ce4a4583d607e495081f3148a211c2ff8f5513e929160f581f925421ddc0f99151148a27d49528f55157616e41d0878d15121d742958a76948b45440f581f925421ddc4ca8a45254e27c2522ca4503f207bc7aa85b90bf22924542883b150129260f58095012214d44e581a101c614ac5394a4583d607e4950877703e602540488a5f13c6211c7aa85b9133a265452485f914b614b49768a451366038c0d049e783f207ac95092bf12c526760f592ab0c2d26561d092128eaf02540498421020e077a0f9c1f30eae4b220fdc1fb149a279c4ce41fb83f64aec4ca41fb83f64a520fcd2c312c507ce3ab897103f22ed40f98944976b25b497e81f90eae07ac5da92c092db07ac04a809303c23e1a0f9c09303d602540f9894d0842077c083853312d92ed61cc8bb501c604a297ec7570f624bae25a84ad129216749764bb5805a00ac00c802101fe2ed2960c75712e21ec425a84ad0b2e259c2b985f322a507e63ab81eb12e2258c41b92c3258207ec0fc92f1128a252407d92eb02511d5e3ab92f9a5f206b497dc09520594be60498f7ea5ef14e44b647578eae2532976c09501224bb475d8169205d4bd6199813307594bce19983ac8eaf1d5c0f58095012607842dd92f312da258c210885703be260c07d853912894bce0f5875725ae258a978c09501264b9e1b4836503bd4b5e04a809325ad1d5e0f592e722a2207c3ab92a113151d5e3ab894c919f4bbc40b88b91096277c4f589f10f2e0f241c58749087e233c46889350d821efa977c40d0826277c45c89f6a5cf205c3ab92e703d602540488093129a4a840f085a313161dc43ca92ef08261fe44a2893703ee0e2449c8949119206941e0843ea5df262c3ca8771012a07ac04981e10b46024407d81df06ca)) (q (ReplayFast.packedGroup 6 0x13540459200932b1dd44ca487b883621ea93fc779256122fe27a88be860f1ddc1834abf873e2afa93dc68d24fd494e3bc927aa48f1ddc9235233812a494a913c777244d31863ba8c60a4531dd4914522b8eea48ca5dcc775177147863bc922a828b02540a24141812a05020a3c095028d052604a8148890311d424040b7812602da406c77710190efe19c83be877b0ce41de48158eee2052407c777101d050e04a814289f311dc27c409b8122026a3c7c7750f1d1e2e3ba878a8f131dd43c448138eee204a064c33d01910d6e19b835a8cbb1de432e51df8ef24782330c7790cc119663bc86588c531de4314465b8ef2196a32fc7790cbd121e23a8486890711d4241462388f2188a118c33b046102c604980b0813f024404f409d8122027274dc77b23bd147e3bd851e8a4f1dec29345218ef61482292c77b0a491cde39b8e9a98ab1a4c62a53618dd216c448688fb921e23ea9afc65704dd4d76032935b809248129acc37f023e0d2c07652fd8abe4bf29abc77f16fd4d5614b8285038606fc1bf535380ca4d4608e934f808e01fa7c3c0931f0d4d361799256a6970bcc1bf491191fa24429a4c7f50dd127de2ad85fd13ed4d1e17d86f4a68b116c99f5343809e093299fc061267d4d0622482f906594cfe031837ea67b0b2488250b78122130c0c990b6a6770b6c16490b8810f0a6c042c085002e021a99cc4bb0c0a13a299bc7bd0afd4cd608a85e9040927ae02389ea84a70a4c1bf424b84a6007412540b3812601a417e80b2a66707441bf52fd8aba1d12807c29d06fd3b6e76d816725f93b6e76d815b201d224e4948892a6634cc40af816b201d4cc68538151209d41de01780f291df41dc477532f8d3e1a7430d8660a65b2294102532b8f06218282bc0930ace075c82b5329a6523b5c75e81531e354ca6994814f02d240da994d08f02ba402a990c2d5264121ce4948872a64f1804272532588ee12e2991d16d0f6a45da990c2bd1df53d7604a8f5c87770ce41dd531f8ab6166282bc143004602c2763d0571e72057c763505782b605cc82b4f8783823e1a98ec7a710214c6e30084eaa633017c95d5235812248d27a1c2d31e854c3e210930f03cd4c5e25f80a18122028275aceb502ce05440b58ec49d6b4c5c0b9815f1d694c5e76e815b20214c5602291eea62717bc2bf531185720b44782530f86d2118a986c04b23dd4c2e45381fc9123224406b8927110d4c2604880b1002e47ba484c92312114c1e2768744a60b0e6403e53038f0e0dfa896c04b02fe02fc07a5055a0aa0e9c8964e8f891e3a3a980c02504994bfe0128248a5fb054476152fb897e139a97cc0fb13254bde0d885dd25e304540ff52efa0462382976c5ff09d14bae25f84e4911324a444452dd86ea118a91ec0fb24794b6e43b92d7914e081296ac5f909761392968c11101ad222e48d888aa59f097c18143b986720ee2952c4c325494b36448892711454b261d0837e9d1b125474649db8ab6276a454c8c711514b0e3bd92ce816b024c05a52c1886a080295fc45f06fe1e1c43052bb808e020a959c34b06fd4aae05d80d4a54b024495252a7831e1662952c19301414a8601884b8a52b202c2e452618092048c1488086a46312ec30384e4a427200437b513f8f460ee289ec4790e8942de022809ca11717542bf507d82420dfa24fc49f09364b72838c60b09d141a62e784e890f3231c43c502b80be48b2453c90f114d408e49488eea04317242e5901b8ac6148e3bd85229eab024c7aa8017016140262ad85c89fa31d8c3f44f7d81223df27d2c0951f0f02fc9294f8581263df602f80b09ebb02fc2b381429eab130c049819301393b7e3bd87770b993a8e3bd87770b893a6e1b787410cb539462558ddd8c9e1bd26aac29101052ed60ca82249577053c4f180bb25a9225e4878896951317cc76c47d78be6426a3e5c7cb0fae1d12531c0650909117e226845f06fd297e25384ad14b70cf419d8034949317942f990ac9477193c2424a2d900221624fbc1cd0b8d27d64fa89f70bb217948e749f793ea47142e891ca93eb176c2f885e7237d028e014801b098a028a4f8d1eb090927ae14e81210105278e044803f02c202624c9c08100fe0e74094496d838e072c1bf4937873a04b2467c4b30b8d22fe081852091731ddc214902290231ddc408487b8f2a1dc440d86df0fed1e3619b80e107260d6a1dbc339076d11060fc81f3096a12b404880190052052c45f92fb132611041a4840301da22e408f83a112da4bc44aa859d22a227c44a64441917e0f040fc81f3012621ec3c688171476278c4fa92ef0882232449c8937145a233c4f589f70ee21e543fb86d50dbe2922516c1f910f607cc97d814b096a12b40488a2c94771e3443d92fb029607e40f984b5095a02444f88a2d8b3a08844b649f183e6024404989f11eba25b40dc85fb210d27c604986030c1227c40ae8f850372456a4f8c09101263a6c0dc8f128f1b21ec97d81f922a21e344f8813312aa22e45168a3f106228ea4aad26112aa297c40c8a628f1b264c45f814b003200a43ba878d06a61d7407a4955904a20c4561487b90f602440f992fb12aa25b44c988bf03f2052c52d834f096e12b436790b694b7025400c80290126100c0768427022e07a243dc09103e64bec4aa896d132622fc0a581f9012a073c43d872f0e52) (q (ReplayFast.packedGroup 6 0x531e3ec86090b3a531625986c8a98747ec9e654c188c20cbaa5fc88511d14e6605d8557273152f64638148a7e31ab417d80b327e21b32a5dc8cb013152ce9a28069296552e62ab88bca78702ec9e154b7839a44faa5ac1cd0b9152ce89f82fb12da116c1458324a96317ec2ce54af8ca60dfaa56c393025152ae8fc949ca953159c0f354a78d5a1bda7aec1d71eb952961dc87ab09714fce9f985aea94714542d740df806a037c12854a1a696076e0ed80b0a93f186c3a2549d80ba1354054549b809605fc04e5475822a51d2a4cc6a71179525e0ee8f7ca92b16bc2898482a9270c145f3549185ca02b2a10c1472842050a48cc065090a2464241521789b6485aa47c4c3030e0272a46c7b50bde160aa45c3850edd522605d9452a90f1ea4214880ea90b109c0a3548383ae3df2a40c9030f7d50f60db85d7287951fe44788dca8fb23cc252547ba77e50ac44288f4a85f0154a1753dd91264f7297cd2f900fd51e60d69262a8ef50e4056547580aa50faa39c2670c4208c2a38c1ab26cd51be1bf81212631403e144900ea8db135c433534b81624d2c916546b87260d6aa34c88f11e9519e2819400a8cb076c0ee837ea69710ac9a5546389ea148a9dfc5d7277d51860c1945f817e051aa2ec4b9028e1eac1dc545b8ab6165aa2cc0c128af145c27c5455848200d2392c8c50e49514e0d88559026d5146033806906fd4cce0ea9332a89f155c0d68137289b4b340ff544b8aae06b49d68136a893048499f5447804a093a968c50125a1511628d84f8a88714ec2a181fea88311d490f543f836e1774a1ed42b287707fca1cc8a7110150de024807ea86b04641bf543380de0dfaa15c4d9285550c60938ac6a85f06b424f80a8a85b02ec06b542b836e02a2a14c4270771509e02e84d5035a053ca12c0a923f60262a11c4c10fbe14142cf52158d5a025490a5421884e231aa0fc39302595076022809ca8371314a0cc04d0139505e26280a0a82b223443b54138ca6121aa08c88b1129503e3ec8a44a7db1d7c9f6540d89b206e4056540b847a00d2a04c0ed0ed603baa03c1cd1f095016059896d1f09500e304859ca8031ac49ffc6af0e894ff607680ef0ed649a29fdc0bb02aa242a9fcc249049a18dc1ad53f78fb21b3a9fad2fd0e8a1ac425c53f3917a23e29f8d2530de937763568ddc90db4e4c4368076a7df08b43268622a7db0e541d653eb818213e29a1c02f049903de9a1835a81e303dc00d80f0a7d315a43a253e7a27e0bec05981cb038e25b48ee845b06594c963ef87cd25fa4c943a253e583824e429f1c28f009e093401780eea7c3109446353df82aa4eaa9eec8f90b5d4f6e491807ca7b31f4c3a253d78fb21b229ead1f701094f4e430885f0f3a20529e8c4290f522052939c63124e54f3e30d865aa79b136c1748f86a79702c4033837ea79313b429053c7808a027a9c9c4db27254f1644b84a4855f0abc09d52058092017c90253c38ab2237444c8136a783155c09d522580920a341949341065e0bd48fb9224a77f154c2be51f7824647da9dec51d02154e7e2a9939ea77721e404c53b990e202629dbc77f19c94ed631986cca767013404d53b18176056409b41018202041401a53afa3f202a29d6c897110202a29d5c0bb026d4ea6138832ca74f070c0a393a58772231c39d93a38e5214342cf53a18c9e12029cfc5d10af94e768f980aea737019401a53998d4e08a443488dca72f005c0585395a67e01f29c9c055242d192e116864aa72305dc9b3538f85364e3608e8084a7171cec291538985360cb29c3c05f26a14e16289847ca70708ac01a53818aae04e29bfc7fb075624fe462893e957705dc55d537d900221729bdc11b12454de6280857ca6ef191423e5375924602129acc04f26b14dae08e936aa6e70194040536fa3ea155c9b7813686c30d8449e5371a3ea155c09d936f8022219a9b6c557017604ea9b5c28d01094da6024828d00f94d9e05f8142a6cb00e404c52bb823a4aea9a2c2fb24594b8e8ee832ca4df0124040526380aa02a2912d34500f9476e08b811f06fd192e316864b0c4544fe17d80b49f0f01540554bab80d602da55dc0bf01dd09be328826e9287000405549418b9224e63d48429077124be0dc890b125b00240544929805e03b2493c06b1475248e142829706fd246e03580b08fe302543f8491980be489248bc08d1575243e16993209217023497147f9856e498a3c0c15524dd0aa63bb82a88ee7152c5d546498ee6192215ac08f05690ea619983a88edf1dbc3c047718ee21fe23fdc7710ff51fde3b887f688fb11bc23e4135811a04d209dc08d027504e60468138826f023409b40ad811602b21a1c3310685029e04580a6815f022c05740a9811602a2480c40d23b50266044809891a305dc7c348c7867244fa462c8d11189227e468889e86c3248c1b04869918e21a244cc8c71131223e463888e910b231c44248bd925222f244ec9011139241648b8904920724bc49648fd925e240a460c92f118122c649c88b091ef23f44a148eb921e2502432c91b10c9236e48d88ea90cf249c4334863924e218a46cc9271215235e49388f68e4b246439244a591b6129245ec8d90949219e46b84a486c322f41b0401590ce0052434c86900292196432801490c7218c00a5363812a024c0f052b182f202742548142a403) (ReplayFast.packedGroup 6 0x562e26c958aac9312fc92056478bda138299ac43502d64cd2901c165240559162188408ac874b349d856418f921d12b1fc06b1236120c0d585130b5d0d5e1c98356ac7b0adc88c563b822207fab1cc231006958de79595e7859a4392372c06b11ce579c48884a30dc9220e44180aaac6b01249b956338912461ab18c08d074e1aac9b8562f8a022c92977d2ef0afd58b62588034ac57461c8d8962985f6541a02cc059036602a2b13d1191e560b148b95625817e4e442b492332c47502428380eea603005c9804883910624443745621804a11b4242561f8c361962b0ecce5042a300ab0dc4991d09586647f88850151585e872960dac1a3caab0ac48d230d584e24991aaac231374ad0560f8aae06b409c560d85824462b05c499235558267959607857644625dac455176904ee1d3815f0275581626181872839580e0d68201114a228c44991f9015a029c24d8009026d580606181bf028557fe1c88356abfb064404d55fb82d64b02afcc34f049157de0c08f5cabeb063422c8408abe70a041158248abe302f408c80f2abdf0b8405555ed851a0cbaaf5c6370c5e1d129b0c0b1245a06ac16f9360abd3232ca9355e791ce237c48888d70b6216b40d58513016e121c16f86450dd55796105891aabc7174caf0c4cb09c1577e26684cb234d539625494e4abbb0e4c073812aabb701ac32a8484abb3133437f84e0a54302542b583b32541575e27185b92741575635684c129ea4c7425c55d38c66131490c55d1849a092c11683510e89573e02f92f91f0957362ab8153026d572e0b585d70aa64cdaa4ac55311ae47e42eb942b036e014ca4a55c98162088c033806908bd571e0838520ab8b18cc36555c38382246a9ddc57f277623d2ae0c73f0e56143aadfc5670a2e031c27c55bd897a4bb2addc1cd123556e69698098ab6f1f6c36555b5889e56ce145832eab6312fca0e541380de504aa19c06d286556be4978870ab5b075c0a455ab81f6171aad4c15b125d569ea5f84e0ab4b00bc00e80f2a0ef013c83b8250ab470ee40a355a19d0a12548c9559f88ea12e25c6c341171956760358482ab370e64233559981fe148aacbc37506ca04b2950d2a1028d511e00b9446ab2b2bcc29e8aeca853051ca148142ab2700bc1275591a88e01f2ac7c11115a556361e28b30ab1706e493155898b1a1d8c3f355878b7a10bc40955859ece3e5c3138f94ab07130c0ce809cab0312142914c978a421dca1eec3dd07c60f4464b50c385ba430aab7c64f0dea0c040358521090d55b616282d124be440278fc339066e55ba785cf0b2ada3c7a785d57f1df3497c78582c71df155fe8688f14a6571f5499550c3858a0b5c861557d85a642e615e82cf217155ee24a848f22fd497e164925eaab7039caad5579891e461207cc0fd01f200d2abbc4cf015555d670484971a7155ce0ca95718fba166aab7c19508b21f74201556d85aa4342ab5c6271e5124be8fa91f909b224baab4c3411ea1559e31592fcaacb040c01a555b8ed60d72863c2dd05b6431a868d55b22820b5c868555b85a20b3486b4f1faab63c7cab1c2cb1de955863ca95050f82240c49d555f899e02b2aaed18f03723e3aaadc2d5059e0b4c775548b8e9e522a489c921122532c633a8cb098e34af4495466f8cde1a143448c70aab312ccaabc7790eee1bca745c06d0909340e02780ec99bf02f40764cdb891a124c24c8e8a9763189c6df490ba81a47cc485477397621dcc66d85330a5e339266dccdf0a7e340a3b9c5450ee614e466d5555aaaa555c344867b18d9555eaaa8c730d063462aaac6850d1619fc63555538a024882aa8c6a3099a219aaa7c71709c14ebe02a93af10e116ce0d585130b6555360eb8f84aa9706ac2e35549925a04daaa3c04500fd48860b79527244215f2aa2c065090552662a984cb1179168604794988b37166c25485a0aa8710ac1815541897e0272a94c87323f254a404c553f820a03ec03f520b80fe020412f920aaa7b0114a92553b8fea16c2a9cc19d014154de22a832aaa6b05f491953b18aae4ec29cfc501273d54ce44c88f4a7fb0474023844908aa116c9fe933f017a4f6aa98c1c1016154be0e08f84aa5b131491f48cb919613829d3d3a7028554ae090834901d954a600080a8aa4f00fc0b78098a85f043c0a680bb01ae221c8fc91f5285d5496262809e8da7204c40683650e520eb2365c6cb09561b4aa91c26b0cb554862b38144a48f16e4923873b1d35547e01a8a5b04ca0dfa3cfc79f0f4212e2a8ec3a10259546e20d87f6aa33005c0128250aa2f0bfca8ac1cb0169544e0328a3aaa23217c42e87591771543e3ce88470fcd54363cc92f2aa171d4c2bc87c0aa13085c1fb8466aa0f01ac91655058f2a1fdaa81c7290e5a16e429083751021540639387350a1953fe1fe878ca9fb1d943c654fb8d5a1b3aa7cc79d102153de25e84e2a117154c84554f58ab612e2a79c001013153c62178814a9df1a843d886cea9db061c05054eb89f25002a74c04d013d5216a429366a9cf156c2e354e589661b32a71c4b30b3153863b7929b087d537e2b394dd82fe4d9aa6dc03929b305a404c54d78326505aa6ac561028d534e25288f30af553460bb81c526cd4f8e31993e2a99f1dd434b53ff8da61b343cf93fea99b0a3c19754cb839a02c2a3ed39f0aa651f2a64c1cd0441)))) (q (q (ReplayFast.packedGroup 6 0x4e8a86cd77321b20b14862577985ee072c05b5777adba0212bbace9b0e8647dabb9c2d705824432bb7d76f05e60bdc9e5977188b60a64197576fa45a02d4194806703964772082c2fb2e9e545c35686f7020a0cac39e8461102142d63f286caa15f174c2f590b49f7f42bc0b78fbeaedb1de424356ddaa0e0bdc48d96dd00be0a6c14b848509061cdc08391ea923311d402f809314b624629fac4c127e95dae0b493beaed3132cbb3c55910cd51b62a986ab28d95d96145974aaec7017cbb0c047241d5d7e19b8339080d41b619e8339028d4016836815d2009473e2f085f7239d5d760eb80b0aeb705f40e09677246551c60c09470aeb302fc0c0804f069e03d29f4c56b27d157862f095e0aeaf12a4a62575591c2578aba9d38326b15d464658098ae9f073405a574d803e00cc124574b868e092aba4c0bf02915d1e3b49268ae8b10040bd83bea79725b49e5410585f61ab49a393450dee0ca419580b5020a10bc1cb91eaae871dec083837eae831ca439c863eae7f100409e8408ae7b1f6ca7c54cf8ef2533ab9dc4c10fca06544ed48d991b2237a9a4c4d726915ce622d832eae6f1d8431f5735889e0cba98cc11926315cce3fa8b82ae6303ec09446e1869e092a24ec49d0dc1588e0819622ac4b05dcb12563182be58c2a25c1532895513e0a9944ea6e302349b8536f811a4dbab6ad2ad2da95b3e3a896cea9c30c84a7054c78982531a0f2c38503c941c625f90708277155c09d560f82a6583ab50d2292d4159ae301966aad8b20b4b625579893255e2a17c03b285d55b61e0956ca18f0b54863525f85aa497aa95c0472a554cee16e933aaa130e3ca8453bd80da4ef212dc66504b557c602395f0abe70124af9477188321dc2ab9c6092ae554e62619538aa3b03fca8e550d883254329b6c15926d959662619658ad0b0fdcb4256c187f25b02b97c8511329556e1c9955aa9ff1d94a7f572d81fe4b0a325c6b30c9522fe3bd88be957f1d6c55f4b89970e2d444188b88acfb1304b3e572b88aa0cba8ffc04923fd03de07b824aae531584acf572785360124319824d0d961f64012971fae3e020ab92c0fb03cd5c8e30094f6ae4315840be859cae3f265434f571d883e0c22b86c7e52e195c6e14a8084ae33154c2d752c78dbe16c2370c5530ba61b6437095e3258e16c2446c04f1119588e07f851b2c452aee023811d15750cd619a833327812a3e54786f2ad5f0124b5756ab810e0a6cb5584eaae2f186c3478628ae2b156cb89c5fd0b3157e602795f8ae2317ac270488d869e4e0c8ed8d02802b223400a570f8bda15f27d2c1831f495c362b081890b3d5c2e0bd83af038605029bdd70b00fe4dec040570b80c601849bad1f726e95c260e2856702f6050ab83c009114a222406b57058bba145426885aeae0712ec27353858c8a4e142e357018cc21a62b7fc3a107595bf6b00837eadf717ccb1d490b85ca242ab7cc0dd00695bde2c284b8adeb477419756f38206121a959d38325655bc602a942aaddf154c2bf513d88ee44f2a44c14d291150b60a6942caddb1d743c456eb88de154c2688866a9a3159ca6856e989b25252b0cc1b709b2175c2a99618adcf0584a3a56e58bf2138ab71c4ed0a3d5b86107807eadbf154ca3656dd80be4d12b61c4190f320eac49f87f683cb5b0c0f2948aadb7131404e5397a72e5502b6cc0bf02814e0e23a806f27055b5e07f8128adab204c45c84230809404e04a9012a017402c0dc90908f831e5c3e056d38ea21e5c35e87beada3025404893299d6a4ca2a7ec76b01ce51aa324c0e129f9096e12d86dd0c915b3e1ef86c30f7d1d5e25a8757041a1722b66c74b0d025b2e1c6876e933b12dc049899d06095b2608381e8a9c30e1c343874f10765382b63c42506015b163a486870edd5b0e3a78342ad830e3cb5fc76524d15af6429839b14895aee07081289eb703840cf4f53812a024c7ad8f5f074e3d4ab5cc0fb03bd41ee160907aad6f0b0c77156b58592419ab59c2db059242fab58c02b00325abe146824cad5b1d643c456ab84320cbab54c42d10255a9e20196a5884a0efab51c4250ded5a86015801927da48bc12753db8392073c9ed53af899e4ebc9b2569fa5b21fda9ccc04327315a760a9960293b306e44ec569b8f825a66481891e9107136c4415697a97e5032b4ac7dd0b392ade1bc830a8ee31e643b84a95956e2a52b49c3910ed2090c1ae568d8ebe5a32b48c42108cd07ee0f5936303f55a3e1ca835aad1b0e543c7568b872a1d7c9345689896e12b4367568785be0cb2a61d4c326c95a163b580eb11695a0e39c8638ad0312dc256967f8fb61b3aa7ec0950122067c10a94fd034d59f63f286cea9fb038425a84ad072606541ad94fd0ed6165ab3dc47508ee5662b3cc97512e200d244dc39b109a226a958c1c1256259de01180b0aceb10ac03f80812a7e4be4090825f06fd59ce98a8f2aace312a4272566f8eba18f2b36c26b061159ae40281cf0b9159a6b0a91aaaccf31849178084ac3358642d75665910a23fab31c39d06fd59862ec84e0908710dc3dc8842a947154ca51565f8a023faab2ec049068e0a44124565b808a57f2988d31122e559660ce9418acaf0a0c3299256acab1f8c3a2564b8ab6592ab29c5630b8959460358484ac0f581c8a6564f80d600d2b26c34705260922b25c5f90b91) (q (ReplayFast.packedGroup 6 0x62c6c5882c505ae3d8ac6ac28f0c665e24ae258d3864e63461b398d0b0ab092c9a194e530a926564ca96bd044963461b2830ab19f02fcc66c177028d1fc63f88142a12345dc2fb85df2121632e1bd830ab1930a6cb9557138ab6063cb8958c7831a1154112508b8f72422ac62c1d306fd341628a85db0fea3412c61c5cf29ed63063ec860910b962fe259859eb17b107c23358a5aaae629298fc5f9263d416e0a7905ab17702fc0bb80eca1af435c160910ab17318fc90c58b78ac61732897d0b102ba405a890d12f058243ca875d121058243aa83dc119272941be83d906eb16b18cc37058b38f8e1d12c58cf6505823db289ac2c1226962be3f284c10da141d61609074b15b0b0489258ab8e6a141a9d4c2df275154ee26d8559037254eaa24c0470102512404258a9874204a2c53d3ed075a1d6c12758a586fe623419698a388461bdac50c42703cd627e3e4885cb11b0bd4c46581d867a6072c4ec18126cd626e2ff84eab133110c99f58978ef21dd434e589588ae0cbac49c33706760922c48c4572999623eb97983eb11b0be41bf588ba3ba0ca2c44ca45075a1d742cf5815866e6052c43d46517554d36035827f0cae4d32c42c04f069e1b84afc802f045a492407a5883822a17d40a7988183fe61fe9448098af3f01a4bcf587d90a24fb2c3dc457064d61e622b832ab0ef05ec10d587582e6056c8274bb9a7a654445dc8729102961ce2b583b9028161c6230832aa6b305dc9ac586f8f621002862c2db05924312c36c455064961ae32793a11d161bcc54785210e762042c34c5b90de51a6e320869ab0cf1da4a3553c5811215649e293fab0cb0a3cb1a586380ca121ac30c73b0fcd220e3fa8882b0bf50cc28e8486b0bb181c25d859cb0b71ddc37c585980ca01f2c2bc5530af561261a79848b0ab0fcc0a35853805e007407a58518dfa613e3da8b80b09b12a4273584b8dfa2e029acc0bf26b16126bf095f8b0771dd43bb885eb073193cc1d8e8b30724772c23d3e90291611630584eab087231c49c885cb0830d9c185583fb06e1d8434f583d8c6a1d94125583b8c9e28ec34e8e8b00de1e1c1bf983985f2200c37c58378d3e1a7430d8640b06b129c27453138f6a4c4ac19c56103121672c18c047305960be847806b08ea024c0238a5b30595e661a79798b05b017c8159675acea3e12a2dc4bb0bf2516ac15c155013125b602f8d550092501c23a908f202225b2c14c14f03fd5bbe2eb96eea80b017c6aa94049ebb060c7ae509582b6053c84a5571833655c2bcbc17d2f2d609e20e83ef118d60960c7859ab0471344bb35819a6662eaaadcc14f2b726062c10c43b0409607e23c822d0069607619b80f2b03709ac32f5819829e514ac0bc7610c8160262669808b02b0e3c1bf5813aab23b7ac00c04d2bf9550ea83826b2a854ac6c0092b0b023135cbb3580f8226056406b580d8182141ac05c6f10d2d602635186e6b00f2ef41df58058316026ac01c1ab1235600600b9530afff43cc15b912eaffb02c401180ed071e086abfdc73b2ff3148c2e657f78ef61ddc2e557f5890a246c32981cb038e4f5680793d4afe71ef40af857eafe3212418357ef838254d2bf6d4fd06b61d942cd57eb8bb22daa4b6c09308ea541c48d81cb12da547c13588bf090d355602481231aa95fa620f8464a5570544087834125555f9e35196deaf571ef4bd557e583563e92bf1c4ed1d3603b2bf0c02f1a055f7e35184d310cd5f7613895f8af430444bd057db8846204a959c04f25655f663d583bcafaf195c24357d5a8ae1d12a36c08f28d95f4e02697c0af9f0234be754b18ab652c2be8c8070f5d517e0bf945eae0b154cb8257b582425ed2be7c5572aa14f0e04693c2af9b030c01a528da51a1dbabe5c3370676093abe4c5ed22b55f1e00195ccaf8b1c2c4c057c3808a130c04f57c1832e026abdfc29105020dfabdec3a505695eee2828744af7306040a357b781f60dfabdac34b1a055ece08381e2a95f27aca578484af63109418157918d565e42bcec04905225e72960c15125815ebe0ee82ff17554ace04981831f4a02fc07a81d103aa4acab3bc1d72cee0522bd6c8bf00694eae0a693aaaf53155cbd457ab840a23bc2c157a982a615f2bd3d6eb11da572a129c28304a55e960618148af47061c2b0859eaf43058c102579f8ca2495abcec34b049122460879489029a02ec44845af836215642d7579b817e05fc0775799817e060468157978ac205129f9c5530bae4fcabcac06b090a194c4939542aecf0234bb357498ace5d22bc9c34f0251550e48d95432a0d5e4617186e6af1f10842314f7d80be01147be967520555ca62619728af1b059c10054618ac25182bc5c43904014046049805f0092296a520c2f7016a108419547818f0229040b0816f202129063c08a411f5d51561239454af13092c954832ea687006c9a15787866e0cec128578585160d2c1254b7396e62dd43368b76af070b1416b90be83b7019c0ed57818aae05742bf577f869e0634bbec45508115dee25484b30d9d4d2e034934aaedf0bdc05a517d80d6246c0e3934aa11f1de43bd806b090d40f681e815b02e6417281ed03d02ba45f27dec633051e533c12583372edd3ede7de817302de3eda7ded08f02da3ef2bb9c4ed0a0d4e8e0e088d10ac205f491981450046031cbbc83b9118e) (ReplayFast.packedGroup 6 0x65fe2b0906cb2fb0674bafc7e52ebd657e8fa813aaf9f0a3c31995c507fa092a9ffc4c127fe1f7c365563980d611d4049959d090a22fc3299638af5b1f94ae257638c624fd2afbc28f0c665714125869f0fbe5a3a465d9531196296c7aed57b1cf5232e4658f5d14b6528624a9970a8a7053ca294e6f80d611d4049959d2c425eb2465c8cb1eba39bca508a5b1c7d528624a8f5c9cdf296ccaf849529425d8c47088df10e665f4afb8e6f000e5f3aa50c49514b60b6ccbe8d392942398ab59c51d0a2e193432996b2b2bf1254caf99809cdf296c737595faec60b6c46f808914b6657c00395511d02398c2ac997f1ca5657ebb188e110e60b6c04c82c9029e657a737c099059205a47375981892a296ccbec2dd1ced657e85d997f20493d76ca9917f1eba296c73e581180d6423c13f828b32f95ee645181fea8a747d4c08801128a50ece05f83b32f713d767ae8f22b27b05acc9e54a1833601ac847828f0dc20d3ccaf862d0a061f44204844f294165febcc9759249e5672cbed465016165ee3e592b29ebb232c7ae918d32f30454a6d81690bd265de43b88a732f13d767ae996ab13f0e9c88852b390c221743c3880506fd3d769598f5d2082053c035908f2b3a121428e85170ca61934c4f9976b2f3600c0ff597785ba45ac0cd8af0b13f1bf46fd91972d6711742fd932b0e8a1ffcc4f52b380724acc820814f013221c4351918f2d664102959cfa503a25674290850325655ace8fa98110022514c82052b3a11e518419c92b32d6565d69e4859e8c3f187c32d5973a38a175c8e5597189263a0acb7c4971fd165a624b9184919765a437f84cd14b665bc71f88cb1c8d65be24a9968b2db05947925645867e5912cb5c499232165a679182c922210d361a686350495659e1608e6aaacf18c4ab35965859239aacb1c4971e5165860a79042b2bf013c147834f01ea00bcafc4929925257e2475c8eb11c9657602597c0b16b0a3cc5a540fab8a18cc34f9785281d4e962618187291e158400d8143028e109c9d257cf9cfe5f3c729595b9cfa12448c857ed87265fb2cacc56703ae171acabc5ed2bd160ce2609832b2ab1f643655901836252242ac9900a6eb17849ba5953b2a6122cca1595394b665462448e7cb29f17dc38384e0b29b3cbc3fa8f26b297235447d85acb293159c0eb8142b28f10c4197401581760052ca2c0bf2f714c4e2ab81532625650e52d92049e070b0c781400f801e0ad29ccc08f273165061c68278b27f05c4c9ec7bd0b0564ee2ff8bacb27351b447696eeb26f14045694bc58dfa1fd45e2592f8a022e42c95c48f1cb548162478e7c94b7481452d4433a80262ba1b0c43306c1296e52d8dc132563574a9e8e130586373ac95ca5b1b820b046e753dd8ab24f749ef58e7858e45d2b3ad0e725f30b0488d4d53a5f221da52dc05f0126354c6df96751bea11d452d8dcb008a5dde1608d5aaed30b046df5675acea12246fd56759b7e578498a8d5aabc30b046e555b98c4e2dd29bac5590362053c04484d72b720264008887110e6235cbb488e10b621b5caf04ddb8d563bf26a9cd5300be48b4023805f05e60bdc6ed98e71245354e02f8d532ef240ac7c282f3038e4dd27d7d92b2321354e7d7804500be59d46a94fafb21e64bc7d791fd1e553ebec97990f1f5e5b768fe90e49f5f64bcc878faf326e47f4c9c902b05ee0bcc7c2812f230e5b74ace97772aaa0e84ba15939a3fa46aac9bcfaf091a64d61609116b25f3ebcc978f2909263c8ac99c40107fe1f940d048ff913223fac97cfaf325e0b04c998493222164ce1608faf222d64c69b788ecb25f438c24990dcb22f12348c8590fb22e643c776591785b6645ac96c493325712248c25929a13e649e2469096b24b3ca42468f20b2473fa42468fe0b2431cec3f4591fa2e212348b4591d81fe1492c8dc48923056466244903eb22f0b0c77e591589123c82c89c2db1f8d644616d990f859242eac86c6151a215d8e2f995d8919717cc4654fafaec60a6c043805f2ef247dc1798faeb217642c16b82c52175642e86982c1220964262449096b20f010401f8fc6b20b011cc0252f991e64e7a6a9c05f25f202da6a8cd531aa20dfa684c7f51a115cde23c84a709621b3cb9b86ccb2070124c495901912623e42d858ff9aa20afc6ac58fdb1d606a40a158fb86ae0212c7ccf1d02a23b82c7bc6cf0d961abc31f58f582aa40da82dc16920b540160b49004b0ef053c82e573f88125cfc0d0546f838e25b298cc1c130ed3ebe02f80b7041a0cb27d3cfa702b605cc7d74ddba63251ba6dacddb058237126d9cdb31b6a0dfac79c0fb03c563c60a4814302f60ee2c77c73f0cb5639e08c807eb0671f94c1957638536017c042976331ce02c2c76c5bb0a4159563ee98329197232c4f147d18fa25952c75c14902860fb4197469b8eea1de439387330d3543ae87590bd85b60b2485e51cf8bda473ac74c5ef237d49e63989278a12342448b550c3a676430ac73c0fb025263961cc832eb1c70e6409452a7831a0d3c1ff50958a060304077503b89824a9a07bc46d01ed405e84a903b02ce405ac70d8df2685435ea548146a187430c86b58df851609fc1bf492d835a24b4ae656838e525a0ac6ec3ed0291636e0ca84550fca102485a96932e5563661bc836702513396672882d19c5635ea8f826906fd))) (q (ReplayFast.packedGroup 6 0xcf40e08177028121960c6894e8277023405d822910ca225409d4d45824a383c6a28ddf1a8e372c6ad8d4b32065da26a5c1251a8a377c6a38d5b1b960cdcaba8b372ed135166e58d450576356a6a2cd45024935260c8941a9a8f372c6a2d417247606446a1cdbf057e37a269fc72f0e860cdc19e850701e934f62678f869a63011c90e4b37851e18cc1254b31898a490258bc191282d0cee049833b067a11d4b274afd8d5a1304a7a4acb8a2a25ba4a7c339066e253a4f0c66d0d0e2c5a4efc30b0649253e22a83fe91cb544c6bf45c38b86120a156c07b00f200d2092c1251ab60ab415d8dca824b372c6d4812511ca225c022894f098a27844ef997d013a065c6fa8d711b2e37fc6c584c900ba66024f0c2ad057237a24a7c125129e225c6e180450e821cbc19d833704a2092414a863891cb0114472494f856e0ab2472c05f14be027a092cd39024a36fc09282ad06c60dbc186829f04e636a41b18371025a253a092c2ad061a0db41b1812508c61cf43978339247636a46f48435167223943f7998b1b960e9c6cb4125809a0cdc19d824904a20dbc1b182ad061a0a9c319869306e25f4c09289e10e2e34c24f0cb7f0a9a2b624efc185295126960a696fa929f045456548e586720cdc2becb3116720f3c5a742ad9bbe665c6d482ad0afa35c244bc091129d15f62be99953206225c6e282c91b71225e16d8db48d732384a9488de8afb15f46ad809111ca1ae4022939b112e01746fa4897812201149cd91f9099e0ce419e80a9285606ac44b8d9b330e388244bc4cf23f202a40d5942b011611bc44b8339067a05242a8856710ce375c3538e348d7323948fc86b90afa133c4d28d3d00aa367c93149a58afa356c35c89e111ca133c39e872f06c60dc44ef817f030a04943f789a500aa34e24d2d1f901160ce419e80a9285606ac0a485510ace375c69f8def1c6a364435387bd021e269443349df8afa365a472c6b91ab615f445188e513be2786a548d9693bf66346cb817f331e17b4ccd92031a71239635c8d5b012215f439e872f008a4e6c44b94a9029605fc0c287ef3346362c70785ed11da228c19b999b1bd207fc3de993d01a22cda44bc091008a4e6ccd246b99ab615f4cc58d968afb133c0d689df0afa35840a985571ad6664a2bec36d06e204c40ef81ad099e022c707857d029a02ec6ff85ed0aae512cae6800d112e47d447284a511da1ae4b23494f808a4e6a2bece0f012206b4267873d0e5e0cec19c8337067a15f40228951129e2bfc57e803500a602a443e91f911be34cc6c797c10fde27846f64d33a046133c04585ed02a6155cb2388bd0d731ae42bf457d8afa363c69a8d328afb06b4267804b092a34f42f681530aae35ac45188ed03fe15f408684fb303934d626781ad24c647e446f887d2046015404585ed02a6155ca2596470afe004435c88bc9a6312546a149e1879e2c324efc36d06e204c40ef8d5b0986277ca9c89e1246a36124f0c1ad066e2bf4a748db90682371a4efd53913be0e9c6f449df835a0ce457f42b191be5762156cda9332e377c1b7836d06c60dc419c8337333a352409881df1a6a351c6a884cf035a34c415684c105621f942038401029610c422b8d6d0bee080445191f91abd0ac609883391ab20e9c0a889df178e067ccc48d7e855b640c6a784cf1ac217b42ab81ad06da0d8c1b8836f1aa2023419c98ff0562583c4f088971102129415680ac8563155c0a981ad06720cdc15882ab26de580c476843130de15fa698cd351a8e06b4267836d06c60dc41b78d510262077c04683391a62253c57f9263074e22146ac82b105562bec18586ad2cfa35842ab88dc9a6b35c46a58d351b96640c0d684cf029e351443891f923ea02b40548009055604d26a2c9e3013201041628d831b7a34de0cd975e9a6b053c0d693af1a960db41b8813103be0ce419b8d3515be2bfc1d38d37033664cc2188457055635142fb96029a97053c6b884cf035a4ebc6b180991a9621c469e8d6ba3f247d44964d638002000ca258dfe9a9706b4267814f284e026443891f923ea24b40568dd51c3e0ba47199513092638ba6a4d99d1bbe36a4ccb8d49295662e46a58d9713c621dc479816103560ce419e81490ace358c6bc8d7b1ad65bba6b1c55102c206dc71685ed1ad615fa6a5c1ab06720cf46a38d4b036e05242b38d62b17366846ad4d6b8f625dea6afc36d06c60dc41b78d510e821cbc0569263293a0ba46988d5f1ad6640ca8998b8b34335240b099a0a9530db41b88339067a0504a54906ca95766746cb997f031252aacd0c9e310ee229cb7d54ab9ab6372c6c4c2c51bd135fe2448df49a9352ac6a4833928c2365a6a4cd491b0a35fccbf8189058a3622a55cd711b1652ac69c8d5b1bfe666c0b493aea957356c6cb8dff33360254cc499a11bea52ac43859a58912366acd1c4891c3d66860b480990082640c6e1c4891b85667e0d597489b3f50ac0d58d9eb33b54f4cca599b86720cf40d581ad036e365ccc38e029b3f0ce419e8d9f330e38b2c81c28d320566662609440b32f377c52d9995892a34e2cc9c5ed114623b40ff85430af966460b2939eb31f1254699598d892a34f29cdc33b067a11d49cd598b830e65facc4c47506760cf4023939aacef159cb3b59878ace0522cc2c18932fd660e5738ae507862ba2cc0c0bb2895) (q (ReplayFast.packedGroup 6 0x52126b6c4191ad95b862628dc2869b0a4c1a654598ac65162b62c75d2ee5518e1c696c48207040ca314e299a8a38a29b0c4d726c122360c6888ca8bb0254a2e49f1a86627c2372c4d70dc95746be595d081bf013c06f564f817e521468954f38a024de4a34980ea6f317949bc5495a92a586443894f2a3f747eca6d563b89b2022c8fc8867001a50aaaf3c0b32a2e4f2aa26d4890bc20534087944cab9b1bfcc0455a38bfe45baa57c065295d55d623797dea283057426d81ad26de21c4a6c80010006512a885d25f22160aec8a0556b891245a2a55d4d12065524603291fe9c43238471088dea7e318acbb14d85845a19546c2418b83164eca520d34500ce0bec520988aa7934d1403593f0a6ef2a3c18053518c9e5104985c6f3151e4c7287bc43b22ed341e26d949099934c2c440406d80da030c24181072465331e2408e8b2791330e10e8221073204aa61bcc371986332441a8cfe9987206c4148cc6986f33dc661881f19f130b616a95e68a6f3e1402f96e0843704740c6821a853b0a7429b84bd097e123479491ab0e230b2488b42a9855246ac8d9871b22990aa6154914b0e1a4542154c7150e2246ba14ec4eb0c02182c2e782a9097a12ec25f8c2d1e5646748d290f7053a3faa616c53709d6180430582a9097612fc2548d071e4a30b461b929385aa451a616c537097613ac3008d072332145415484a90196142461692932d56492a949c4bb1a0e12fc16a8f24985b182c8d08601185a451c38a8b5a985b46640438a5b05360854107991d1f2234740a18c2d0372410a683c53709d6180430585cf055212fc2558d070a024a4c16a82c92d5643e2949cf2f1e4e1ed42a984d10a2a15ec47688d311ae5c642d681ab0fe665347c28f2d29564ddc3794d078a6e13ac300860b055212fc2548c371a0e3a9c786811d010a0a54a3d4c37a71e021c52d829b1fce362c6c68fef0236048c10a820f323a347428a9275311a050c7f692930fea30da683c2d51fa604740428295293d2f0e16690e08a6f13ac300860b055212f425d84bf1e42461c29b82d52d56450a29bd18b2302599c8c2877f0e1a14dc2848fe10a0233d229bc11d26a22f0c03085370a4a341aa7ac77f19e9492e7e98501228d4766816914903723dfa868c2db21bd431e7e382cd1fa53d2eab58eec9ac746046a3c48d2335347600d80230101331686390d09783009400e8080974f3c942808ea692db1d0c2914543883e10ac11142a989d625b4531826b0ef201942419353097a12ec30586012b9a01fc02482a9042e107ca7a42a994c60194241860b0c020aa425f84bb097a4d4c3bc826b2b9a01fc024808512da14246a39575025e599c2a18f4b174e1a142a0867f19d52e9e2848bc11ac5150e097850923b234746b18829198a150c5d34d639786150c67a4d1d8a1234746958cfd0d7e358a8ecd1d9104a20ec2a08cf8a3b347644108541198547662a08cc89783142433d8ced0a862f027a5d0e31e960b6c8ec4d8fab46363c9254d4780ca01fc024837506ca10ac2128d470435573609182151b725dd474d842d084a1cb439d83ad0fce10141ad83dd22ee2e2666a8b889b1f568cae64cd599aa492cad18d8e99ab2084414881b19a9583e39f8e9aa9eb0844a7a55cd906a34baad1c83b104a20c46964d4780ca120c9a984bd097612fc254807f0446006c3058601029214840d3872d0e760d746a342a98de20aa2abac26b0536193c184552986e21d0c29054f580ca021410d8323072e0c2451d82a09e170c8c1cb97e892db298c135877900ca120c25e84bb097e501ca978f8514b6360c0e3852112da1cb439d874306fe47dc04283970722611427587e72bca0efc2018f0aa9573c8402e8e9ca93f0b6c16a90c8a8f70b3c7765403808e58929bec5dd2c754b4e0b2943ca43b0174a3d51f1842a01fa6a9d52702de354a87bc5532aa51bb6376826b0c3d21e6bb5816928f623d4000887929b10ece2b583b2a0af00fc9ef92d330553fe60d889a5259a52227dfc7d928053cee0bc941c9d7b657c4764eafaef6167271ac0ab1c6700040b2800925a138b68f882b49c43224c8fc892c9c3f061482b4def832e48fa6f6d75d03ae59dc6ebc0692f6202d26eac715309d371e301937c9b8b158c2b284b3100253ec36686f30fa6527a6e1c7db29f536f638584cd09c122de0c294188c43099c310865c913b06b4a4e4345868a05d444e88b69b7308641cc96d69a27142405f97b5012a36d46898bbd00924cfc6dc80e702320dfcbdf822b049e00d43b3913c9b73142405f8bbd28125e6428384ef2b4536d639398aa9a271d0c397850699af0aec8824c1d983a30644118c0a87bb0f74cc14ccf999e335c66688291a25367e16b82c121ed335e413883f19ad333e41d88391042333a6cdc04f069e094207ec0fb01fa02c26c8cf1b1d4a056475e4d8f90322d3a6c2c6af0c45360e916842b016135ee6bd8fbf1dc135ee6bd8f3b02c23fe26bdc16502d23aba6bcc0492b2135b63cc83aa8b6f16dc25c4d6b89821f64a7d4d63acbe46726afc15d01312d4e2f798208a9b13d408180c8853b46948c385151abe123c742811d010a2b5414e85430a9a2d4c5b28d618eba0eb26afd1870a4a04249a88d59891e3a126a8cb19162a0c645884d4f824a37ea6a5c4931c126654c328d7e9a8f1f9c20048958672) (ReplayFast.packedGroup 6 0x5af442b859aa07340e4c7c8ec8a07363fc81c8167202963fe0ad814f212563ce823917102b63ca26bec7750eee2162634cd7d2b36107c6348328ad8318cc34f50798fda41e4b6098b3b1664c8c8b958b38f721edc8ce56c19836307c4108c22a0f345dc8d982dd1e5d307660e90791066206c6085079983e20e46074e23858a0b7488c4db1a0f23b84162909298d30e4c63492689afb0e4c9348d7d051a04b26bec44b07260d6c06e878d24d20a945e6810d2d821dec3bc98971c6236c40968a5b2766618c68b8d7d1ace388c2f48da3284e000ca2756c187260cdc225835b2892507a639ce83230a122c8c84bc7835a2f1a637d171222e0b1479442a58cc65a34152466f98e619bc339868b18dd53ae9c1865a9dd7195c35686690ded27864f08eea9a3f1b3cbbd94ea947f1084b6049e78b962f248b749d193ce28fc1e889d093c319cc3458bd889f313e43d787448cd31ddc2119814854b19a415283288cd319a4152986513c21a1c33a8b7a93c3278458c4669854a19a4c328d1f0cd5619620f877904d6605268fc669054a198c1c9833718e61de4c4691e098e719bc68f867718e519a65e6866916815b0668b81de9657108422496d9265119a633482ab16553bae5ee8677182919a63348af307a244125b9c219025919a6334878d0ed22dda152c2a5051a507c15282430cd20e4c19b844923d62dca334c393066e3bacb60844923d619a2b60ceeb054a31a6146941e8cfb1894634867ca6cf03848f24ee39d960544771533d9e2e0b1c77e529f85ba4cf286bd0d7253e3a7c0af8eaca53f055c94f50d782da3e9a775c6830cfe2c6a51bc35b0e5a03224ffc16d1fc90a964ff82a507265d1c4bb968b0cd127fea7e96c1054a12b41ab80e1096a167c1c9974712ee12dc934872b2d16198c19b89ff064647acc51862893ff0384a7e8a372da2086434189fe946f272c34089ac854b0e4cb459747146e0a94aaa4eb587a220648bb42a5872649a439583572d165d1c33182a51cc32dcc334c6690cf619fc68f42a587260a9403c865d08ea51ccb7c4a3786ae039407083932e8e5a2c06e833729fa2f34b6092690e4e28dca408c6b0cd5345e86b814098d7099c9b34a3786e6129c25784b10b3e051c63589230d9248fc68b8e61146e270c1e88eea9cc311d47308eb51295345e23a8219306a336a635c66b04d60ca2634c6810cf2282233eca0d156619f45524bcd872610745e6986524d119ae634866b1a3231ac68b54dd87260cdc23a94332df14d9e13696f8981315e42bb8b54979b10741dc8bcd0e521cc41c9835b066e118cc6f944902592f361068213316610745e6936714152f3625794dc97932f245e68c070b5630425e6c5a90b4e30225e4cbcb179216945e658b980d202c2294c0dd01ca53f4b7c967912d659ec294896eb1670e4c20e835b30cb1ca41dc580fa6222bb42b98aeaa6232bd45af857516dd458e8b1914f0dfe45128b1c7170e024652487c90f26213d0e7a182d105ba458a7a1cf431e255ee6a2a9746adf30394b7c548184c26192a01c79708325414b61893b057a5202963c03b0a02603a47fc51311fd415e2ac9056925f0474a0148cf835a24bcbdc46ef8966173446786ef085a17fc40748f9836e154c26785ed10fa238447c80ad258e591ac55c5e70f6a5e02b83c1b7287e5c1c9be54dd89525372aa5c0552c3102a604591f910ce02a42a8954ab1171e2491487590d914b6ea6d816925b534ce26781ad289602a4008887d23f2237c6995663836e341a07ec05f016601fc0408d8301fa598ac37caf30a822baac32c25d0069613e3a586790edd60ae3d2880cb04713343829646a43f024c90f5821900a10ac2e454e38956538ac0ec39b311160262c983fb0fd95f7ea40891e8c5718aca0087d30c621b2a315c6cd0d9e18c431598b2af97189c8cd4e61a2e6189c730849121a95f0688b83a7208d402e805909eaf6b18741184d158e7e1ce42b64c2b987e30ac36f8c4098db1cfc395850698d719c46364c6998d23454635866718dd345634086751a2931a6343866d0cf231a2bd8c7990fed402ebd890a09ebf402c7af57b18c4e41aabcfc69124fd477e36a91dea26f55e47414525917e00d423f81090a4941868bb9061074e44dabbac5ff25d55dae0cb952ca9bb282c1dc80bf0ad65172a52c37306ca0a7a0ecc56729ba517c0ec88b72949525626c816929292236b85888cada73e94a30818300da6282aa8d59731e50ac6aa882b0ab17108423253dd83724f728f9d3fb23e6562a47fd3b111fe5c62a79c0bb0aae00eca7955af836e4df2962c76324a94a6e25f9326a4cb0444a16524985fe02da861c4f109de051a77dc1ab27613ba66af815d2b5d32663b3850f0e7e4922638c835079210fc96296d297e31e5c3df87c598e24bca3e1c7c30e461f125f6c33707220dfa1f1cbed07960f941f18bfa97db2fc45f683e919312fc61e983d117e1284621f929b2915281e9328ee893f728444fd8313140d284618e830f14210f7e1e283df07ae3262775d17321863bac1618efaaed30d9c1bc812caadb09cc13b90e29fbb05a40b08fdca89b06c4a26510baada442a66ac7f319a93efe2608fbe9b3f0b346cf576385065e7abafc46f30455ca604a9728912300ec44850af8bda42ba8bed08f22f936163178d84adf706444a75485817e))))) (q (q (q (ReplayFast.packedGroup 6 0x279c5e694fd20f23d0c10c844d17ea4fb429e8bea9e872f34a7e80711656068c75d9079054a11a47a188570a762fd27a1d4fd179a01c459581a31d7641e42a08beb97f20f4c60f4be397c60f4c5f54f398e9a1d4c60f4ebb84263d6a0d1d36703463aec10c92352fd93aee0d192352959307634396ca834701c415294fd034611a410c821315d64fb4aca4c138a7a2bca607d16b304a39da5facbf507a6303a0d1cc1d066e279c1bb845f03451a0e570868b0d06304a0d1cb2b03463ce260ec393066e279c1bb845f0251068e07081a29657279c2108bcd07262cac2598c1c9657279c2108bcd07262cac2548c1d983a0512595c3931656307610996ba9793175c2e9908296572f344f3842102820e4cb6c835b0ed21d7c063801b255254840388669054a1b240948219089a307404e91771d362f247a1407193ce10845e68393029601c410c8b2b2db204a275cc4c50d912caea7e82a500e2086423488551656052c9d98f3906ad2cae0a59329178e2cac26086ce80e3052c4f38421054a2f34a7e807108d23aecb6c8fad2652166c3ec8b2b9656538c1638eb902a2056c7694eb99d72059c80354e3a64244ea7fbc4ad096a1662595cb2b22e529262ec8a489faf0d5406e80e5066e5be4c0f84af096259ec27c4fad9d76052c79cc0e501353aeea5680718296279c2108669179a53f41c9807106b64aa4bf6872d18123aec0a081452a42006c254809d1d36169c8b78f3902da3fda75dc14b2fda0d5c9d989709813052c60493109d6b45ac0b8815f1f5937ae89d8fd702da3c426abc15b1e212d8e89d817302be3aea038cbcd054a19a486b89e706ee1084226807127da052cb6c94fd1aae1d5c2e5967b1b2637ac5b18eb529c61e7c94354e396be3b1e29e8b849d6b3ad41ea8b3b0a7a2d0275ac57722ee40dc4178133168137ae9f68b3d16da2dc42e48565250e3ad45b74d93895217226abc14b2db2355c8b78b672a5a59243f689f5167a0f545b74d578b4e3a6c396873b0fd6355c59e8b55160e2dbc099857907aa40da6abcb630b522e1c29e8b6096c72c0c582c53d1615169e5b185a7161e16945824b679d8e45ba038c14b29fa0e4c19b92350b361d94b5f900900e208b497e8599207612ec3f4873b1d362d9c5b198ff22dd2d9e5b38c69a2ee45bc2ef916a96cf2d9cc994071829653f4804859b016a1d9491a811d2db2355c038903b0fd264cc39d98ff1d362d9e7a185a78b4e16a45b340718726052ca7e859b2d7e1d9463494e3246a4fb419b84b50f42157497e96f90fd257ac31180710c9a0a9c6b4d55531e5355e8bb916f0bb653f42cd8d690e76355a6b4c76529fa1fa481d855d1aaf3a6c5b149e787260a9423198150e4e0d6c5e6820d04265b6410c84650cd253f44f38deb0e4e0d6c6ab8d93057236526abc15b2da248d42cd87d91ad20b4c6ab49e7afee1dd43bd89e6a1af19a41528bcd29fa0e4c20f986508c6605410c820d04261dec39387752fee0d6cb6c830321ae279cb68cdeb1c02057c6cc50d7a9c61bca81cc0b10601405e106842103c5376620f82693029279e4de8bc913ce37646d04a378726037451b4dd9874e376251fc20d147d26de4db89ca97e701bcbeb49bd97e62fe429e8bf4936f26dc29e89bc9f4f059c0ad900c9dc708ac1264d919bd605cc7004c69894e12bc2cc4b2ba02e3b8a4b8d0d712e23e9c0b798f492e3435c6c844df81ba04a2152cb2b29fa12b432484b5012a02444a4896709ce25f4152859912e215d426f904f22d6056c79a42a5854a2caca7e84ad0c92252425a809501220e4c10c96d12072167cb5f972f18d164ce1e88afeb1ff0f4459e58bf8a822d52c12c48b22d1368e8b68f1718df05bc7ed4bc7895662fa595c2a5179a53f41c98bc70eca1d7c3b48c6f06ae03845959461246a368cc3753fd95ce0f4c57a507997e60f4c6024e31897661342cf4da38b36086481c869f053604b21f4c3e907a22d0a595cbc70ed231bc1ab80e10ebe1c9c15283371b4613ac595844927fa38c471dd4a1232138c68ee869e965731bc1ab80e101ca2f1c3b4875f0eca1c9c5e68393066e2cac2258df19a8204b2595d59b08461b2c04d8b2a9b472f1c3b48c6f06ae0394070875f0eca1c9c5e683371b461a7c8ee86cb0136108c2258b2b965641e26d1c21918de0d5c5e3872707260cdc6d1930d025a08646a0844b0c2d368e63782a521c645c416b8f289a83248ca244c6f854a2f1c3af835518d247949d98c6e978f0e4c19b926906b62f1c2248d410ef659ecc6f981504565be413483289a830e4c9348bc706b611849f68c690f1a0864275811d041a112406e80e5054a2f34a7e83371be2368cc12903b0f9a1574a7295eb0ef23504240957a9b4749a4634835b2db24eccc7f8669302a49e471d8e311b46359c3f5815d183937c6c998bc708c20e4c934835b27da31a45e6878d041a5b6410c84eb023a112406e80e5054a37c4c7f86689be31fb463498ff302a38ec7188da31be2057c60e5933872649a45e3835b08c24fb4634821909d6047422480dd01ca0a94a7e98250fd249e4c7fd38318e52f1e1c98bc7025931a614798fe96c72dc45b185ab160d2f1e1c9835b18d22f34a3080dd0f1a49a415294fd14b64ecc51f99332072411c8b8909f1f2a5f045e35933872663e414698ff8d3a619419458f9875a) (q (ReplayFast.packedGroup 6 0x86444f898b06ae1decb3d8db9069e039457c968d146e097449a89e7323a01945e0803493cf2cec10c85fb13ce438c5038b2b059e3d2249ac39300e20fe41fb89c30432227c4c583570ef659ec6dc834f01ca2be41f583532d1a491c51b8bc7066e115c2218615302a2c142da8c6b0f5e1d14a2c866b1f5d0d5e0388a3707ee270c1f583570eee5c0c5a084a9165a296c49a8a3f0b992cb61c98071138608643ba837b0ef22cb25a0c39300e20fe44e18219113e0fdc1ab97030eea0dec3bc859f0ab624d4596c129069e0a843358e0c926b086422b861486af270c10c8935084628dc1c9884f08d60cdc491839306ad24d603889c304320e4c596893496770114ac14b2d86a604a24f3c46b06e60a84aaa493580e20fe41fb89c30432227c4c58a37178e0fac1c9833713ce11e449a835d01ca2c1421084471642156c7188614965730b45034b218972173425d8614960b11e419b9815267e08bc01a4af9a902605422182a0931712b457c49358e7211e439f80492ba2262c49a8af9896a167a51bc9c314630864a0f49e7a5fa13e24e1c07107ee0fe42cd95dd00e20fdc1fc859b2ab601244e189cf85023b8a4e1c07107ee0fe41f583370cd2270c106844523ee1164bcb83d5afee0f524e1c07107ee0fe444f859a9317129c2568935809201e4a0548c5869e08c4b7c4577a0b215dc76481692029227e1c980e702511f1626c93c48aef15dc82c45a780924c040404441852a4c048ff43d58eea1dec2d38da11c6e11041ea475786f64d2a340cf2532c2426a2bbc15302ba3b82141c069050514a6604980e88c7118c0ae81591d65118e7a081551ffd1106220846302662bb44178af488c72d0c4178b3c88832c1c4178b0c87ab2bcc5a0813316150d5e19b944902510a0e1b9837b05050a962f385d11e8d0a0e049951f245909de6c994c50b9109860b79527282a036a12ec07107f21b2a0d1d0df228e0b347924175895a129ca404071854a0e4c038837308c608640ba81a306ae0a0409541a3a9fa097413080e501ba068c13b80352cf2260c29e896684ef00b429441a3ad160a0cb46417587260a94038837308c6084c106821908ca2f34a7e8337034605d4b5f92a9109208ac07280dd2db209dc89d83d50aee169c3ab967b00de11022bbd03102be056c8ad92351e250f5689d96d91b2648fcb898b631aae15da13bc37308c6083410996d904561194429884904320dec13b83d5088250cc3ab90210d020f448b747578b4664742d34441acf200d4048875713163fdc4a685a916cd0f564c08959062e254a13bc37306f609a44ce96792a3e25ac29e898482eb068c1c982a500e20dcc2318213041a08645e694fd0b3605d43af968b11360d6cb6c827708821f1460483d48f8b08ac1b9837b04d226747eb43d58d020f5481b813315f62be418b8b088d032c4c59f8317164111061c982a500e20dcc231822b04260864a7e859b06f62f3489d844107aa3f5c6ec826d0df230245a28b3f16421b7c8b0427787260a94038837308c62f341068213043253f42cd81a3168609dc988868084ef0e4c03881750ebe0d6cb45822b04ee2c72340c57702662c3213bc0dd01ca01c41bd8989130e2e0401a83171bb22cb20bac27702ea2f345a08393054a01c41b9846304322f3429e8b3c82eb09dc1c982a500e20dcc23182190346119440b820d0d0215e43a983d50f2e270c498892b126a248495e889f02ea0d6c3b487470f8a14f461396cd18711f16152839300e20dcc231820d16151d1e20b92f482eb07ac065817502662c14583468187260a94038837308c608645b78ec704ed15de81796d9028205146f5801b0952027213bd4fd16be0e4c152807106e6118c109821929fa166c5aa81a307260a94038837308ca205c2318213041a2f34a7e857704ee30cc655841702660f543cb92f3206e2314b6c893506b61d1c4e14277834615dc1c982a500e20dcc232881708c608345e694fd0e921f144e786810cea1a1c4f383d5227609dc73c811d06b61da467549e7a9fa0e4c5198a31194a329c3b48c6b06b5273e40b85770e925b2c48f89031676270e1ea87c08f8b3094625841702660f543cb87c50f81068e0d182a500e20e4c1b9846304260864a7e8beb15d9068e1c982a500e20dcc232846304260dec5e694fd0ebe5a2c44d885306b608ac072811d2d1a068c4e194dd0d326114319809b2af6243c73849c386e600844ce9256834708ac1bd826d17c501c64f386632d1a279c59581a31d7628dc03882a51dd6198c1c982a1248a01ec03c8243047a25dc33f89cf139600d24bbc9c312ee00d2775c9e71656068c75d807121ae0e4c78e87691dd65d1a78ed55513cd3bae331824313c2494c30d865b1dd64a0a609cbff0e9a30324f3c39313ce1d94609885307593c5636f951a98270a944f38f1518262cac0d18ebb00e253f4576853d15d53c5610c885508d1304e0388b2b03463aec5794beb98262baa5f1c9491fad279e59581a31d7601c486b82a5179a279c3128beb17c63c743658f1517f6306c15586bf22013c56361910b1e293c765e690d700e22cac0d18ebb054a279c5f58be30626306c1e98bf697eb2bd457b881915e52fae89d862526421b2c8b949e79656068c75d8071054a279c89d839315de5d1c99091730c663c7415d910893cf2cac0d18ebb00e2) (ReplayFast.packedGroup 6 0x24ac95e893112422ddc4278b2109be2f8c3ca43ab855610541d54795991a34ac1558d6c89bf01c41778b7708ae0fdc1d4c31d0d8224d4072834f09be457cb6d81a285e31f0c1778b77179a213c038844708ae205c10c8b2107d60f041c982f104db1de4133d81504da099c09442f18ea60ea465f8cbb05e21b044c543a98ea61e54a8589311266248448a82f1196632dc33886db063a1b0439042f1a8c632c4b6542ef8f862ddc4278071102e2c841f583f907260bbc65c8cbd19820c74343838d1812247449288b1115a24541788c7f30ca32d412c827b00e62dca178c687063a1b7c12b841b05e21c84161994085df1f0c5bb884f00e2111c40b821916420fe41e08a85257a4b644588c251a5e34b4604831d124a22b46138c950556095c20a82ef07520294098813303be3102613cb2100e20fe44278d2f1a5a1a1c18e8ac5088e115c5e681f901ce0e4cc328d2704b26504119927701ca037426f8de31689309603883f9078210643cc87472a1a1dc43fb81310b46405c6158c3f30ca1b6c61d4a858f862ddc038881704322c841fc8393123a3024694831d02522c8403883f9157a213c2238457179a07e41c980e501ba137c6f18b45150a324a604c74d17c51f0e5bb884f00e2111c22b88170432227c59083eb07f20f041c987c319ee32b467f8cfb063a1a1c1c68b63115604a409684df00e6378c13d825530292d8e3cc92bd25b21d1ca86877116c630d23e1cb77109e205c10c889f164201c41f583c10f8632ac6548caf0e92518c3ca969a8f872ddc42788170432227c590807107821e5c5f58cf519fa1b043e1892b257a4b643a3950d0ee22d8c6194beb80e2205c1e087490f8224c44908be38d165b2a5bbcbcd109e205c10c889f164201c41f583f907822ddc62d8c5f18b2312c62e84190e92558436d86df18ae61946214bcd80e2115c07383f70726090cb4980e501ba137c5e6829f02ea02740d14bcd9682068a5bbc07107820fe41f58b21179a2ddc2a08c4c979b150463c4b77909e205c3a987970f8224ac95e92d90e8e150463d8c2916cf54343b88b638262168c80b498bad321f0a26fc071069e213c2238219113e039c3b483f707f20e4c5e385fb025a59f426f87330c81137e03883f907ee262c5e3834f01ba0394073876907260cdc58292fd09be18ea5a1d67b16852d7ebb5864093f740140b4815d0582401a27cc4f913f63bca5abc42310212d1620f8dd92a3d2d0e23c84a71a3e1902596caef1db265b4753450b8f022cb47628ead029a3b721abc7a72435097675f8f2502b23a9a073c25d2bba01c412e955b01ce1dac1ab8393066e273c094844523ee1cd428549cf8092273a57cc2bd222d0d4e66d8c7284bb2be4072807107ee026c5a1835307f2097476c82190a5109761c9807107ee09741a98af9069e039404d8d5d03d60cdc5a284431be12d167768f2b059e3c32141d6d9328a28fc99984af05052d0e57c80e500e20d4c1ab83f701363c9257cc39315f204a2596cb2d25163a82596c16502a63a7a57cc07107ee0fe410c852915f1281ea3d8a0695f301c422a8b2d06a60d5c5a1980115f12d0e78882bd1e012cb61a9835704ba01c4a56821908aa0fdc1fc8b43300214a45964b438a523cf25a0c04501352cb6bff915e95f32be487f82c3219d2be616782bd21812bbe5778fe502c2426a577c16902de3ee233fd05b225d098601f8260888341bc16d96b486a70e4c1a98219025a01c41fc83f7165a0d4c10c85cf16420974218810d16822be45a18441168a2bd45778af30d8619fc8d54b4582d205bc7da82d51f812d0ec838b4302d205bc7d982db1f812d0e57a8aef01321b0c43b92d721412be603883f7165a0d4c10c8b2106ae09741f58393066e039406e834f15f228fcb6c986f02d2401416d912e968308641ab807107ee0fac19b84570886296ca5680dd1a8228fc30b86110ef61ddcc2685cc95f3296c02f8b41088e2be4905922c9683296c235837730592cb61c9807106a608641ab8129069e434403883f7164261bc1a9821916590d4e03883f707f214a41a945a7851a169a1a9cb2106ae097403883f9233a0d4c3618b6f0a8e2e121a9cb6906a62dda596c35704ba01c485881611ff60d3c8904b218ebe1dd40388393066e5a341d68459088e04a409698150512512251bc4190db655824fdcf3d05863c0227cc4f905b6448227cd0f3059243021a9c53d16ad07e60fc899d13f5099e038835301ba03941f583f9066e1de4c32981504ce13e44e187af227a31ac4fd81f8938712dcb1644f9896a12bc01a435780e20fdc1c983371386086444f8357146e0d4cc7c84f9088e2be634f91eb0d2913e64e1821909f2156c25484e70c2928de4e18935843252b227cc9c3043201c41f5839309f2651409444f980e20fe44e18219113e0fdc2cf84a7131628dc5e3839309f217ec09480e501ba0d3c49a8af900f25204156866916422314a39873f2b012be64e184f90bf64fb434f8356926b108449a81de93cf5adc76844f980e20fe44e18219113e0fdc2cf84bb06ae262c51b8bc7072604a430a884f088e215c26f87790d29137e038835301ba03941f583f907260cdc58294af323a13e21abc9c304320e4c26f8356926b296c2354357938601c41fb83f906ae24d42fc84bb1d3613cccba4935872601c41fc83f71386))) (q (ReplayFast.packedGroup 6 0x5a4c222820d07ee0fac1fc833701023474031933f028219a41ea40dd80e20e4cbc980dc87530ea45ee868918310ea6345868517b50ab68438bc9210909ee7f58f2b02c24282136c1f904ab43e41648f0c83f30af416a8efc82eb11e4258827a81bb039c1c992772ab601e403880dd2ae205d422b83f707f2068a0bac07107ee2d0206ec07107265e4c19b839300e20fac1fb80e724ee037407283f900f205d4aad859b0136068e29481a282eb110c52d81f9147e345c3bb83d480f3039c3b4807107ee0fe41c983370432227c0ba825504865a4c07280dd04da0ab4518807907560ea42568415094e00d4235861d242218ea20ac37716865ed401a43a98b3e0ea21d5c373050a11aa156c26d01ce0954b4980dd01ca090c3b48071096a12bca4086410e661874c0a82ad08865292136c07107f20fdc10c889f02ea0964136807107f20fdc10c889f02ea09641d4c4e70c2d0bbe2b3994484ab08641c9825484cf31642bc8c7484ab04a4038834f01ce1da412a861b0c82039c1c98175043201c41fc83eb07ee1da4590889f05de0d3c13383a908d6107c12a861b08460dcc06e80e5066e0eaca5397b50d9e347c330847f1385099e3bc8733312e19bc5af82670c750ea603883370726086422183a90ef607e212ac071069e0bbc10c889f16420fdc1f583f904a90ea6038834f01ba086444f8b2101ce1da41fc833707520eac68f989731ed0eae03883f907ee039c3b48b210432227c1a783ab02ea09b625e861684ab09b412a43ab978e59f41d4d837025d0bc627c89fb253a279c0a98eb705863b2a141c819163d09ee25386cf0c8109b604b869d0cde438c13382db226909561778219113e2c84073807107ee0fac1fc83930d3a19bc094834f21c609541338f031e91099ebbd99450aee09665e3967c84ab5dac09741f99be204a20bac219113e2c84038881708ae213c13682ef05e205d40fc82550af20fac1fc83c10d82099c6d28de504f60594bbd8d95328a361a12ac1f904da0bbc0ba857905e2213c038844708ae205c10c889f16420fac1e0981504aa28c403986c104ce09ec12c8c4b1956518c1c6868725450966141874919fa0964a868cf11182619449d887b19110a0e3cb87bf17e224c420c892119fa518c62f427b82a605740ac8ed521125dac7da4267863a0c4c62d8c5f1896310c3a4986528061b6c62b41f984320e4c096839300e2111c19b91eb04da0bbc0ba85790432227c5ac807107ee2d04073969301ba03941c98243088e0cdc13682ef02ea15e4178856f109e205c10c889f16421da41f583f9078207e4c0a900f16860a0ca4085770cda29ca0fccb410af21dec0fc8b6104b2328429a8caa84b3106436d950d127e54120fcc15302ba35320bac071088e115c10c889f01ce0fe41c9817514ee29e40fc8c5d04865a4c07280dd2902605414f873300f223120fcc07107820fe410c889f102e0bbc0ba83eb195a213c67f8b6311562c8467d82f1088e0e4c18e838d0d0e04b4039827b04aa0964c0a877919e505d603883f907d605d45908541197905d6178884f00e2111c22b821916420fe40ba8d2f03f260543bd852d1a1507e61c9812906f601c41fc8ac3158a0e4c07280dd18d652045a28d2718fa1be464a86dd063a0aac881417585e20bbc136884f00e2111c40b821901ce0fdc1e084190f320ea448e83ab0fee24ec460950d02a605740ac8267082a60540fc969304be039406e86f902ea027477244158ed21ccc6c08d4d069e2d7a0fcc07107f2213c223845703f208641c9837b025204b4038834f01ba039442784470432227c073876907f20e4c19b8b0516862d7c5a286f91dc9099e4278071088e115c10c8393066e1de48f5826687572c8403883f90dbe1b6c1d58c091926619469243ab80e20fe41c98b7d066e61948f58c4487534af496c8c2485e30bbc136884f102e086444f8b2100e20fac1fc83c107520bc448e92bd25b20eac2bc8d2d184a32e21d5ccf919521e64a8687710e8e04c42d1901718610ea6694857919e90bc6177826d109e01c422388170432227c1f583f907820e4c19b82f107520eac2bc8c5904be60543bd853519b90eae2a08cf687530eac2bc8c75191e34b465c91eb05560ea469043ab98b2321c67c8ca923d60aac67783a98dc65b0a178c07107f2086444f82f1102e2f8a178c74d0e9233da177c07107ee2c8410c889f30dd09b640b8b2100e20fdc1f583f907822f34177826d17ee2fec5fc8bd10d82262ca31426d979a213c038844708ae08641c9826d0752230c49082ef179a205c10c889f164201c41fb89e105e230646008bdb0e9a5b2a1d4c2ef179a205c10c889f164201c41fb83f907820ea460c8c0118362f6c3a687970f820eac4988be9124261944f096ca87532f344278071088e115c10c839304da0bc61778bcd109e205c10c889f164201c41fb83f907820bc45ee8bd917aa2f845ef874d146d0bc6177884f102e086444f8b2100e20fdc1fc83c105e23ce46018beb18090bc61788c1d123a247c96c89030f82305c61186db08325ec2178cc15183e28dc61042ef979a01c422b881707ee0f045bb87c305de1d4c17887970f8224c44958921257a4b643a384150752213c40b8b2100e20f0426f8c3d16ce34aa26fd865102e2c8433796ca882b01c41e082f105de205c3e187530f82) (q (ReplayFast.packedGroup 6 0x1cde8bb82d122a116de3ce8777048e013c122804d003618bc31987610b6e1cdc3ed87d9108e2124422893127a653c49e8836d17f6611c33781a707ba45c2498c737108e1b1c35b84e9082a1cdc42386c709d21e743bb80490c6657ac62683528e6f16dc3ce87770c5e18cc36286c710220db462b95ea8b6f007c00c862f0d8a1b1c3b086b70b6e1cdc405880129ee105462247378d8a1b1c00f80190f3a1ddc122862f0c661d8439b89310cde316c183836d126a57aa498c84515620d9418347378eee007c00c87371261316e40288490fb21f6c36286c7003e00642db879d0c6645c4c218247009e013400d83dd034e06a42b381c531e131661b9865d151d315e2168373003e006449a8743189a197437a4c4d8032005c625c48309e65102622d4f9003e00643bb893186ae12e23d0c77b0f4224c25fdc3731006196a1cec39d17f5310e3ce8759108a1fa2620c3ad1b5130fe7db86d91d4205c476e47ef8f461fba61ec291009202145e0839304911b6661e8fdd0db23c6a61ecfb71dad09f6946827c9877025403097cc987313bc2834c358732107c3aa837f01fe173214fc323053d30ce08398ec986319e411d81e4985b2afc3654c2b8ab61672614c4cb2cc1309ea198486984b514405b4c23a52e2f4476c814d1d7d308608b80dc983f4b9cbc7426b8de609ac37b46d982ca05ac75246218c42197423c80348daf154c267808b0bda23e4a4c86d90dae307605696650b6130662678e2109c1305e35686f2982b4674be590de98130b34595c2b71df9281e17082e522351fe65038b2b1e0a1fe477a4a079656281a603d6972bc530163ed834f2be92fee12f875484b31f94b3e892504b12fe6279848297ef0d3c5f5d8531b352fa6304886097bf1824b4a4bd997b23efa5e8cbd102c205548068b7702da032c5ef904917c70b248124be196de2db44188b4897bf636c8194bdd88b2371a5ecd567298d2f460aa8bd917a12f6e249904697b30aec8124bd182aa40b25e6d1f90d46219c0069216979340fc5d8c48d208d12063bd877909012df6247903e96ef05540b7904296cf5dc48be4b6386d20d940f34b618d8a1b1c25c4b5f832e50625acc38f072e093a5a2cb050d9d2d0ea10925096431d8c2834b1f8f8e1f4c89e4a558c8e2952582c7cf0fc244f2561c76506b52a46262949a8b831e7c7e842a786e60d9415343158b82571a13cc42103cd095e12b831504f11bae3fa93490dd6128c32285ad0a26618a542c55309ae534a45ed023117a53bc2bf4a778ace050a539c28d0b4e2f0404282490ed21e3251fd87d2d8128de2e995e8946315847d2948503cd27ee2d882df0fe61bda4f3c2cf227516fe27985bf0ad90a7e1cb825f053d110622089e71da5278627a848693874e0c30f493b818224ea4c5c517090d253e6b7908f1b5924ee027819b069e140c07a49358ac612e2498c4f32bd524ae15d9072924b12cca119466922b024402285248caf01bc32b848481f303e4094490388ae216a472c6ad2cf92316bb294649187005c24148c18f7a4eea459c7cf0e8922c6356860f2426185a456cae115e20c8457444118662104445983428b231644b7b48ab908a53e2106c20d2e61227e1cd878a90af0e6c42b8d6090cb119cb48841d02891d5621597b686871d541ed83428f871d74b7f47c190920fe423247958ebe5a3a3b8c75f072a0d72084c1092ac91d0ec1592ad0d9d1cf626687072e211cbe14d93728cef06743f28eae8ce70674a0b461d81de03cc1a781a48a1f198c36a88170e061fd49568d230ce619dc69592e518ed11fe23f806300c24f5223fc07f01020a248fb43ad89be11fc3b88e0f1bbe1cf43978743066e0eb46ad930d24865bec6c58dbf1bd20d049188dff0a1e1fbc3de850119390eb691883ad1bd21dc416e8e0e875b0eb498d8e02875b377c22a8dff06720cf42d183ad09d218742548d9702f6051a30ec15d0aa6137c69c80390ba218743d893ba8c3b377c22a8339066e10021d6cdff0ee2383c39e872f06da0d8c30583ad1c3220443f3861c8ee3137c69c8ddf0d6e35146fd97231c061dc46ad879510ca253c6c5817b1b2e47cca7b8d712bca1efe2478df48f2b372c3b88d891ab51dc635b8d451bf6377c6e592432df6350a3a3c58d0a0d1d0605d944e8e671a8c26d88dc8b370a3c12544df8e66137c6ad95e11b7d137e98a84de8a530d0464f44df9bf6351435b859b0dfe377c3a0872f066e352c294864116ea2cd426f823905362c622cdcddf1c2a166c6fd8d4b0e8d166e2cd92fb1ab5166e2cd8d451c1e47f46fd47478e821cbc6fd8d450d6e239432084df1c121c3c5ba4733b206377a36fc339067a159cad646898aa6174c9dd468581764b1a334c14f035a2b7a30ec7b50c3918ee54888bc8c3b33546c78cd88b370b246e545778bfa073480445299a9636fa27cc5d72e31137e5d88e0888ff66546fd4447866e0cf4698441990ee23cc9bc44159a8a37ea1d5cd7705c237420d1c5f122a1039e2f585ef213103962df931c81bb03741c98071025901e65b68b6f10322dc2038c0e700e20fdc1c980793002026c072927680f301c422a83ab01ba01e41fb83f907265774095834f03450f5673a8e3d02de39121d5c0dd00f201c41fb83f92bba166a0a0cbff180e14b460640dd80e2039c03c80dd08b204741c99277048e) (ReplayFast.packedGroup 6 0x1ddc3ce913c86870e041a14a17a286443c15d8f20941b0adc88749d7a28a24c686e82b72221191e23a914f0c8e450a345c75b0c7d0f461868c0f19f61a2c49884b1094e0f44366493188ea11e432c8cad06c60db41d68c411bd237d47048e1508ce10e452a43d18962129c6568c0f0d161b3cb9b893119f611dcaf58d2307a124c623a84790cb237e47068d171c2d0f466079737126212c425386cf0f9a0f42498c033003e49f433acabf04910f4625884a7195a303c34586cf0f4611d423c865919f612bc0188675198228344988ac1148620e43368a9f22e246b41e883cb2f821b744eb8a2b0292286c2159508926320844988a3d0646349450b4a0d955a2084557493190421b6c5068671235919d66568c0f0d1612c425386cf0f465cdc23a84790cb233ec00f8ab315562ae451c8825104629645498d25142a107c191974d1412027ca848675126232d44e44d2585561b8c88d4c738cea28225a2d1ad222e0ba47ca468b99f6303c65684b108ea555c696868b1c1234e46928c731a4634bc65f872916ae108c2339723168a0d4a69ccc0f1a5a1a2c7048cfb0962555c253847908ea0d9c32e86f31a62348c3664d318962129c3674d2f8962129c89e879d0d9d34b625884a7311534a625884a715621e2c3ad86c88d1712c4aab8cfb094e1a2c32286f5268e1bcc49c8d2d0ce219b43328aa5141a28f495794fb1a522972696c68b0c8a33ec25886f312724d1c37a9557094e2acc51c86670cea2a8c50492af29f62964694cd23078a37a2345cc7b0d15349e52d83528d1711d46078cfb061a336c25895570d1634946918c729a4b129c25886cc8d1732b46078cb908f211d45598aab24fe1a2c5044d238962129c23c802d264a34863ce929899f7303c65684b119f6347e7068d1f2aae385a68fc4751bf21de468bc6470e062aaa67dcc0f19f5342ec9a90e299ff11d4146835299f70c3423a838d09be34e46fa84911c11303e65684b1094e007c9da8c0f19f60e346df8dcb2a4a5dda67dc4b1094e1b3c3ba87771b8233ec6608ab91566209452c4cfb894e007c1fd809d1b9e0b046ae4c0f99f647f460784b1094e4ed400f809f1dda33f615f8efc981f11d478b953d181d33ee25884a7276a642a67cc1ab2849039e073918d0bee426a65fccbf156a2acc4188a58905f20bc54b8a99105a2a4a678c47519e211d4abd482f905e2ad441c8abc905f20cc4178ab299e755ec678d9511cf533bec8c904099bb1e746608ab9104a2aca510ca21105628aa66dc3ad1a9d3306660882910762b0266cccd9105220d45624cd99572207c55a4cc194ca208452e4cbf997e29844168a5c997f20ec41a8abc997b20ec54b4cbb995a32e64c2882d131132d62578031029632d4a10916d196f05748194cb5895e00c40a5817302b650848214cb3ae6e1e74af54cb1836e5092656c475195a462a657c2b91e1132b663d8ca4995749fc4bd4ca988ee11d44c2854b0a62251cacc896e994f00cc00f8027006259e2652c489232d32863368671141928163438a04993f098c3304b4392f61b6c4c649b5895e00c44da83e71686298264ec58f01c6142264ac027003e0202649c4a7003e027a60cc5ed18312d162589557244a5cda1c6c4b1094e2d1213ec38d04f93236244918a9913124c8d74c8788ea0d4a63fd3ed01e531f60c8954098f7129c2734c79808e026e0bf809a98ef04649de4c7586d24b82635cec31d56056479a4bf783362fda62ec0950ac2666262dc72d324124c6498974098af155c0ac9378987f0cf4a144b7781e260340764929809e0d3c0c68928926318cc79448099012529a19ec33d018e57aa36cc6d91f950d6e1b3835b2be51e860df97a48db30aec7ea46c58e3245422dbcb77256e3f92287c931009e0914026801f0032005c31986c50d8e315c62d850f0b6e1b641b1836f156219bc92984b90b6a120a36cc04d048a013c4988c5718b6143c2db86330d8a1b1c62e8c768b6f1f6c30188510b6d143e1228c5b18ae24c40278049009a31ac28787db10a216dc3058c4c8b6f06a41d48551987e1b640b3816b02c63ab2287c50f18b6013c0248e471b1612443d08fe08a1f316c024804d0a1e38fc6ad84910f423c82287cc5b0b6e012431786330d8a1d842a88c730cb231d42488e891d02143c7434c7598f2460a2a8cc570b9e24c401b80190d8a1b1c3d887a12b3e37fc2a88c7498f31d8463986592316143c8c44c77b11619ba639c26b24a61bca635cc5b006e0134024804f18e6125c3d88c6a98e724c40248e7f092e316e6398c571262013c026801f006e006431986c50d8e1ec463b8c7918f635946b38c5a98f746442e78601097235ec2a893ba98f324c402486331c5e1e8489b4c7798ae24c4027804d006e18cc3d88c7723351e8600c80170d8a1b1c3d0959e98ef173c79491a31fd2154c63ac16f2775315e3198c5718ea13ac8c84c7598ae31ce0248633092a3a0a635ce3f1c8e3a040b7868898bf214c44f4c57809218cc3638c5698bb1de400f80190d8a1b1c62dc4b90f3e158caf547a18f42120a622c5652bd524c602486330d8e24c46228c5789c65284626c4991cf93116498862f0c661b1436387610d6e31143bc801f003212e42718c4d25f9311600b8485188931366a28e26988b01243199136926b453c5038f989263007c00c86c50b21)))) (q (q (ReplayFast.packedGroup 6 0x94211bc213129608dc312968b03361dc2312c2370476084c4a5838d195a26144188989195a164c1fe8765251e08e211bc0d1195a08dc65f82370476084c4a58cad0b260bd465e8a9285eb20fc41e8ab2847308e454f8825152d08e641e882b158108de41782371296084c2c9823b195a2ab4504883f140508de417894b0426164c17a862504760e346568239046e36fa11cc7590eea11e423b87d1227a310c3d18a210472434c1e18a351056290a417c8330476084c4a58cad10ae163c53c8cd905e220ba42bccad153220fc55a4833847632b441b88350426252c66c8a9305e2163c541852b14e10bd611d821312960e34656883308f2164c17a9817151a20f455242f585ea2a3441f8aa2906708ec109894b195a20cc5538837103e2a34554858f05e229ac2958a7e90670e3417a8985195a0e3411d84790c821d9c361c8310a8229e2323c541148d084e109823b81a22592109c94b0476084a178c47708ea191a11dccad106a0e3442b883305ea2a8c17886c3047628924c8d1130586437a42bccad0f62034442b8cbf0066007c1f74857995a0e34c5988350066007c4198abf04a249f41478aa324ce09b4361843b03224282419ccad0f620a1e0688cbe8427252c068838d195a00cc00f828713121fb41fe821304a21d8466e87e6905f14ac54542f588f20bd2143c287071a00cc00f8213105e2a9c128824d24fa0a3c55a831f0d7e4532417c033003e2afc1f7d3ed04910bd63ad864085e35a2c3b881971435084e1c68212850f252c1c687ed07fa00cc00f875901ce0944109c4a7003e027c50d40e788f218e432086932e99034607380d1042e0bc4253801f013a32d2068ccad050e20bc1f7821305ea03445498ab90b2a207455a4213905e0fbc178838d195a1fb4c598ab51532209c56240d181ce0a1c10484af105e0fbc2e4821305e2063c3ca82f5152627bc4d08a71144a2ae406885a91fcd0bd6178882f01ce0a1c0c7879503260fbc25384e9071a32b417a8864905f039c143821305e20e34656882f0fda16544198857152e267c2a28a6890af20e44c2483395262acc29e8a7087df0bc41c68c430736129c65684af1ac2165cc598988850f129c14380e724820bc465a428785e20e3425784a708ee0a1c3f6859907cf1d8c28642f585e212c437b8f0b0de60e34019801f08ea49ec1278a1a850f0bc40738cb3071a32b425784a70066007c013882f0b3a1dd41cd8795013a13a41f383ef10ca41b4b0089af06fe119414382f504dd0f9e4e48ab5144a0f9c6d143ef895e129c2ce825d13a620cc4e043239b161f42178c0e7192611541c6826d84da58248a640e79302129c2738857141e32cc1c68cad0962353c4329557135e303c073839b0eb2119c89e83fb0f3a26ec50a86f706462642073c857195a0e3443289af181e12c4aab8d4f141e32cc257847908ee00c465383ef07f61f444dd8a15028e039c30b82f11381329e6598a0f195a0e3443289af08ce0a6442b8c0f137660fa607c3f92445215e42b93ed1975286ec87961693770a3cba649af896225de20f98a290af32b465c88570296283c218838d195a0e6c4bb8c7b10ca26bc8c990a10bee26ec16f82f905f6119c7cb81892c0641224ddc39b19660e34258801f0dea1bdc3488423181e560c23349af995a1c4c88884a7003e027c1648f229323643c607497798f632b40738617194d219643287130dfa4652432d1930e0e46c211dc23b21c9215e6568857003e00c443280f50f8632e2432ca0f1966007c013920f024d215e50a838d195a12bc253801f006203b465d88651846274c4d789911066270442b859f137603447f287b51fd521961cd8775142a0e3425884af094e00cc00f8027006241b443292a1227a1d6cc0e8b2d13a633ec4bb4a15894e007c04e4a0f871a32b42588479004e11d4692846b06e6107c21184210dee02dc49a8661142a286c50786db229e1c548d84d2588d232cc1c68033003e5934691cc930ff107b609981ed2019347e20f83009a2f16f445c4cfb8066007c12886c32c2d32d61c68ca099670e3465684a71302139c659870d0e264642659d1ab0e32464a650d627267a0b247119104981f5d34b0b425d8b6e09721c6cc0f071931ce86982b9217531668b5989f20812c160999032846f08d411b8a22957b12248a143d187a22af441e8a98955f5344816474794e21d8c3a34307885e0c1a49ac935155e281c17490f8955f3dbc1718f7e955b0e7c5224aa1954244ec21d908c954310dc21c907e87a320c441b8a96871b34c41c68e091c1a2c148b883d12296294e15c9116940b0aec88b467d86ce48da323c5b90a3d0e3633184b1094e622c1e88cad13021c6c6ef866318e6191c23c8475071a32fc6608b051a4619e493f867d155e294a33ccaad0cf22a821c6c66307a232b44c0871b0e06453c3388c730c8e11e423a838d06ce0e5c32e8a05155919c6258847908ea31621c6c3d11bbe0e32323ccad0cc631cc659867113fa19141e884b119421c6c3368ddf0c8e29745478397071b0e342324ca1995a32cc338877f156531ce2588d1e93fb32846398ab28ce3198c6948cb50736296433889fc9967198c25884a731162abc333866515652abe21883d1195a2abc6594cb5873e34a2659c66308ee2acc65f8aa50e3633046ef8de119652abe3bf8cac94ab) (q (ReplayFast.packedGroup 6 0x1ffc29c87450a6a212c2de85b9130a25444b78cf103de01fc4a58c9d0a5a25aa178c68b12b225944c083191bbe2624066877708f211dc17888010ffe1d1429a860320fd14d64b289810632033434584af094e00cc00f802700622184b3c81e30eba25ec2cb896b0dba15cc8b042f192b225944c08319019a009c34584b1095e129c019801f00620bc435e853510c259e40f186f512f64f4436e896122b245941e485d322761b0c8b04535819a11dc23a884b0a3e261429a896e85e31a2c23a9081210e20ccc1a82f1159520ce345908308ea1224840454b85d243f229cc5ff306914ce29c853314fa152c5434539933e268c298899a8a4f11dc23a81070a4d14ce29c8533152d20be019801f004e00c43f4cca92cf11f8e246917e8e4312c425384790eb61b3c31c46bd8c1660d2345c7d10d160a6c63d8cf08d2b198c4c080cd102e11e423a89790d2a1af433086d50e411a2e253868b09ce321a345c47508f21f4493f897b13020a343f1866d0cca261434589788fc726244c084b1094e1b3c36091aa8fa3129c64a84e719e103ee07d82788d1711e434547c3af5a57da191c371064514de29b982c8f8314dcae740e78eb6039a3b8c0bd18ed1b0e0ca8bde84af0e1c12b467588461f021abc77706ad191e52d8e768c5b0e645b945378a6e13aa143c431050d18960ac94f28b1f18b49f7457987424962106c39904190f4e1e9925c8aeb12ec98f454180965e6a297c85530110bf617e976287e701bcb2b43e7a6a660ba1f0c75918bd0c56279831487a3108cbf843c7b0764aca1c6c11f2ff90d762548dc486470da4c2f42f5b12e4cba143ccd51b1d08ee0b292d084731334ca74237a70e60c2109c03d255507dec81922483c711e423a979e81a306e480640cf8b76078a066ccad019a033c66c823a819f07dc067875901a21dd4109814b095e129c23c801f08ee00c4c44809d06c644f43e887a3028e055e11b8bd11e2e055c75f42379fb63ea40ad8ea683ef033c3ac80d10426052c1c684b1094e007c3f687e725420f420aacfeb1f920af47e940d18472033c109814b003e00c406840cd8472033c109814b003e00c406680d181ea1f0c07640cd81a205540668a1f14c2033c109814b071a32b423c847705ea62cc201926d0eba291c2bc823682ab033c109814b071a12bc25387590f3a29543f3836331110336067821302960e3465684af094e03343e1859f02aa20d4143919d0af229c20aac2130296007c11c8031019e03343e180f5094e12bc2cf8a2914f2034c7f28575153205542a040cd83ee084c0a580cf0472007c01880ed05ea0e346568835050e3fac51280cd13410bd625784a708ee167c3ae850c850f084c1f0823902960344204932283ef084c0a58239003e00c407680d1094e269c51481f7019a0f647ed8fb9080622e4b8489db0a8108e69f680cf995a033c1434155895e00c40a38d170285033e109814b071a32b42578031019e0bd419b876507e6051c52a832306ba209411c83c704ba05542c689a90a8a29ea1e3c14b14290d76109814b094e007c04e80d1195a0cdc3b28a5514ca208c52880310426052c257838d07e6051c23b847504ba308c0aa858d0bfa265c523851f0a5e292a191c38d07e6084c0a580d1195a0c8c2c787ec8647259419b876514aa00c40a584af028e129c00f88250472290c2c683c701de0e4c2c790330cea49a431289f885eb084c0a580d1195a007c018847505ea03d4076972d064616341ae883d10762a4a1aeca4b0a622942191c2130296007c01880f50ec611dc28342f581a20c8c50f82f50a12191a17accad071a034410983e702960d74532882314a2163452380d305ea3f6c1e689b5145d0f9e0a584af1c1e41b46c58d9714b2053438a8c4086bb1e743bb814b095e129c23c847700621f4489e8763148e166406991ed1fb6050c1e683bb145d0c8e6568477104a20ec1f3821302960e34253801f06ba1fb436183230ee2027459647718426052c25780310a82051cb8488b88d870e347f582130296129c00f8fc9013a0b2475345418296129c00f83d086bb084c0a58cad095e129c2cc835d0a823f6c21c83d9078e3ee45158a1d0bfa22e22a0c14b095e00c419191ed02860eec2a08675143a034c5194675878e2c122a0c9dd01a627921aec4af094e052c2cc847908ee00c43f182f506461ddc8f6926d0fa2050c6cb89ef026628e2191ca7b01a628aa17ac47908ee363419140cf8426052c0688cad08f2007c23b803114ba0bd42a0858d14ea033c51380f507b2034c6c68d8b06b9033e656821301a2297417a858d14ea052c1c684af08f211dc018833707e6051c51e83c70cea05544d180cf1b1a0d763e88fda82ab1d9419b814b094e11e423b839328d60d743e894191b3236340aa8d5c8ceb052c00f80310cea03ba1f9c7650f460fcc3f4467587261d9417a814b095e129c0188147147a0f1c2c79269206604cc4f98625841e4234a0c814f1e2d163e253801f0b1d150623b8b210a81163e1a7809d143515061c68cad0426034452e82f5029612bc253801f00622acc660950f23da1d940a180f507a3027412e423781a63f92109ccad1296084c11d823707a2164c2a082f585ea2a5a2a0ccad1296084c11d823707a2164c2ca883d0a8229a21e8c3d10b1e1b0c4c24237846e4fb4019801f0cea) (ReplayFast.packedGroup 6 0x1e7a3f4c01f28b9037e00f80de8fc7007c8f344b9803e12e201ac01f00691f560ae900c8fa3200430747cb91be578a137d33f04dd0376185837901ba57ca3e4c56731ba29da3c9d0af21651de631995c526861dbea7294208ebf19e49ca4751851a296c31994cd0652273c903474dabfe63ea3a4c73d0f7217ac977474788564b2c1844723a75a4e02390c09f06a51b763d683bc8db7154c2e9857e89ef13dcaf546d791e2222c06c46c18ef2616a04fd345002e290404f84ab2aad1afe16090728d7b044c7dc4695a8ca3092349c43718a11a3e0b993368d171f1c9ec467982320372338c1772db119b6174955e8ccf0b047e44665a8e61be232cc1b909b20574a12462189e613d4a2094ea8c331d9c98345a98aae245a2d2d37111bd036eaf4849b2441036606d800301b1166602e84d52896000ca134595a97e598a2b9c5132a8915c6a5d8238879b2cfc57883cd166914ce1c882432e8d149e33e971c8963007c21698d6895f19bc8f09554894f1164430447988ee432416990d288ef0b644f34475857a446a21fc9352b99104e0b48cb0881b124c3f143398a2a0ce21e1c1b70dad0e566ac9186871746042478e7e87131a1c13e433980ba5862178c7ff24e5078e1b492dc82eb0dac1bb846481cf4cc48b540cd830a5b6a019d2e72e6100c61bb846a805b403c34f40278e920e2cbef876e803f033400f857102ea12c423c8477102e214442385a9004e1914379802d071600c419b87650066078c4c0898d1686104c073843f07820bc43a287a30c310bc61b58de71c725334b5f41e38c8a11e433189fd05e2090c31f40e791924b6446689210b52104c016838b004e05d400f88170ede1c8c3a687f70db615ca018c01f02ea211c4c685a90cb225742d48413005a0e2c0138817130219b41eb8a10805b007c0ba88511309009e00f817510a226144c0802d004e25ec01880e70b52007c0ba8847131a25744a9841307ae5382073c0310b52205c347895d12f20f5c61840338cb216a2018c01f02ea211c2d487790eca11e423b83370e8a1e8c2068793102e11d4018891d25b2263478a87f723be2562018c1750ef21d9423c8477066e1d143e485a90716205c3b7874d177a25aa013c01f02ea211c013402d803e05d44238663004f00b44bd401f8ae22594019801f004e00c4b3c85a501ce05d41ca859512d611e423b8cad0faa1f240f1895d07120f0c4b083390e8a1dec3ba852712dd0e260ba80e70f921f543ee8388872b039c0ba84af094e252c2cc87630cca32b43ee87c903c625741ec83899bd20e220f1c17501ce1f243ea87dd08f211dc19b87450ef60dac3ba8ac30a6612bc25394ff1175039e00f84a7013e15c40ba847908ee039c1868965105e1dd43ac8665195a2114c1a8981131a336c2098745163e1f2c3c987a312c2078c4ae839524d20cbc1478cfe83c70f0c480916b22e6232437f969e81cf15c44b285710cca32b4c1d817508f211dc32c8ddf0f962c7c07387650fde1882073c65908ee15c43328cad307605d423c8ddf0f9644ec58f8033003e199c07381e28ccf196423b8571195a60ec0ba84791bbe1f2c89d8b1f0066007c42f8a550ec2078e12883d703c6289435f8a22881b104c2068a428ccb16944ba4659863e2602310d13b0c330f144b045a98ae225922d2c57112ca20fc4c04389806600c400f80272cf205d4257847908ee29543a2898d1d460e248b7457388ee1d1a016c47908ea00b432c45278a5a26121c4c527071115c60ba8033003e009c01880cd10aa214c3f4454ba1b23bdc15f8f068a7315c443345278b461694293896e881f086490443898b522542016c4b1003e00b4013803108ea09ac31086f282eb1f444c481750d82260212fc40d17e105d634581750962129c3678d2283c745cc66295632afd05d64c480cd102e11e423a823302ea14e41218981130a25741f281e50cc619b4655417598f6262406681750962129c23c84750d9238a4207825f0712078c8f1885a871308cc066881708f211dc4c0894712ca25e44bd83890ea2186448388fd120a21ac48f89330686613c4ae89850ebe1dd43a287932d9d097e25884a70d9231ec345825f229a46c4be2919284bf05d463d825f08f211d4332854b0cb9103e63d84b1094e1b2471481750d16103c20f85728ccb03342588033003e009c01886f3109a213c3f4457384be12c40139039259e555c1ce440f98f6103c2a5c29519e1103e0138c7b0962129c3648e2902ea103c3ba839d0162097c34583010ce20c12207cc7b0962129c3648e29019a05d412f868b004e216c3bb842d073a40e2178c2f115660bc4555866715450bc633c86650cda2a9212dd163229905d625882f10dee103c4c4898d12b226044bd881b10f624f4484892104b625e429c89850cda522c4ae82430ed205d229cc6930e410bc606682f1109e213441745358a6a0b941718f728a6b152c7c1440f88f211d464f42f19312033434584b10066007c013803112ca25644c0831905e214d420781e310961bd44bd98352cf21b748ac85e122c9103e4ac89810632103c0668817096211e423a89850e920e2c29c86f504c61974331868f0ede244c34a453987161d24066881727a225841e48c71087e25e44669717124225ec336876e8a6b1a2c4b289810632377c066877708f2007c23b80271002))) (q (ReplayFast.packedGroup 6 0x6dc0b38ac08fdf1ab4aab84c109721fbcab38952992b2d0c24a8c951cc532ae24b90e2995339ac1628e76992b125464a8b4332cd329e5b5882d16d9327e5a194a0993b144c2d64c95892a2d0c71f49fb899e47e446b89fb2abd324e5a18651092a39ea209c05508253096249914a968754f461290dd184a2d0a643c2d722d531ee45288a3112647e4aa44c25aa7a309262fc04714e13096612951318be124c6854c77a9b25ba44384c43808e310a638c4932345317e5758c2498ab625462a885a988751cc5384c3b8926427a618c65122fd3096a9e8bf78ca2436c3288bdf1e412fc602280cc97bf0b048874bdd94b245aa5b9c49322e12a0e8b4910f230240fc5418fe096c343745a1cf2305824442590cbf306fd2c7e2a28b548d8b1c743624b0589263e5257ec49323352baea898acb89263ca2562cd9f21960b4486a4abb8ca22ae68bf849323092ace1b485209547124c8714a8381762a0a4ddc4cb099e3e7219ec33d13752a66027834f031a045c66f4a9385f21124195435d8d5a0d7425c4a8bae8a5df2080c10106fd2a1e99f80c500692a0e75e8c56937713040be89ba94ff11643064a7b8fb62f724fec6cb29ca52f24ebc049023a2aec0bb96250386344a469c04720f504ee8c690dd1fc6410409d911084df0a6c90880872682625c08d812323ee623413746518ca254f454c465189123c8c4eb865111a629e41478b370c6656dc9f696c091a712248b5848914f9227653d81488ca32a4c4eb86ad156659f42448651113a29fc43891f911a62b14356967d09aa0174a4e920103560b7c4588aa30ace27f253fd0dd008241d4a6c98ac913b275c5598a7909126324902465193ae1ab4559967d091219445628a7913ae0c3466d84890d5a135402e8a7f21ba0104541887123f2234ca4e9201113a06ac16f981311621bd4322847d0a26171c25a84a90ac62aaa44ed49d01a2122444e90a894ff122485390ed151a413a328c9d70d5a2accb3e8a79061a336c24498c915723e3c7478a7f0ca221c473e80391abe410253fc48913ae1ab4b3e8a7931920c3466d8ab91d1e01745458a8710e247e453f949c958b650c7c74ac18bc65e2a55cd55727cd19468fc89d70d5a555c1868cdb0912480416f86f5294e19444059205156b47dc0434ab3891245acbc18a92955b057c7614aab8d6a49cc90c4aa9914e4df2553c469160103460db80d0954b12248a24671838219c2551c05d09124264a15918e953f073c94a49d78912275c8a24a99891248124ebc9d709122a5e15d9110919b1ad446649d794f2122454995d313ad17be21d85ef04012a4e2448f22951b0104a134a8b9cce407c87780390cb12a1e0208d5f0582409a541cd5f29b2403253fd55d208129f616291108e470e9c0dc8722913b0174244942b113a414253dc939294d29e6244991694eb5d0468a856d0e5a18fa538c095017e00d2423c84729f129ae9bb86f494d350449d84a658a122e9c5754a61900217fc2e44a5d85720b2c85f4a59a2220ae48a24a5194a23c3252acf67056e3dba528cc091dd9292e1478326948f0a3c1944a43857639aa1cec221044a0e74195435786ae172a51ec71f23a128e6146986c946b0d3c0c68d0294670654222821e945f05a40b08ffc945706346cd834f023a5f82514c17302de05748b794ab1fb51a56260970c8a0b1414a3342fd85f60bf41478327089e110c3608694927724ecbac83b32f75289e40b8614944b1ab4aab81f692a713044a94a238ba6615a510c5572fe5287e00d9592930b1ac44c24a1d88aa086a50ac6ad1ad659f48bb4a11859a06f2507d1f724e12826a95933e94071ec434449fda70a1bd24fcc1190105079e08081e693e70bec4f7c6c127cd279e30497ea93cb5264baa47cb81125b7c3e549dd926a02aa4edc7c710b5274e15d90ba939317b40b497508a3f5b8c28f855d0b2d270624a8e3e837b0b0487c40b9817206f24ddc561274d26d60bc93b2935f0b0c73549a98aa6174c97795e2934f14242808aea93470adc7b649a1833a50724cfc2e12051266e15b8e6a932f0644b6d498d8fb235f45ec4989ac024d624c2c565097124968ba82c7223500c63f28bf7315e066c370834f32aa10244928293006126063bb80bf308e24e4936975909de62724bdc42f294d1ad62b286b5097125e626e835292eb51b488c496f85723bf24b5c2272f792596262919c92c3467c385914692bb2484731495991423a124a9c6ad27ad254621a97a0929724048a884392275251e0228091292e48d402f902b06064b3c1b3826501f201f249ed44d209524cec5482f492433d9c52d90c8923f4454a418f6e923b23844749023111222a42c180d907b6081248bc185168122867cb8a5b2299095e1c388a104ad1fa605f94850fd12456aac8ea29227123c7434909898a027c9e449078682140408880d8920b010c9324901886a43da47ec16502d63f7a466d557243612e22a0c541225a0e4cb5f48c9811a52e245dc7cf29f521ee17c8328803f007c61d486b803e2d822e0c01f0b81164600f85908203007c0804857803e635a084c01f021103e600f80f890a3007c48a41d9803e0762427c01f2901213600f97b89097007c90f4525803e1492422c01f242920fe00f8afc9067007c9f8482f803e515240dc01f20211fde00f93f48fdf007caea479f803e) (q (ReplayFast.packedGroup 6 0x12b43e980bd31c11f4e02793830edf0dfca19962309050ed60e28567012a555c0a19847127215046c983b5042e1e4c19746b58d5a555c3b787d30d6915f6024985887bf0f7c2be483f817e0c3466d832f065220fcacd80f32ee6120a41fc5671002117461a81d32779202605f9785318a27f23f7c4971d111f4e1b285b515861e8612186ca8d6b1b2ca7292a90d6a0cba3c9c28b28661f8a2dfc01d0b7e1e3651294a08edf094435695570d96539412586b505f2070c44e46b5b1be231c3d042518d5a555c00d802f0186031c12482512bd60a2cc6f988d101116fe00e85bf03521ad43b486db8d961b6c561828b26851da631b8243116a0cba36dc76f0d951ad62df81a90aa22dcc1f2c2a315ca0f941e58af5118e2b9a2dfc6ad2aae0c3466d801d1b0a528435a85bf04d11ad600e828d0b6a019462f8095009e02fc9c186ad2aae0c3466d86b50d2516d617c85b48d6b00741468d85061a336c3569557049618dc9f4863f00ca038ca1b4693ab4a57c483e463f817e013cb2780f48c4709d44fe461b96660f941e58b6f118e2cf22e5c5090c1e2ffc6068545172916fe00e806506aa1e34a1b45b5a94e108c19342a385f2529c211832a84eb1ab4aab827505f225ea13ad7432866120a134c0bf012a0d541a593e9290a5084a19882f0d95099e4178ac30d9508be8e7879281cb125c8b8401d81ca007461840e597ee131404886ad2882039441f855d045e099c3278c17151e172c3f7426797ee039404884c52882157c356972904ce5dac0ce87e5315e09a41df826906ca107493b840884d3101c202838f24ed099e00e916b168616d47338bf701ca08bc1658e72845f0c3466d826681cb2fdc04884c528821ab42df864f182e2a3c11796e101ca4e82117cbf701221314a2085bf0c9e305c3d386ad2aae08bc1868cdb30720a8a117c091098a5104117827500d609a2117c6ad0c9e2a3c04884c52882159c2b4822f0b970dc41b7956e8b7f2d0c00e8e7d0b6b2d0c24c8e3a803b2d0c00e86511cf60074abd456b814654d200ecbf70122007441f86b71a8a131435694410aba327c2da95571066254a133c091098a510441f86ad29f6555c6b593250caa4c2a00ecb430ca200746588bf704ce5b8435b8d45098a0244a2085bf0ad616d22dfc01d168616fc7314267803a2d0c328826719610f663d683b884cf2fdc35b8d4504ce0f645a1801d1cc50f665fb8091098a510435b8d450d5a16fc2da9557307208be1ec822f04d10f6604884c5288201ac1ec82748b7f32ac00ec6b71a8a00745fb8c9f0ad7131435680910972158caab8aaa803b2d0c328856b003a39ea2b5d57b003b2fdc2b5801c8b6b1ab4327930a8ad7024426294412dc21ab490c94fb26161f8432786550c7d007600e8c9284cf1314356809109721ad4aab8266803b2d0c484801d0ad60b2c738456ba2760adc734426981221314a2086ad04d108be04884c5288215a42b586ad0c9e555c9859273045e3ae22a0c9392d460ee2117c7d3045e4fa21ecc091098a51042b4856b211e49cca72435d839e202c2e5426786ba0a8a00ec909003a099c5fb8091098a51045a186ad294209a66ee864f04ea09a45354267968624245fb8091098a510400e806b04ea1adc6a283d92b76099a1ecc091098a510403582750d5a29d475c879f0ada13ccace42758c9e305c24387a70b7d099ebd78a0b04ce09d2151c6cd25325dea13ac2a30c4611a458c8b1516261b14550906084cf2fdc04884c528821ab44008c170caa23343e98eb90eb621642da959c803b2fdc35b8d450d5a555c04884c5288215a42b586db003a49cc13387690ece44b41ec426784ce2fdc04884c528821ab4aab86b71a8a007448493e90c36131404894410ace1ab42b48a6b06f214845f94267968624245fb8091098a51042b586ad2aae1adc6a28569003a49cc15186db25621a4c3b087690ece44b431182750a8223f438e826691fb44ec0b5907e8d272fdc04884c528821ab4aab86b71a8a576c9f44541a13645b40b18fe4803b2fdc35b8d4512121b6c356955701221314a2085671d72007411793e90fa61d8c2a0935107b3125c13ad171233605c47f4401d8d5a2fdc75c814b01221314a20856712121adc6a28b43256200743e987630eca150465d861308d20a8c34982750d8a31446328c4907b24242349c469197a09cc47e91d1147a1a4c8bd48fd91fa42bc8498c4707b2313a65ed15d227605c47ec46db8d5a555c5fb8091098a51042b585670d6e3514366977b0ec21ec49f495db0db5188eab68275229508be32a8623045e29aa65dcddd0c9e0bfc98e8c16947b1b1451e915c803b555c9f486550c46007404e490996862424659ce77057e39aa484cbf7282e052c35b8d4517ee02443569557098a5104bbd879f0d9a1d843f5983917ee024426294410d6e351435695572ef61e7c36687610fd60d7448487b114ea1b6e35695570d6e35142b493e924e6186c37a82df192a133c02a80ab10fa408c24b91a30db6466a64ac4971f292fde5fb8c9521b92fde5fb8cb3192a3c8a659ccbb197a32cc66086ad0c9e2a3c6ee8657060133061868cdb0d5a193c547955714763a2ca1991dd2e6932fe9f49440997b32546434cbb924e32ca65accb522ad32e6a7c94a6996b12647394cb3992a2d0c73e8c9532d532c624a8e64995b) (ReplayFast.packedGroup 6 0x92a4d8c89d22a2118c5eb831d181526aeb8596fc88c7118c7678bd11f6117ae4d585d50bd645524d5d15b0bbe454a4cec7fd100657aca198035018a13d4590430f9aa20c3c18e8b2892a75a3442d494592a62c641878b28855b0ab42f097c8907320e44a2498196fe2e0c40c8b80905352847f18f8f1e4639f48c791f32081207e6888d0f103e332a3d4cb4916d620a45b8442988aa100421487a912f520e64138b83103a2e02413c839104e2e1a4bdc4551515259e0d083ed308d254e18e8313162125166538b6e81e7007491d80f290d7124c88b484d8a1226da27bc065078a01249cd803509ee510241fc065078a01240418483047e0424bdf47d190c21f4442d47ef80ca0f1404a939b0fdd0fa61f493fc904b146c085480996962cfc1e48b808fe3258c18f897c879f257c4ad83cf130d1fbe04a8cbe86970d2c3f7883b10522e1a3f7cb7f104a2e0a3e9cb8116fe20c45a547a1a2ee31a403c479f907645423c9c71f23211da60f198e28e6f2174430880325911b6e2a68034863317ac2ef9198862f1b6c18c831717a51b6e5e7832117c91a0e8cb87ef235d18f6a508c4d1c75188e5c483e48c37260c4b385451289087610e958b044916ae5c38b0b0b562d92141cb1d05062c6a2dfcb7322d50f968a891770e6e32ba1f1c5652fa10f5e0ea9248878b1decbb643b593b64f6442d43a9a346177c8d7435586aa0f2cac64355965e0f5c59c433b867650121a5cb4b169a20845a8427584d60c0437b40e581ca45aa134c8610ffa4f62079c0f317ba124c8a5825194a645c211ec99d0ded05b622697e90846529a082c42f08561bda079c01d01e605b408285b50de21e820b6c0f3003a0d541868cdb02da069c3b486b482db16fc8b5816d01e61e5400e823d04860ea48c8416d82da3cd40b88eaa82db05cc0b68ff2847b1e5436586db158625c4145868323210416079801d06aa28942df86ad2aae0c3466d8909069650cc082823d048620bcb44832f2982085c1f092870f3a0f9211ec30d19b61ab4aab801d069650cc90c84ad01be08f4b46813faaaa38ea082c30d19b61ab4aab801d01e60d2ca19835512a6242402785bf22d6361413480ef141626ac082813f105e29acb4489c513621f1c3ce89d520a904fe1868cdb0d5a555c00e834b12121f4c90c4105b0ea2ab479a40f386aa2a4c00e83550b7e45ac3569557061a336c6c280f304ea18dc08281a7012a09449f4879328820ed419794c1042e27d430d4105803a04148b5830d19b604fc1e288c70c460f7495784611a42529a09fc1050d5a555c09f88c70c460f74c6f92af08c2072465c413f8d5a5a24bbd83e32aae24e4505813f04d61e4cb9c87f08c47231c3cf846107b90f16bbd83e3141609440a1427581e600741aa81050b7e45ac3569557061a336c36586b52a32092c46381a731be0f7423092af294e23f4a7c40f3803a0d542df86ad2aae0c3466d8d85009e24244bd82750c6e254c07983c50516637c3c994332d1226ac53589cb0f8e1e7410583e5952a465a1e2c04f01e60c3466d8249065e0ca4012845b041228f213ac355003a1ab4aab830d19b6242436597852a32092c13f98df23b641dc3b1827513950d563569557061a336c00e8d8505460f140d281a9012a02fc027938307ca03ac070835506964fa4a19884d0d9627f4404974327d61d143e3927d0c261dca1f2c01d078a06a4027830d19b61ab4aab81a5017e0a8c04a83e50f2609240128d850c6e4fa44359383107e0cbc19486232b4a0e64acd87550c7a183c4c088588c4700741868cdb0d5a555c1e281a9034a02fc151809507ca1e4c0278249004a36145de8a6a87cb00741e281a5012a06a402780bf27060a8c1868cdb2f0a188a1e2c3e5078a007453e87690d9529f656192a92b6529d69f481428b9701941cc94368a8329f479143e5878a15442df83e522d50f16151801d009e16fc8b586ad2aae0c3466d8d851212172c2a0826906963b6c5059433105e5a244d883c51366303c424826b0edd150600e804f061a336c3569557121203d42e586370b7e45ac5de85070a82430c76d83e48fa712b43e94a6b8c32120a51ed88d13975dcc08549abad8a120a3cfc6c70a1e4a643cf898f805609224bdc04f061a336c48480ed12a7195c8ed48fd8a3a120a3c6c51b090516fe00e878d0b7d22d63b19772913b333c9268d0d104a332a378c2f9294e200c94245cb913a00722dfc5bf061a336c00e8d850546282c45a85cb0c6e1bc447e804900ca0a3428489530492619ca1b49538d5a555c017802b119a12a436397d12fa923f600e85cb116a16fc0d293290ed20f94072c0e51ced1bc62e588b50b7e58a437841f1931e272c4e289ab135a26cc34381f11b611bc60f081a5265200743b488fc8b9722d4b1482a30b7e1ab4aab830d19b60074a7285cb12a625ec14598df0a3a0c8c2e686f11002119c195497b803a5e24365495385460c3466d92e712a6077a2e5c01d0d96069499481e10b960a2c56188fd95be0f948b78f5f01a206c47ab45cb834a4ca412587950eca51ac52485ca916b16fc00e82a3034a4ca43569557061a336c45a890911f9254e1bc82749213013c011802f017a637c124834b06fe62349af48fd861a336c4a487d30f260d2c19783991a0522d600e82a30b7e069444ec6ad2aae0c3466d92192f0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b84adb89f50c1a092c93e8a252cb603ec08283fd136210b4aaa914b15ca0c5c231871f18d60aec8944105805e1b2a07dc63d003a012401797870d2500be31e8065078a007402480f31b0a18dc0178dc30fde03ec08292290c2e07d4146829103ca11ac1b6842308422ab42e441e5803a370c31b8d850d5a07943cf41f58d5a624c556959f0056024412495f90a161eb41fb884c820b03ec00e863d005e03cc6e186ad020a07d41468291045f25dc23541f5820a1ab44bb81f48457294c4ed8a3d31d242a2068c0d11f2642740d6904481a303447b081b11eb107d600e80f30c7a0124c49802f1b8618dc082889f01f6184c03283c503ea31d4235965d073200aca20822b2bd613cc277877284571cec5de8c9683eb0074079802f1b8618f4024989313ea18dc082889f01f6184c6c287ef00ca0f1403982330d5a0c34a9e844f117653ec5ab83fb04d61dbc284850b17ae302c6098c11181a20841c44105803a03cc0178dc301f6184c31e806500920414121823f157e08ac11e84f700524d8cb3c894d12c6260c0fa883d045e42aa11ec7cf07621002115c01d051a08fc6e186130d5a27d411587cf2e7a08f427b422b803a370c55f823f0502090c146840111721cdc4aa8093155629320f2c04909be1fc49cd4105803a03cc0178dc301f6184c6c2863d009201941e283c10d5a624c91489f5020a16d411587cf2bd62a3c0f28a5714d5079603283c50092624caf5922922a22b940f2831f149907960248d850466510427b862109de0904629832103c908ae01794fa820b00746c2863700921fbc082989300ca0f1435694fb0f9e5cf4af5826b0f1a0dfa082c06500920d94b2e834700561b1ca2087cf17f215b207dc01d0c7a18dc01780f31b861adc07d878b04560414222831b082a01941e286ad00e22ab4bdf959f039200a49de431b888a01941e28049312601c403e4105803a2894b2d8d850c6e01243f78065078a1adc3e8831b082a0a040248065078a0cec3568aad2b3e00a4a7d87cf2bd6145c0828a0f0b7a09d218dcdc30d5a624c556959f005200ac12495f90a12515caf587cf07c6201c1f8895522a2118c4d6831b13651f4600e804900ca0f146c286370fde596c3d6823f144a370c35686cf0f9e13dc52b8aa08f5b370c3569893155a567c01582492bf214243678a5707fa118c4db422b81e600bc31e822b003a28940248065078a0cec22286ad13fa1b3a115c0f3005e370c306801d0c7a012403283c506762894079802f1b861ab4367822b0f9e0db440882748e6f51043d684f68d8f0924200802b077e1eb4a20469380ca0f1432b91f7010508ae00e80f3005e18f403283c50d5a1b3c3e7822b2bd5114e18f9150845703cc017801d1b8618f431b80fb0f1601943438a57189503ee9148140805f007431b863d00ca0f1402480f30d5a12b425486c714be00bc07d822b1162185c400826b08a61e3c3e88977186a20fa229c63d01f6007407984ad0d8e01240328a5f0456185c1b284530fa20e8441f422b80ca0f1402486ad045625dc1d1c07100fd08ae03280492c6a090c8f8840882830a441a3845102460e8a07dc63d005e1b1c00e863701e61ab407d822b0f1e05044bb8693145a11aa349c63d26ba00722e5c8fd06fd050600e804900ca297c36384c5095a18dc1e28d852c6a090c3f184010282030405e95eb07625efa2bec51d2b5508ae00e80f30c7a00bc07d804900ca297c36384c50c6e0f146c2836706ca0a44b2e8347260a100420481410d260604c03414188121004284973f0342364cadf926c81f701240328a5f095212b41e28a7b144a2a7c53e9229100e57ac28b8bf30b8e47dc08081c92f7e0dfc22883a2805f03cc39b802f14fe183a017c01d0c6e172c31e878f0d5a1cdc4bb804900ca297c36384ad078a200c017846b10b226743fe822b2bd60dfc28d9544805f200c2e586ad0e6e25dc00e863d0092019452f8637078a03cc52d828d005e0d3c48495f92be60dfc349811913965e640f0402f803a03cc31e85cb0e6e115c4fa8a5b100618dc3c7804900ca297c26284a9095a0f146c285090afa03ec07c8129005e03fc4b381430a1605022bec01d0c7a0a342be4803803a18f4356873712ee01240328a5f095a0f14038883e8f272a2c8a8454592521512038c11b00e257cc8fb454588b21a1c284880324961e4c2a28d0c8f271c6c3c945cb8e6e00742e5863c8a8b15145dd480399ca339a39bc01d0c7a01240328a5f0d8e12a42568637078a03cc39b878f15861834307885b180a26743fe88030a1200bc11595eb288a0dfa561c01d0c6e1cdc3c786c710c227d446647378c7a019400e87371aaa183a39bc01d0c7a1b1c148836706d201240328a5f078a1cdc5614ae599960c6c6324ac38d8e27d491488cd97c21a1a39bc73701051a1e644919683cb333464d8c4f19961a1c0f248b38d5a555c36587e1116520b63a2851709051e7e46687f112fa258c3cf8982820b041440585cc8fa71f4c416883510762e12416cb4d105a2d3a556c56318892aae18092b522a12a863f89150952b0e5cba54a93a4fa48bc1254a8b86262c9a080c3470482091c0804a7d89521ab41358d930dee52d495c4a6b8c42120a529c22f32e642aa51ec5e30baa429a4fed73d04e9276e2fb90af0bbe42b24ead18d0baa463a4e2d27d25ca) (ReplayFast.packedGroup 6 0x194401481f70d6e08bc07d8801018a226c23283972d81031640086ad2aae25dc3258633079e571454a88b309520e3c235824b2a32094c28c80c50392171c10c810a85470a44151865101d60074ae9802903ee18cc180802a87ef423cc0c43f1b30a24ea1f5c663095d097e1e4825e87c70f042a540279062009a1eec14f119d096669b825887b748a454943cf8c6648621ddc4c127ed0dbe3bd8618862f0dbc18b43b18ac6515a1d5c4c913750e8e2618964871f0e3c33a438989ae1baa1bccd7d257d0db60458bcc86af013c30e4259833609621a8c04914e50cee1c08410866f205cc59432188c22fa218dc08b0e650c5e1bc875683b302540ec43018d5a56dc3e78b5701f50a8e00e95c501d507de148801d01d618cc35b8651005208bcae28b37051e5394c1e92a907f21bc4a67804f1dc660541518c0f0fd607dc8ed81c90f3a17342e488b5042e4f8a151c0eb003a18cc14795c510a61a7a0fbc0eb003a0a44ae28b3707f21bc46078a2503ed0a46075801d0c66574c328802905460a44adb802a8547007407586b70ca200a4117863305020a54a6795c505221f6c9808049064e2cdc34f87870f2a27e4c464291850200740758633052a571413b869e850319440148f5c84ef4fb45228293049509d6079815d17a23eaa0fbc0eb003a0a3c31985b52b8a231c32880292ba61ab49da84c104ee4d0ca728275319a07dc14042758ca200a4075801d2ba61ab49da84c104ee18cc35b822f0d6a25c414041f783ee05cc13a4281a2fe26ec8878f8d207e45a473d918300aa1c8a13bce8d236d09d60af8ec084d305cc9dd4241809249f45589447074201f211ec8b9069508be6a28e1c83f7511c6aa41f79e3240d40ae917883e30734bfc41e980920a4411f8a872f7d05b60248081187a4cfa0a0d27d245e31846bc40f39e623aa40ac8ec0805700ac89d8f190576441a015c02b1e1e0b1487d40eb80522aea017cd1f0df100ae15c82d11dfd00a600e86ad005237743278a8f005600bc19b836f166e249c180402f8c9e305c3ce86ad151e555c3198d85005e0c8c40082530d2e4fb43ac944713161d12017c6ad0c9e2a3c60b95570c6637746c294f9108e22ac424980b04d20a4c129851b184d00ae01495c5003900a635b8415005218f403283c5005e00ac3e687df003a3614416402b805e1304a7d4029803a18f4024802f18ba1adc014802b06e20db41b78d4509be206c9cd8e251b3a35dc1d581e906022762015c0290c7a019400e802f005603ac3ec87e508d235540b6846481d700ac014802f01d635ac01786ad2cfa11a2075c02f1ad6007431e8065078a00bc0158029098203acccc80f32522355491584652fd20dd4211842102824b7ccba89d1143245bc8bb85ab1032261a0a0c0651aaa1194211922b252216742cb87a12d0a0f3a079c049088a0e8a075c63d00ca0f1400e802f09821ab40cf402b805200bc62e80f303e2024c07587d924a200ac9b18140805700bc07580f303e200a426086ad0d9a00bc3ec801d0c7a5a8462e9251005601940fb82431542295c2c983dd0fe244ea075c02f1ad607c425a809101e600bc26086ad01d607ec36840eb805203ac01741fb83e203cc00e86370f1200ac014863d00ca00bc62e81f7048607ec1ef8a8122ed07ee04883bb0c4507de6aa804925764fe20f8c63d00ca0f1400e802f0982361435693252b3e067e2af855d2bd61b42079c8e5005d00a631e8065078a0074024802f18ba13046c286ad2a7a239452d828d320607dc90c94fb01e60a8c6b5832703c218dc3e6932529f21854c458745005200ac54d8a15033e62349fc81191049067e024802b04925e741c9819f03f607c4806815b1dcd03ce26086ad11ca4864aab89771ad618dc233828b01e505064a6896312be252c7a9900d1ebe06e480940eb98ba1304ccc884b26c6261c4b1894d1296403474b8f5f02b60f6c4a4895b033e49f432480eb0c3503ee4bb827481e736141b1838f25fa666400c898e805f007435680f30c7a012403283c5005e56dc07d8141047a2a54120828d045d0906356824b0dc24d0c95483eb0a125d5c1f194572ba108f600e95b70c2e0124bc38065078a361411e880b050209043a285172ca509061a887e10802109c13b423d803a56dc30b823d0522090211ec01d00925e1c0328d852e96092c370835100fa04a4b98851d06ae15f20a0c01d01e600bcadb80fb0456184c31e806502822db4024848300fe493cc5f4141803a03cc01795b7152503ee00e863d009203cc01797872b6e01941e28d85145603ec2848a93028208f4120880b039e0a043a28517316d0a0635687cf07620f8a120c0492f0e273c03283c50b9503ee07d801d0c7a00bc0798a2b088a56dc9158065078a00744e780492f0e47dc28489f50c1a2db458f8ad681f703cc01795b70c1a03ea11ec3510fc21db207dc0f3005e56dc4fa801d01e600bcadb863d2cb603ec51281f583ea454207dc0fb16922db441d8b6a81f703ec079802f2b6e48ba0facf2f057644720f2cc83103a3212082c4d927b903ee00e863d009203cc017978701f6111434940fb803a18f401780f300920934015824b06a201941e297871b0a1ab407d86d128821f3c5fc874481f7007401780f326865d2c31e80492f0e273c03283c5095203ec0bd89aa81f7007431e802f01e6)) (q (ReplayFast.packedGroup 6 0x4267d18240818301243198abf156249f40f440bd86b61b34357866080e3333c44e8071107a20ac6954071913a333c669882319a100ae084819e805303dc00e8305017a00a40a0804f031e007c3ef87e50f9a03dc00e8305255a05b409f863302ae609c060817528021d142c7822d00e22d64015897d079a1644610821c82af055c1a5413f809e1f7c3f287cd047e0f840608175247257ac09f416d80520504027801f0fbe1f943e680f7048e05b4060817528021d142c780f282db007c07b80290282091c319801d255a05b2123c7e5009e063c3ef87cd003a4ab411f83e1304e03040ba923904ea5184af58d68847f1e241a5414181ee007418281410179055e1878293148905060a08633003e00a43f280f7003a4ab40b692a9304e092c149846508425e5c13b80fb0b26055c13a4141803e00a407b801d060a4ab43f283e50fbe1f940a089c506964aa491c824a82831f9400e828102820f8433e9239279e2514337914a82830d2c7d1927d061e0d5489d4029805203dc00e83050282007a0b6c27706950506319801d255a18344fa827716d603ec3c9402981ee007400f8305255a050411f83e102da00a20a0c3052322465c0a08935165108fe182823f005300a48a8423fa55a0f6c1a540c1831e42540608503184203d20a2c17b028903de00f80f70c660a3c13b96c0843300e473e40f781ee0a4400f850f01ee007410c823f0d05086612980f7803e091c3f284c1003a0a8c1f082190d9a169c357828307c2116c07b8e3a8433007c15183e1304e091c00e92ad0a1e08fc153835901f616342c98211043203c4bcb8828854f007419483eb1c7508fe224828d047e632c19442a3803e0074956824506950a0e3148e611c750a063f287cd24a2231c0be856106ee30fa123c281048e007c12982830523169c34140f7849619ac3b280f68507143c94c87310d0608fe224845b047d0a06123845504a757b43414247803e091c00e825284eb2bcc578882115ed094e1f0824fa55a05b2123c01f003a4ab407e82459f46634c5584243a38617548e4419fa3221c0c8ca40fd93ea183444e40f3954a450a072c707229d02f68a89197005346d40148b2905c60b947bd40718e3e1c248ca402baad645aa00fd5c5003d00a638591b4803f01c400f81932835007e00f8029017a29e401540c5898212cc0cf40bd803e02f4014801d2fb601c4915867d003a5c7426086cb2ef61b3c31793cf0d62090c072836f090e019491c80c5128a4542072c597042e167a014c0bd003e116c014835300920a345e0938d27f100a605e86cb0c5e112422d9689003a1204a19802901e5031612983e901c902f634387d3017a48a407e40bd803a0314038801f017a49f426092290d921ac407283df0772109cbec82a7143e54d2121c6b10772109cbec83771f4a0cf2062c071098200743a195ed07b603120f4d2ff1aa901c600e80712fb61b2c31b889f03d108fe146822e83d31a1c0b6c60d01f501c691d807082831c0c38d915882131c7c362870722cd03f60a0835281e71214a91832881d70f645058095097102f6914922f24fa0124032824f08da1e243c884870e5a2aca03cc813101a0d94394878a80e301c43658637003e01e497287d307c901e6365863700f21e243e9407980e200748a88305128901c63658637003e0074af6807125ca14cc3418b8927a20f7c634860d17c101c636586370c5e007419396a92a4601e41b2878b171201c203cc01d0d960c9cb5495ed0c6e03cc062401f80f2007c6fc84891bf9007e03c86cb0c6e007400f84c12cfa06545e38743096e5004b7680bd088a0d4c0f4816c817b1b2c00e961f08122e2412180718cde46ba00fc07906a604242228071048e5efc05e801f048902f605e8a34803f04242228d4900f203f41a982472f7e0124365823f003e18dc44f801d2fb6094c5fa80eb091231ac5e886d884a7085c41c42478212114403c8353088a4cfc937410980f21b2c31b810906ca1e2c3e98245994a462a0fbc18d023a6122084c01d10260422085c83508a503f622a95ed06a503cec20878a80f3352424086cb0c6e5dec00e8079098259f40ca8bc70e8612dca0086b10b3a13c4b7680f3060a03f42288445042263c4a1983bf105e101a07ec4091712090c187915081e70654b3e84b7178e1b2c00e977d048e270c66340798d9618dc317801d00f212dca0080f3060a07dc2288445286603f40858049045f01c49ca41f7803a01e4c1581098d9618dc3c48b890d0d03f631489e10fc503ce03c86b10d9618dca0084b70c5e0074bbf84552bda03cc014897b064e091c1a39523061650cc24384f5270501e636586370c5e007436784ad01fa042444f84512fb61114a1989f50c1a01e403885450c521f8cb7997be80f301e4341410b803a5f6c3658637113e25148a882831072085c10c8bf512520f5465a8075092e2d1456641098d9618dc3c489f50c1a233207ec6cb0c6e0074bbf84552bda03cc4098789018903ce22a86cb06ca1e2c07983272d2610a406240f386ca0dd422a9275018b2e243414029847e0a2c31498df048a0424613401d818a00a435b8651045e1ab4aab801d0502012407e40eb81e609d45e88ff0818b031435680eb003a13049da40fb81f6209c5bf8823170503ee5b88b6d10422daa062c0eb0d5a0a8c1488977003a) (q (ReplayFast.packedGroup 6 0x3c8c91d8930827703ec54b810981f6451407d801d043a03ec8a28109075a03ec0148a5b22fe04eccad4109847e03ec08487f5005201ac12085eb22a6154c9b086ab21f9090e0359360848301ac3fa8817003a5de44098b82847f0eb407d8029003a45140cf813b043b03dca6b854122d504ee52d8e7d1f7a437401e911116ce45fc2378057043a45ac1628f2325622cc409d421da2222c5c1608f22828301ac38385df09ae1fd447388df0dca244446b86452692121c2518c9c81f7205c00e814109821d0c07d810883f70aec88741e9876e246a060c0c10051050608487070bbe1fd440b801d0c1a04fc6888431255a1b4c5f0410982820424014801d0e3e07a40fd82cd22ea3cb421b92b12096446c1d38b3f25022d2a0fdd0e722ea48ec1688f2c83d300740848b171e5a079615d911a832754dc17b82f32b6a4f2a084c029003a04240f28193046645d4a6b83e2832704240c941e5803a064c119919f22ea446c86c8f2d25622cc4a0b904b1fda052c1d3936d2a66422a0c9c01d21ce45d491d911b058a3cb2084c01d02122c5c0bad2f91e59042601483ad003a453c8738a5b018356d47de917d06a500a6084918f021200a4060817503261c243fa8535102e007458b916b086e0794b54852719a5079664897db1901030608488170d6e10540604193805204248a241758212050600e91948213042440b86b71a8a007c0f4817502823da20bac1e9003a00a408491a70e0e0b940b6c3051651042608488170d6e351400f816d02ea2c5c0f4819303ca0ae41658f6283272c5c85b81930fea1c1c26585df05ca07ec27088e711be24448fc86e91a0e503435581ab043a0b2c2b58e4e843b42dc73441fbab4e4e4a0f4c029102e1adc6a2801f02122c5c89d90c903770afc87c417582da042440b86b71a8a007c0ba81bb162e1fd438384cb0bbe138447388f703ca210c15c8f7483cb268c7b241bb898a2c5c3fa870703760b2c172916d180e578c81988df1e7647e49c98e768377177c86f90d32bc623ac421417580523dfc014810902da007438384cb0bbe13148a395e311be47e446b953b205a3cec738805513b905b608488170d6e351400f8029003a453c8738b1702af0b2c8ba410982123c9c01488170d6e351400f8109178645220a0c2b71eed04ce1709132821304246048132827f3444bed8cca826700a47868109005206f2084c01d0052205c35b8d45003e04cc08487f50e0e132c2ef81eb2192050474c813f05ca138424488e711be3bbc48888d70711050615d8f6309961c1c2ef84e111be235c473891109121fd440b801d027e0b949a486a12cfa0e24562413f96d62e0c40993d12fb64ab4b5495870816529459f8b4b10122ca45848b19061e0ccc1c3843d05d606ec6dd86428267205c35b8d45003e00a4099914917863c9a099c319003a00a440b86b71a8a007c08487072bbe13844738911026600a400e893526921aac5088efc826743244e98eec8213453c79680af859a439a014c01d0052535ca0b953d02f204244ea918f1f1e465473e91112082015417480ae821300a42628817003a1d0ca0b8b1729ae0c341d6801f021204cc8b782bf222904ce07d9175057e446a084c14b21a6437c87090e70aa61d22014c109003a00a409980f719fa3c5a099c109102e0c341d6801f1dd9042600e802901ee205c18683ad003e642a07ec4951d0d03de40b87e52cfa065422a977d30564fb45c44079892e46b2014c07900523c8a05ec7b904d100a603c8817061a0eb400f90dd0052321a03cc079003a02f407b8f2701f63cb205ec079102e0c341d6801f003a00a407b80fd234e1c1c26683192332438451480bc81fb436407dc7072e6503de40b97db101a4ab4b5493890e521f4c972832c805301e418683ad102e632401440af89b606e4a9d9665015d01e603c8817061a0eb4060c01f16c101e640b830d075a007c00e83192bbe01e4060870709c2238447388df204623dc46b990b1e2e3c9479387b90aa61fd451188410a5a16b2060d1a722ea467c7438f2d21ce1ee40b9803d0d1101e600e95df0632030427088df23f201e471f8e9d1e5a0154abb80d385d23bf203cc01d102e0c341d6801f0632577c06084e111be47e403c80412ea2052c16096d50632205c88d91150fea183468840c1803a205c18683ad003e1c1cb3a8f2c817b0104ba8402b9e52125c71f4029805200ac22a801d255a03f203cd0bb21ce3d9c9e68e6280571154014801d048900a600f8029003a01e43e997db0056260203cd22b003a007c014802b00f202f4306881e817b00ac1828319048614d4647883703c900a600e84550d965d0440692291711007e91d801f005201248cb868709120a549b9918a803f00a402480f7003a007c95680c1017a047409f87cd0fca063c84a80d32bd64ffa069c175069502f600f80290182012400e813f09821f943ef814101a60a5434b93730179034e0a0801f027e00a406080f7003a4ab408492a9304e15bc0f5801d01f616342c9821104ea00ac5bf8b35167e2dd45ad83cd16121d2c1c2813301a60d120a0c01f027e1f7c3f28029018203dc00e8305255a18cc317828100560d6c32d834b25522e0c5948b3516f62cfc37182ab0796443209fc01f0052030400e824e8213007400f92ad00520d2c060c0c102120a5452293ed03f5) (ReplayFast.packedGroup 6 0xb5e2448ab884eb09d40a082a7070e0b5a1dbc2bd1edd0e5e15e910e871f39ac1c4c497222d0e1e38b95e311c2154c265897f300216841699104870b1a844fd4359a09628848ba42758282154c15385d30e2e132c24495e311c2237c46b835904ea58fc52a427584ea443a1bbc15f2a263e621b6d0bb0c4e445a1acc2a702820af41ac835b892a39aa1acc7172bc6237c2a984cb06da0af424490bb221e446ca89812f2b72445a1aac7ed170103d632780f5090d0d16169916a867b0b3c86e4333aa8a298ca398850863321842118858860313cc27a814685e751bc48d42e3857a3bf216bc2ab0e2e050426582d51e4a154caf188e104ea3bf2155c2d51e450a9e15e91108547392c0888e5e8527044c7e042918c122daa141c03908250a060888ad884ef52144c4427592fe1682134c2bb2255094e534868481eb22fcbf180f4849f18243ee84a6828b070c1d78144848f154c2e887bd0af509163429469273d08fe0b18b8c84572d8cb98421d85a62cec8b54219a346189c8704141a31e05046384213835a4b020a0d149234a463c10e8141323507f629d8b5a83d30b54793419f85ca57320afc04512310506a4882cf21c104fe38b81098c1e29245b540fb9a0e221418d40f786ea04aa047c08f231e08ac07d808f01ee3cdc8aa82bb224d03de07d8029102e067c2fb815f0e0e03dc30a814081ef042409f80f682bf042404780fb033e03dc0148817003a459438f843b02be04fe014813e8213023c07d819f0052205c00e91a70e0e0864234894b169503ee0478029102e07a42608109246a08fc8548ff501f645bc21c94ed215245bc0b1953d1d22043c828821303fa42a40d581ad1f3e654c48d91b884272294444821329d243ba11fc109045754f4047821d892a3a02084c08f231e023c0cf801d03d2087440b8029021245bc21c85f71e4e469c0b382390ae223a401f88a91fce5f94bc6421d811e00a400e909d043245bc21c85f71e4e469c7d38571047200e44748e811152296c068978c8433007404781e9005242747938e05234e411412c814f1fce00fc2b841e9811e463c07bc08f0052205c1158613003a03dc8d3419f8052023c84e413f944e60ca047c13f03d2023c014801d102e185411f413f843213040f485e3011e00748ca87f509ae04fc91a8fe3320253b4820413f902e00a430a808f03d2205c01485e3043200748ca87f5043a45ac21c84c1027e067c122809301822dc2122cf2302ce3e3c1228e7d2e4e5e0a10ec01d232a135c6fe82591fc664040849040843307a4047821d22d610e401488170c26178c00e9195047e1fd409f8219098a53a488882bf21b909160db96f128722b0210ec029102e184c0f4808f003a087411fc5e3102e45148ca870908761fd409f421d8052205c30981e90bc6023c00e821d047e1fd48ca423f902e04fc6888431255a5aa45f08c2d064d087601488170c2607a42f1808f003a46548c687f509ae0864262976b0e863f8c0b29901182206148204219803a463440b861322223c8c0b480890aa6465426b87f50bc6205c355821d14b639f410c94db277621c441a8867153a5f6c527421d89ae3e3c0db82e9183907a604780292131057e2348b4a818360ac40687a70971023e014808f0e3e030207dc61503d1023e014808f0183205c30a80fa811f023c0608029003a1c1c0af41e9898219da0afc4c11e5a428ca9e8e87246a3fb4a2694ed2095023e01488170c26023c07d414188d2252c66540fb8bbe2daa047c029102e184c060801d0e0e132c2ef88171e5a467c85184c52a7a154ca928e8701421d0c88d804b02961ea40478fed12e622f4218810f2659031e03587f50996177c0f440c1818e03ec06084cb0bbe00740af914f0fea1224270914311be01ac0a0415f8996177c0148817003a296c0af87f5098208720f4c8df0283050437288d705be19145d585b3090d057e8518e171d0e00e40af9750818f1c1c06380fb8052030407d823f03d1090684682c520e508fe3fa84c10bbe00a440b821d803a1d0cc8641e98bbe007426590a31f32385c27081b70d72057e0b3816122ea09647f641098c2a60ca07dc7070e320304014801d21463e648a791ad036e03ec8ba8167275e3a1c16b972721cd03ee00e87e52b8a59d2060c029102e184c06085df01ef1c1c5b540c18182031e00e914f14b603f2060c029003a030426590a31f32467caf181b702d21ae2060c0290e3200748518f99229e467c8d68489036e05a48c493af1d0e0a6c63b8001006e50f40869858805303ec8c780fb005203dc9588f270052030407b88d12fde031c084815f01f604ec8a4415f89824e8a07bc0fb018203dca6b8f2681ef03ec014801d01ee04ec8b791a7208a45243838a5b222a3a041d3848b167e07a48c140f781f603dc09dc2bb222903de060801d01ee03ec8a440c181f6463c01480fb01824ac4793813b22de057c168914882bf296cae18e810916460a09dd2b11e4e445415d8e050d6e35148a481930275030607d918f01f60074060916f2bbe469c18c9199208a1ee42ab815f222a15fcb1888ec818303ec58b8f2701f60074060871f2bbe0c648cc90452bd205747f3818d15e1030607d911501f6030409dc2c121c1030635b8d4501f645240148a5b018104260be997f0d2a5404286876727fd03ee08480fb0276)))) (q (q (ReplayFast.packedGroup 6 0x36e28085e501b5055617980c502aa0de47148489233a461c8d980650ab659ac2fe8e130926120c24291ab0a3a145c10f437987d2031430182f30e2e0554a03848905aa3c947908d5b1aba3a742ad80652cd6124c7949513090a3cb4b36865305ca322c8fb85491741087e329864d043d0a262498fe8843f117c1bc932b2c81055610f82f3018a05548d9856f2cbe14242448603230e0aac144415587d2087c06286030ade142417987170bca338c2808154880360eccbd42898bca338a10fc0c5051245441798401023a180c0c68459043e073c0e4983b1bbe2af4a578c2488030a248a682891df10f96244935323150a2614483e923650a2617983e5018a0a24208860308b260ecb19811d031a087c0e78447039252bc032804708024672208c2d50c061164c1d811d031a087cc8a81cf088e0724a578065008e3c94200d573049e28040414289818a0f9417984010ade0474301818d08b2087c0e7983b088e0a24b1944018ade031408e860307ca063422c821f039e60ec22382f308020a24c8a44018ade031408e860307ca063422c821f039e60ec22384010513019414485c310bd10061798717018a180c1f2818d0912534481f815d0bca302a1f2c3e5236610041f2c0c50c060bcc1f2841b22e50f96062860305e610f4244841105a20f94799443d818a180c179841b8e2e104608e8ad90a922daa1f2c70b0e3a3d34a898f4885e74514153c2f3054e48ec022899714ba45aa1e3c4832c421b6a1b0d37308fe298c402844d0d22217a153c2a723250bce179914484d355141348a6285e72a5c7914289808e047410f81c9295e5a34078875d16ed09a628e851703871934329845f0d160f1a0dfc5011fc505f679182d504d10316079953d018905062448a82818b031478682f3018a03cc00e86b7028235140df84c11e5e35747968f2717b218243ec870b0bb2052c0c7817d1d4e3afc05d828903863c8428a851f1a010a264858e9c837f0314079801d02820bcc7968f271e4a1c2c0df8509174e29bc5368f251bb627920dfcf27270e0474023870b1aba3a7424482e51e42301cc2c8ebf051206fa179c0c51596050679180c581e61adc1b08d45018a05040e18abd01e61adc1b08d45018a05040e1825b891207ea0e1c05f211e5fd20a0c361184a03cc0a08361003a070c64489e702750506062836101e6309400e93870a12577c0e1814116b6246c179952f320e09745789751040e14fc56c40c581e61adc1b08d4504b6130406291510c121f64b908c25131a063c8a491d9205a415c7e940c582760d84079801d0d6e351412d83e508221c2c0624411a36a385c5ec819505a245d21f2c36101e6096c00e81c30276031600e86b71a8a30a416688e111be21cc1f280c50296063c0ca8099007e0b447ed43e5803e43a2062c48909821adc6a286090fb23efc6be9721018a0f9480e8f672b52434a12dc36104b610448a491471efe37842448d5322863f4c023811d30b20f2c14490c9008206fc774902c837f047402381be8823096c612836084b704ec1b080f304b610442448047023a0b3415d89d30796443a12dc25b08230aec8898d531f91096e00e81c309961adc6a285d918520b3446f91f913a6007c4eb8c050666096cba8800105a2485c7c541c38e161c748d641bf925e62ec0e181bf17d90d8654b9144867b0cf44ff916c867b05cc6374333866645b40ad9042866705cc65b425babbe3e648d6904b234e467c81e871d03721ae4af141418912460c8c291811fc21c7451b40f381e604fc8a64109a59a480a079c13f067a4514079810902be0872084c109027e451c0a0833d0666451483f85d901e63dfc10e808b036e096c0f0902d0ab23094a899163229e27b4158425bac0a0872084c333027e03cc8a2856f043a451412d810880b713642eb85532b96016c47686a32c75016e0db85532b9605ac47688f523f2235cb1d88a92856016405685b10d4a080402d951b08360d82199c13f228a087409f833d228a1044c0083331579104655e8c25292211dc864433d827e3c34208813f043a04fc19e8410886f0b2487c433d957a3094a48949e84b71c3c19e825a882304fc8a2433daa26452a10ec4951ce104fe09f856f043a09b41d1833d033a5074ad0433d843a45cc15c911885571c2c38e91b12a2646aa10ec13f043a0aac19e84112cb21254214ce6b082b0b0c731441385a60ff2208c33d043a12541a2c2d31ced0cf609f82ab067a0d12201c06b0c9e2eac24386f9085e5eca19ed6590679100616991768557087415582d513810fee1648fc887d30b54797421d843a04fc0fc90b707d259640a084cb246a1764aa7815511d222a41fd895107fb0af488243fb857a41ca1fcc48915d63c821f5d08f1bf10f3e0c48561079d0fa609f97c307c50f960ca86092ae61f7422c885d27a2100caad821f085e5b24aa28f21059a436a1f1c2cf05aa3bb21f0c0bf303e0fc210ec13f043a0aaa0f3c1e71f490f6617096c28633178418c43d5955222021e7cfa5079b5214b92979883cf158404a804f030652140f343cb852a61621c3c37d11a504fe0a0813f232658448c98489230e0e1c7cb815f04d90e1e2449187233a174c24991ab2a2646c46de88df23f2485c0068974863316546de427585c244e2016c319005904fe09f82bd222504fe1538275027d) (q (ReplayFast.packedGroup 6 0x58a486d42fd87d648ecc00962b29662492015c9c10056125407ed9671cc503d616d8e84805700ac4e08495195102de08a9430805702dc26e8cdb01fa00ac07a8e3f1dfa3a7402a82fd1e5a0ba4abb91f911be08e4c118f2f31223ca217ec0f51d3a12247908e3f1aba137407e834f009e00747958d351d7e025405f979903024e0ccb1859b0c96291c31a95b50eaa29d207ac0fd068e03d4735825d316a65c207ac16929b600e44388571092e47e41c78d3d279a0b7cc3c911c8057137466d80b701fa1224027835b1dfa3c84035802b1e5a133446586ab1e5662d4794982311be03d41eb8ebe81eb054cc01936e80571224790806b01fa07ac1a7804f05f600ac17e8403030203d21adc4dd19b602dc07e834711961374a5098b52b410d1e26e84951cd63a1c00e825c81fb15bc07e8e3f1db25dfc22a92a70f460d6cb5283af32c503f61a383e901fa396a1f4c4dd08aa4a9c1d2835b092a39ac7218e53099e05741648e85003a30147438e890d56169439e435b891215bc26e835b1eb90ebe14798b5307a61ec3f3435b809e0254bac80bf2f320ebc9c18db523b50d1e24483471cb639ecbbf8455254e1e8c0c94347868e03f683980fd316a0d6a1ebca7108da59421a3d77f08aa4a9c3d1819312f20a3cb954193ab865a94a8340fd892e427a05bc9c10ade064c0f58b2d09ba336c05b80fd1c8e3f2401c83e90ae2125c4658fef1fd210047f540fd899a15bc0f58b2d007e655c2b887050dfe0d1c1c780fd1d126244741438f9f2a62447cd4347814a12544ac8e8908023a0a05bc0b7083213741c78e6b068e3a1a1c7c4dd01fa3e647b78347803a0e3a07ec5ed021e4b6c218952710ea21bc43891f9007e015469e80d5a75201da05bc48907d6035407e8fe11fda01ac9a682fb016e0f5c99981d131be113c19340fd81aa15bc0f58b2d0912137401f80fd003a0bec2038e7b269a2eac1fb81d7089e0d1c7408a032e7d101ea938877114e17b4244840724051046be7841081ab15bc0f58b2d0bda122426e81a101aa106624a8e4681ab549c43a8877111623cc06a801d05f61064203c1ab1756101c8874419aa4e21dc45385a92406394a203cbab0592461a06ac03f1d0e412c08780bb2f024b6c06a87b12c89064e0c989c087cb42841e6c2c920e50d6e16490a08327137466d819306b60e3e24a825d85923a120c9c56f04ba0f340c98b2d080d064e0bd819308220e3c0b7996f1c8d0e3e1c783e507d11046ae28633051e61521f2d52710e6238439e887123f21aac266808907ca3a2474187db0e0a57a44e3853918350f969e68c94879b137400e84891d0e428c7f6918908aa549cae188711f3247e469e82df092e292c8d6425d8ade09741e6840707ca0d6a203ce5b26ca21cc470873d092e429484f84018fb657121f2c19307d2549c43891f907ca394c9e68f5887d33d44a618e4687cb155c20c9526832712241f58192879b137400e80fc876f0d3cbac8181072e344c63693e9075e1f842034397869e18fa1bcc3cd31390db6284817f2c9d0d86531806518850d7616290f886ab42dc565433785a2335a179c01d1e590a9e15b8f66834712248c0416d9e4a0aec88941558c8a03bebc88efc81cb0b347b340db85c20b9478340c5a81230e4077402982da055400e80c50052501c06d85fd228a039415340db82aa54f40b68f0d05e60554062816d003a03940aa801d018a00a4a0381a3060a0bcc0b6914f228e43e449a84cd0e7a036c3558a1311c23f4c46489d72059068e0b68f0d05e60554062816d003a03940b680c5102e055401482f3034600748a791472192133406d80412ea23f4c0ae8aae854f0c1449a85f1191505b606282a70e3e05540149407003a05b216bc2bb1ee107f663093ed245e48a4ac841bf8efe189c68c415583fa45340fe8155037e09a655e821fa92230920dfc1bf2cb603140aa81bf03fa42dc9338713102e1fb489d90c9320a3f4c3a6852883fb06fc85b8155018a1c7c0fe821f04c758f4872421f82aa031438f81bf216e087c0fed80103f9087e0aa80c5037e087c131815f043e0eda131c71f216e205c12a940713ea1834b2d8817066e1fb4687425589123e3210fc71f014a07d40b69513025e2dd415e836c82db24d40b641fd902e0cdc1aa41f589120e5a0dfc1bf229a06fc12a41c38a2a34220dfc15503f205f40248489230e584c14a937282fb07e4b1b4155a28a464c0be90b7018a1c548c681c30a1206fcb2d8154838764140be4155902e45ac3f687b719ed048e3f683b30fcd0316062915102aa42dc1798c8d07ca14248d08fef0a022d6c3858717055600748da411b85c20b9489840c5818a180c0aa80450386225c03283c506c203140aa81c300ca0f1444b8603008a298caa380810246046c13182a12f7e117c402951083870bcc0aa90b7018a6414301804505ae142455e8d7f0912070c8c4870b03fa2daa0e1c91508fe0dd40e7929520360d720aac1f503860bcc0aa86b71a8a031455e82691849070e062815505e61adc6a2821f04d22b2c10f815505e6070c062426980ca0f143018268838701941e286030d6e351453184830a3a145c0e182bb10d5096e24991ac843f0bcc2448f2104b60bca0aac155229a055417980c51e1a454455e8065078a180c6ef8c252a8a298c28e85170ca6193422f840124bd) (ReplayFast.packedGroup 6 0x105683f8f7f0be6576447488a90016011491a948f1fa6105481644798986002c4d0847889eb061c2ce44ef878e113e1718f0c878f002c1e38b3b09dd01f6146804900fa04a41468a5b06ce0d9422789de89df3cb40e799150016298c3228a5b15123a74aec88e71222034cae643c7801613bc0328ca101220114b0292350e5e0f1a277c355322a0f5e26194e886ab12241eb43259ece55a47c541cf8016137401484ef00ca0f1418684df0bfa0d5414d8a630ca62ad422481cf201210b4192435586aa002a117c28d00920c3426f95ed2ee208ba279c375156d13be00590b7322900ae28081110056315a25bc3790475086e22a821b031a04740e784b727b50b9e17380aa89db06b4c1444c982c256ba25bc0231411004e28083410222004a25ac7d90c12165a258c06509065884b2e96d6895f059446f91f902221404258891d000212ba258c16511be47e447088890222140411d891d001212be90b913a894f38cc90b44a38e16450a24bc44f3131125663d95fa866b1df42a742b18bca17cc76e400b892a002c735408d82a60232005c497057a002a046c4cd0d46023419a82b1035e4dba03ac075158d127637684b8892f584424a84972476002c4cd8e62892f12540058a431c7d119e08a84668917444c15c916c88ff3ee415c976b211911de91a948f0a9911b632793a11d1614821c6c0b1002e0e32233c1131f851196276959c88c718ac276869488a7075c48d444da3ba53020c1c3c90fb63154adb41358ac2060c3f4400f874e06b435582e90cda21f444988af001e04d2223d5c50fb2007a222c30b06ea04ac2a1409b8096026a21ec2f72a290efe0e783be88371ddc25841bb837644ea0dec1bd219110660ca97148017002c24a8e7f083254e426194e91966398a20cc495001639fca508e3f083239ac1608e63058a5eb473b44199c7e097612e8e6a882b06b44d243b1876218aa1ebc3d721b510260d6943b28f1101e01e803b1f8d101602598048807024c41985172b3910060ca84550bfa53221ffc6bf20d50fde164911a87d31c1487143c9a7a25b543ed8404843b167c1e292fc8017002c10e43b9884a03aa0f8d70903e1031e11c8707018d0ebe45f85210ad2050a079c4dd01e5051e0b5814700b50d1e8fc8346871f21cc44997c729b10e2663d81fe86f300240554347836e0d1c191435bb1a2215a1acc7db12a610221a3c49d2abd0a4e08a829284bf0ffc1c9822481d70ee43d580ea83e30734058802303b6159cb3b98f112721cec0f841478f6a1c4c4d4406faf5200aea34942c8027059436b993c801700ac26e8cdb00de12540058e6b00263a1491d8b171cc60afc73b4013858e39dcc0084148017133426e8e5b0016654c7358e7b0d56246c0d580131ca6054c9b788ed04be3a14a92804b028d097e26e99531cf6246c0d584cd1cd61aac7298e5b02a64dbc47685ed144239dccae814798ae391a009c00b1cd6004c74284c5247602847318185057e191a009ce6b00260b1c32340139cd606149d98414801739ac72d8e43099a1aac0058557035a054c336887d1126232400881368017396c721800b1d0a0ba4355808b0bda394c5488e4702ca051c73b825f1d02154c0db88f92c76526481188af1146004cb77820107920ad212fce4700163a1426284891cf634ec2b7825f0e0e1c147448e830c561424adf425f85d21334b2388e111be22248fc8e34828f394c0058e85098a0ba435585ed030a22dc0518e630452051c7408553036e23e4b1d9023115e228c46f96ef2e1e0ad410082390ea6097a0a3c2e90d56159c53b814703560e94716866c80170ba435585ed099a1bfcaec82c71832238446f8e771ca622bc8fc8323030a02ac3368e81001606acbde952085631a8c2ab84cd2bb20ac447088df08e611c481193710afe01e692d87bb0f661c92037c02b09ba336c03c84951d0e0074742806f068e0d3673b82c71cd50d1ec00842880df390c72d83471ca601bc73184dd003a26bc7424347891239ec26e801d1d0a3064699870f00a628ec741406f89ba00747428e6b00de0b1c73b406f89ba00747428e6b0d4e01347218e5b091239ec0488185116e12a4a50806f1d020de41918e4711da6642191c5532c750bf6163911680df12ac147864f0c963944aab806f151e1bcc2438323100e145cc46834d0e890406163908c80df159c011802500de4c0453b81470492109c080407980f23a1cb1484dd0e4101e626e8079068e0e3c24482fd06b217b4035962912365d7488d81ab20960b0c8d8952500963fb4b21920285fb122426e82fd06b3443c16183ae85fb0e3cb14911b234e0b0c8d884c501420d6c17e434780f20d64a5b94cb002e57f4492834686b301e426e83590712123c1d74347a2360d1c8d843afa3120074b15438986b24ac41d782fb13de0b0c1c443d78586443a1d7d1892236577c825846f00ae24949cc995d1fd90d6623d962922360d64161962a86b358a488d8347962e0bf615f917480f30bf42448347071e12242f6923b2766052c03c962b075e027c8c4806b12365d740d5904b0c4a04547f681ff032e22948118358875f122402699692c52541cc08965108da4784126438fa14658a4c844079a76648ec244962b00f2027c88d91a72146639c1add95d030a24f47f6407989ba0d4cb14807885fb122c17e8347a1ce))) (q (ReplayFast.packedGroup 6 0x5004b3e402781de07ac54486631dda6454267802b0d6e002c79284e11832238447188e91d7e408c44488db11520d84aa28ba7165a3a9c2898583120e5c3c0888555040a009c2a74125801600aca9e991500ca357435b8d4509821f640ec8f271dfa0afc1dd99551e2e1abc3189545024a096492a821c8437002c032802b0d6e351402389eb286a61620c1c00b0536019401586b71a8a5514242851d0a2e193422e837f0f0e1a7c17883b481df03bc1ff81ce81df073c07784dd001600a40c1821a85231184a60983b0739086e10d84dd0056007497c821b04ab1c14c9a421b89ba00ac00e83e921cd03be0e780ef09ba002c0148183b192642a077c4dd0056007412d81cf0436095426e80ef030618345b5418381de060c020829083071374005802908c200ac26786b71a8a0074ba8814b2982060c199833d1b224d54497429192fe437c87087cb0d5642ea12acaa30082133c160825505225d440a584dd001600a4015801d3216447422a87e507925df4b468b888523124c1d442558522176488a421b839e095426e800b0052133c55182c132160a248898dcf2bd2086c7e4428985120b042f291128513179486f4255839e00acb9d990a845f0afc78b421f89ba00ac00e8f2d0e0a3ca20e7c1cf0432087c0058065090a194c1e2802b0d6e351426e802905362ad4224832e843f00ac005953d1db10866005802b2a7a2b2a0e7c00b005654f4c8a40f383026212015c02b039e03ccb0441d9890a5acc24141cf805645340058489230e01949ad802b21ca00acb0680f38056002c244918701e6057c7cb40f38056137400581cf061a00a485085f30912461c15584cf09c200ac26e800b039e0c3401490a10be612248c382ab11c2237c474888923f222a40798c19209207648d88219234a06dc2a98385064508662b7802b09ba002c0e7830d005242842f982190912461c155856706da087c8b981852eb23facb2f81651801087eafd89510356537c7f541d98056073c00584dd061a00a48508489230e0aac60c90490632341c90b91a50356000400494df04763faa079c02b09ba002c0e7830d005242842f9821907464674b2c917301e6084c4a8904903b23faa10cc02b04c6073e015800b008a45340e7872f2c65073e0159612833702541f04141801641fc52d8f60805700ac16a800b0336050410f819b02824d74005419b8056051e04b8a1a828300ac244926a80b7130c0a0402b80b600ac07941418ac213d202dc05b0336050400580450e5e296c12a41418336016c015821900164ecc0a58a5b008a1cbc1d5829b039e05043898329065e0b7c2188147321217840db94770401051e005829b06520cbc20f94c11c3608ba0a0c1cf001653a426180450e5e051c00594e90986011439795fd136a062c0a042198336016c00580450e5e0d520e7c00b008a1cbcc8d419f892e0cba0cdc19b00b505560aa96508337002c244990f29223c820a3c4890016296cc848f8d1be637dc8c08475028e245c8b4405b8512016a092c18903363afc7fc8ea680b700ac5658c25078e002c0cf81a309ba183c0058a4912e6296c092812f16d230548059585043206dc58381e1039e245c38787131c0e382c02d9170839f154c27088e111be408c44491f92856572c00080090b42124c11d8fcd32ba45c20cfc00b008a57f4046800b008a57f424990e305b245c2092c4cb099e3e4a077c5e50bb24662046c351276500ae1fc802b039e13740058029024a11e42f2808d033e12241f58f7d09121c5c0058f212a263cb4b2884cd2bb21914473891101dd07d60058ed902be64220cfc479011a002c786815f1579023626e800b005217942d1843f0e2e0f8c20a81f500ca544c2428645033e0ddc26695d905a6239c48897912bb2238444988df1ae6002c48f808d1eb1067e26782bd2a9e239c488819f2235105600599091ec20194a8984cf090a428caa7864508290f8e005991529220f8a21fc00b0bca12248a180652a2612148a786452bb2239c488843e88f3137400580291e4a451c3eb848923020194a89815f090a467c7c886452bb2105646c819e87f300ac1448c2485fb44ec16390f88513124c57c41a3a7660a340228091187a0d440428bc132ba03e2015c3f9039e00ac0058a5b051252440d182fd32121054ab589173122095423a84890e26462a23acc1932310a260d1800b09ba105414489170b7d0a262f2800b14b62dcccae847505122c1223ac00b051a1c3c3899895235d0a2614484cf09c223848118c5717b5105600593b307820d420d1c00b15fa52440d142fd80164ecc02295fd06a100ae1fc82fd082a002c022872f0912436c23c990908ea45a448b995d207e00ac7f044798016011439795fd08f255aa277c2c31f9111e600580450e5e11d61638489221d105600583f9008a0bf439781cf03450bf61fc81cf15fa105400582fd092645c484f90e3122e6574823802b1fd1105600580452bfa2bf409782fd22e2434c2f2862716d2180c3f691770f6a2de217ec49305f9010e280993e8057010c01543f98912002c52d81cf1e4a3a7479084cf0bca2b2ca898f2d14c61a8c37f95d90c8a239c48880d30dcd0e5e0c0839684370c3426f80470435073e0e783c7af86002a0e7c1cf07f2002a0e7c1cf078e13bc20a8475229d105623c800b128e1054209d6590825) (q (ReplayFast.packedGroup 6 0x23240d784ff09fa496c3cd86a90e49076604182190912009c1f581fb00560764470887305760cdc4f1821d84b23f220ecc1fb03b2020a10dcaa301060b3410c41fb843213740058083061a00a449541559e42239c488815482af25bc78b4125a47600aa077c1570015020e612800b14b6009e582800f8056002c01380830912003c26e801d29224622070c4dd0056007412d408389ba00ac00e825b001f002c013808301c2524424481fb0016009c007826881c3002c0138083052a00ac31980ef03d6012410d941b04960384013802b010618cc00582950092093411689cf024903861e5839301c204a407f95448437002c0138083292264520ecc5f31b7906ee88782b922d1020e249800f010628148a54083801e03bc267802b0106124c8a58f2923361c2cb238c1903762a4482341bb814a003c26e802b003a24d407780af099e002c47088df111247e4abb80ad000200240d681bb17e2410c11d8fa8837723a445488e1111205d411d8fd31f920ae47ed4175a28e3f944a8916c815f07ac2f687d68107003c005849322963ca459d8250801f009c077800b005654f4057800f2e4e059c31994e5051a533c98089cf166e57140f58049014a1adc6a28083316a5e140ba83cb04361a7cb8f94ff0cf25cbc3bc83270eaa60842f980d1179505d6013800b0056003c31996af045a273c146812589ba0074b804083804e03bc005802b2a7a02bc007972702ce0a3431993432d624c0459b95c5091207ac02484cf014a137400e92a9064e0b7c27998d1024a04a41338239079656dc8c5400f815e00ac013800b2a7a03bc24484cf014a137400e800f02ce124c8c2919b00ca2d14092873d010646ba0b3c1eb00561adc6a2800b02d2059c3408aef1c020edc8b6412591c2237c43991f912860262007c0af005603bc26084931c1a445c092825922e204d40b3800f208d049626e802b003a445c0058489230a01940f58027058a50dc258917081df03bcc8480270016524461d40ef89ba00ac0058029004e00743a8935d3259037623f9072815f00ac00584dd003a009c3a8923b1595020e005802726d200ac14680a509ba0074194832f08960372013c08309ba00ac00e80272ce9020e005802b2a7a009c26e82f2804f1374092808301de07ac30780af004e1c2c1568489014a00ac00e800b12c2452425181b707860d1c0328007001a00444f488872c3208ec0f085131fa6310c2434125824a009c38580af03790496013870b0e0e02bc8a88705091200ac35b8d4500163784251914b1e1a1314aa285170c5502be09280af01de05d41608041037653644388347222906ee057817501060b048894175824a02bc041802701de437c87083c3068e001c43894d8824b02bc09282c1004e1c1c88e80ef004e1c1404180af024a002c01584cf0582445c02084890d6e35148898289221e373ca6c806510e221d4aa2848523f247d446d85130a3a145c3268653125a11740c19025100a0d841da86670efa0444280854e824b02bc005802b004e1c1c38284890d6e351487190db21d237040329545090a147428b864d0ca611740c18805076a1a34adb990a815f002c015953d01de07ac04182b109ba009c38380a51e4a3bb4797821f322a0194057860f1e4e06dc1e18347000e003400889e9110e586411d81e10a263a9ca09848718be193411840af80160194015953d1aba1adc6a28efd2a8a121428e85170c9a194c22e8183100a0ed434695b7045d020e013870b010606f40574083815e049401584c1004e1c1c07784890d6e351400585f301060b040208255222a443c6e7911d26ea0194812990b08c6120a041c0af024a009c38280ef091207ac052800b21c2438c86d90bb036e0a6c032866d10fa220443988a713c63f1c0238083021a04641ee81ff203a052c5184157808a560c0dd4125824a02bc013870b0379049605780270e0e1c1401586b71a8a002c0928065078a055c160825503b244720abc00b00ca0f1401586b71a8a438c0ec90e8824b02bc2448bdf21b502be057802b2a7a002a057c0270e163c3405780270e0e1c140778f29024a3cba057c02b001654f47764027815e087401382ab02ea087407784dd00560074005919f1e5a439c60c8045209603340ab40af843a009c05782aa82eb0bc40ba80af843a1374015801d015d0bc610e8027055700ac26e801d229d0876155821d05e2009c0778323165603bc199800b008a009c267802b0be60adc8898c192c8e40940668361095e3f22199c48914190c8e015800b228e3c3460c8045205a03340dd42f1804e03bc015800b1dda437c8648045183240740668c72843b05d410e82c1004e0b2e16690f8843b08740bac02702ea0bc41654319846200d2178c00b00ca009caa2848528e62944048804508ee00d2165c48900163c848a180452b060b2c8b44175804e002c77690c9008a560c63940278056137400e802721ce1374015801d001654f40ba4027804e0aae07784cf043a010416089c9222603bc2f9804101de133c015975102c2373c1558fc8843b03bc24484cf0016436c2f984e111c221cc4f18fc7043a437c60c836120390aae12c990a843b237c8fc80ef217619b40d581ad1f4a4072013c02b01de002ca9e8eed043264546ae86b71a8a137401381251e5e023caa28efd0a2e0afc9ff8f170c62) (ReplayFast.packedGroup 6 0x344564435f9c8e044456481b7035a395211fc4cd246a061c11f9583003648cca6a81ab074a059c00784db0d560ba41148e2d015908fe0f58127030e0d440b3835f047e09521afc4c306be1d943b597a2899b136c91a822f04aa0ac410d942f029a132e29d8408845f0454088822e847f044411f44afa62a124a251c3c103d606b457d8c1f1645125e15b8326892754f4244c2ad090b059c23fc2c3001d07d60db81f482a310d40d681511992341a23cc2d3055911de15e800e88eb12348a14463864e115e0b382b7001d0f560db83d52cc5112ea9c930d27491126246910e887f0a3c024935d2422483cb8d84eb00c617fc17a98a70f0a5bfa212c3c91e490e767868f2b1e4e0e7479743df97120f7c8bb44198c0a595220ad35d3249100ec878f2a87ff17e461543f9808e5514531806526e64d3c96a83e9ac1e18a21e5d54514c6588496a852487935c0c04143598fca130422b94b107920d621dac3b507964bec01543e3891e46021e5cf25076b0ed41e58ed887c317e42ba85c118550f4683582cf21410f2e97d80ae878f15d4615876324aa002a1e1d92b212d0eee031806112650ed6952923101050eae1c28e3e8753059c1d1c2bf001d002e00585c6873b0b943518882870b123c79043078c0e617418383d10441000e0018a5881cf000c0734377800631621b6c0031d690d86001955c86ab000c82a4351800645aa1a3c0031c550cf600190f08667000c895432780064512191c0031e690bce00191c085e3000c8e242d7800646fa166c00323950b2e0018e908563000c73e42ad8006464a155c00322fd0a9e001918e8513000c8cb42698006464212dc0031f1d09560018fe284a3000c6fd424d800637f2125c0031f9508e60018ff4845f000c724422d8006465210fc0032105086e00190408433000c81341fb8006414a0fac00320a1079600191c683b3000c73641cf800644920e4c003223d06ee0019126835f000c6e94183800639ca0b3c00321b9057e00190cc82af000c85f4155800643b20a0c0031de104960018fa081df13049da85052075039624c8e5a81c33ca424c8e3e815f000c84c408380063c8a02fd19b005b126473f402b80064632007c0032221002e18385c4800f17e425d855b2c9617140e492c30a46106462d945a8007002c01684dd00560074003800314b607948a740038912001c001800f09ba00ac00e800b1e5a0ddc8c4402d800e1374015801d001e3e62003c02d000e0394057805f057636f416688e1000e21cc4f180030056002c85d8fc90c660a54370833680bf001c041800b00060384b28864d005a296c015914721f2017c8a48d531fa6011cb1c8633052a1b84063c2c52275017e005808314b643e435580e500060384b2886530c9a567402f83c5001e00ac35b8d4500e6055428e85170e0e4544077895d052a5b0406387870e8a5004a32837f0f8e1ffc2b287af084a2eaa077c00b0106296c0ab90f881c3001c005808314b6122404b8a16818f002c001829500561e0cb60402d800e003c00580ef05760384015800701de020c072802d024a0aec0058a5b018e45443ec95c5000500b607786ab0106001c072848907d6002c52d8093000600ac35b8d4502825944ace82bb0c9a4524201851d0a2e1fdc3ef81550e0e45443c185fb00590556005808314b6000c2f996510ca61914003848907d6017c266802b0d6e351427088e111ce21cc48889e30dce3f4c16f89eb310d05060778125800e1224005808314b60aec8a140ef800e0394244800b0106296c001802b01de43e488780c7059a447485d87d92b8903be005808314b6001c16580830016000c0038489221e56741f5802b0982296c04986b71a8a43e488a90bb0806261428b8049052a574419b40e589ba002c0418a5b0052001c007892b0281020e00580070106000c0929491001e03947bf40838016000c007800709ba020c2d1802b01de3e447b781551ec212247c681690ba60a6c3078d531ea2011cc2c81571ece571459b87b129fe26fcc9c41578582001a0aac00309ba00ac00e800b31921d44c854125800e122400782d71f01020e00384cd0006003c0158f6f1f26020c7b084891f1a04940778f9102d205547cd87070ae2655c0208f51058a3d9cc5a8f8a82ab000c015800b00ca1214329864d0906145c28e800f1ede35d400386b71a8a060c22e8805076a1a34adb82c51f15049600784891f1a3dbc001800b1efe524415340ef8016000c00780071ede00ac186972701c30b044904083801e001c00184dd00560074005802931921d44c5840278a12492c5aa4007801600aca9e8027000e13740058a5b005207d42668f0d1e4a1c2cb23848902a9009e005800714b6009c022812502be560c04184890375020e005800f01de2482013c1cf004e17cc005800714b61334001802b1e4e3c3438584891e425514b2885130c8a3bf4bc88a51121a01241e588fb249e16bc0ab86951d7d009e01584c109ba002c0038a5b0052024c00186b71a8a00744a389851aba3c342448f212a8a100c28b8a5100920a54ae881568007000c0704007801e00ac005953d1d39000e041870b099a00ac35b8d450016086404b848903f6009c1f581d9015e138447088732046224c15d89e30436059c19b80990782000c00391131b9237347e483b7204a0e3cbd497812782))))) (q (q (q (ReplayFast.packedGroup 6 0x48c48ce8d531fd600e402a8659209202fc04a817709fe013c7078e130daa46ac2469187270602a425480c509d2045c08f91db0c5a182c3c8970b23661fb40608b8880bf03bc02f82c905aa43e208ec2d51ce103be02f86a303d600340c5800709b6022c1da8f271c7e3c342a985d100aa4e4c380839d10fa182c31d405f80be13fc147972b01de04742b794c10fda0b74c289176823b03bc0c584ff00be0a3cb95923105ba45b2077c18b03d613fc02f828f2e560ed478b856f0f7a611479787ed3095017e006805f01c204740778436823b290c738405f80be15bc05284ff001a062c00386d5023a051422a81af03ee0b246a98fc9031a5dfc1a792a7054b1e8c3f387630ec22faa0fbce810932468a0d7c30d075a182cc3882912e5606340d74145a53e047600680e080bf00340c5923100bd003600693150315003600384ff028a003479591a51aa63fac08e93532e3659a2006c00d028a13fc0c58007011607dcc2294912e36047415285430ba20b54351856f2286492c20b9150854b1a8c2b78f271e422e9c79782a5082d07de27f8049000e1b540fb80652a8a298c9b983e900fd07de00684753249003627f818b0daa4d740bd800d2cd105ee146935d00920c1a006c18b028a11fc35184ff051a4d742b7800709b6022c2448a3905be07dcc9185090a0205bc1b0800d273e2f24476817b13725b7a244c18b08fe13fc9ae82dd323d0d861b0918288ff13fc146935d00921b54790848d1e520c1ec22920f2422498403198a705e905160c5847f028a07ac1da84ff0316001c24485410a8a6114b8d991d05aa1b548a391510c0e065426e9671060d15160f584ff076a05140c5848908eb0b5423a454385aa45222a0c1eb24be0ed2244c2d5088905160c5814508ff48c48ce414583d6029427f828d03164d741da84db0daa1a8c23f848914720b7cb5581f7324600345e481450ac2358a0a2ca39061a0eb4024814506160dec9bd448983161224b81916c891307ac16e83b488ff001cb81919886c312348d1418b814a07ac0dc8097076a001c26d82a7055a1a8c23f8167276626d40c5814b043609549cf83613261076615681c585aa020a0dcc2ad0a0a020a006c1b90f8a4fec006939c805b0b741a84007805a4a6c003417986a20ae400740a385720762003c489005a2cc458b8007005a12240f58097076a09542a0821b038a159c0bc80a30285150609882b10d0a221c8fa837726d90996132830a8a5311dc1564489805a4a6c00382b1091200b40c881eb012e0ed42b784db011657f4156995d00361a8c12a85092e12140410d85570d0a056444389b910cd122600382b106a200b429484888a7f0b1c0074539ac9218040e2856702f25804661452983d6025c1da84db011626d40c5821b055a09542ab86a30a0200ec294444b861a09b2198c499222d03be24c844a805b4c6c198802d011b0aec007402d875a07ac19884ff000e00b412682b1064e0234077802b0a7262d405cc0b904a914e601c85a3145214e404c40ef8c6653942fe80ef0f8502362998330800f001c29f929b30020234014453f800e4a6c00380452bfa0d44a9e82ad05b30b640b341f188a607c212fc45104bd0a8e14982a283fb01240fe450f89a2528a1c3c371070d13d6304898c896b318427a43bf898212d209fc30d027d0d7e2d1808e862f0d9c18b427786be211212ed1fd003902a60bb8276805b00b431e850f01525c8c3008ca129a21154bbf818d254e1e8c1df822081535c8c300856f09b6142412e8e831fd246ac02a850102261a8ca938b5512d22b4c2a38871015215e45ae425dae46126412e453990e247e49e6800e805b18f401392d5005914d6174800e800f001c186931b0051009e96a919a800f0cc427f80070a7215bc36a85350c0210fcc22971b22a204742f380268a731b5429a843f2462451a29ac6d500521d44299c2ad0a0b0b24007400789fe0cc4003931b0a091126388935d05921122282c56f009200a41348383051a0954284850102de13dc0329369298207f414485e70efe5872003c331000e13fa1c1d36b0051001e1c18445000e5c8c96a919c800f358c35b86d50ab64ce40038307032a4a7a222d23126ba451a1c1c02b001e0b24156973b05c70b141a8427f85c63caa0d7c27f035d0cc698d808285db14148dd41afb1a2111205cc03900aa136c280816f0226354ca93942504c221c443a833123f221bc44593cd1f0e01dc34280d7035e0bac176838301710a4630582908a5b1404294c1130a4f1ef40b8858111da23c4433888b0022035a28fd67f0c21146ec54983f186d14668d191851aa64d4c7f4450f9ce212648a544ff89fe11ce23991fd0a1d145e247910e8a1f143c16082db2231143ec8790e4837f1ed40df86272d5a346a282c48f1d29140e24c919a88e713fc8fe840288e306ac50e441788de1ed4542431b89323ca203cc6a30a02136c3428557110e222c447831b26e24dbc478847308e2105c03c858089ff133c041447588ea452a27ec029056113de53c8ab889eb49f4b7680f0899f133c0b344e1a0fe0b5485044dda29234148a144cf8582003a257c7f515b9112e16a91aa86bf12f400e423f876a1094257835f089608fa1afc4af246a08fc0f5812706bd09ce01e805504e621b2265c115099650ba1afc1eb25aa07841af8115099b) (q (ReplayFast.packedGroup 6 0x5600a91fd0033133c00240158cc60014006800709b61b5400c80f5008e005406983f900ca58849a78a71021a01fc8ce90490cfe17a40d68557071101fe35182db21be450480e4019800a198c003812f01ea034c0329545003203fc4c9812900f60e84aaa40198cc61b54002800d014a00540698a632a8a019404b8007010a01fc14286290032187c39f872b0a1a03440fb8feb028a46720fbc2db0df60a047e340d189764b54272959f186615842c38c2301a22b7a07ac0f51cc5034eb0a8005091a42f200ac2ad05b6059a006c005012e001c27f8015001a427c06990a1316a0902069c007079a0012006c499002a001404b80a509fe0c3462080070daa003403c80d303ca07dc72e422786520cbc20f835a83cb013c14681e4802b001404b84ff000e034c0578015213e07de147818b966e571451f94f6802b126400a40d3800a001c1f24015800a025c27f80070daa003472d818b213d0036002809709fe001c72d935d324d001626d800d000a005408a80d303ee490c1139235152200ac2f482650435089e0698005098a07dca0c92430122003403980a50daa089c31e42298a020952113c28f0c662cdcae297cf26024d0c13392a931a507de06992fb000a034c0068015022a01cc00384db06c215bc2f4826502ce086c54881270a12095428081651722061406fc3a306a1034e0068015022a001402a800709b61094041856f0bd212f41328ebf012a07dc77680d3015621f444488af060e0a3c3198b3708224ed4980833f1e2e1de43508efd007605ac06f896b022a51d4165999f1e4d07de0068015084a136c08a85e904ca3afc0028007010612f42b78055007a3bf435582e9045202ac43e887f111222bc43782bf056a01dc78b8235074a53dc01d994505de12cc28f403b974e3a9c59680d8802b001c00683b505b201e4045805524864c34203856f0a1201cc093931720d63ee40898501133241cc15f8229211a061480680150d0900160068073000e07dc0029243261a049c01d8293044e15bc11cd65f0a122b4a113c0a5047e467201dc007001a01cc0fb8005261a049c921803b022a089c2b7850915a614042778fc6844f07dc0029243014a08fc4c8403b8d46001c00681f7000a136c04583b5044e08e41bd8383262e06148068da71b5600ea1c1c00721190dee921906a84734c340038fb8844f4c342b7850900e6049c921840707821ef47dc81130a0214b45d985530fda5dd484e4005801a01ccad081f7001a015426d86a300f2045411c837b0bd2099410d817f001e0ba416180ab02ce21f443f9419115e21bc254945f074a0ad41638005044e0d44bee807686f708e40fb836fa46a00aa1b0c0a5047e00aa11cc00d00f204540398007024e08e42b7830b8a1264dc12a4239801a01e40fb84db014a00ac261823f009a5064a47814b04aa132c10d4079800e02ba01dc1130076140435184db0116155c0ac8527058601e20fbcf2b080610942b7800d09b6356c16c81150bd2099475f8307051e0c2c11c81f7194108e621285e9022a001c041856f00e6049c5d38b2d0a122ebc5d694750dfa08e218dc5ff1e5d0c2e1c2800c860f0c6c00642d9800e3b62166c56712825d22165d43b24c509960a9840884733cbc2ff8f2683ef5d641d986e12bf231b41b78025090507961978329083e6344185837b0ebe57ca062c41f31a203120c5d35d051a01240f2401fab4645da006c00709b6022c36a800d003e490c212818b1c7e3b649ae843f0ea23c847938f2b08de06dc28a86a327e5062e006801f2486105471f401f803e0036006818b261a11ca0c5c00d0562020ca9e82ad32ba02a616c8350801b003405492431c7e001c36a8049051a4d740c581e5a41e0eecb8d418ba4861052054c00d003f0ac400381a301050036003800d0ade007c05481270a12396c72381458a02563a054d31509fd007e00682b1000e136c0418255015e059ca9e850102ca17a415686a300260d4448b821b035a24149b78886801b0294212823f1cfe54f488990df05864672003c007014a051404b84ff003e15bc00684db0daa24d40c580391f0e21f443995270132357c0a581730172013c69f8305091e285c0f282bb0932445c6e790250c660fcca7280a883cb013c6f0902d2276025405f8a992e165d4a0d7c08d064d062e00384fd23fa003205ccfd305763f22003c00d23fa05140c5803900aa02e418683ad012e13fc00f800709b614d4153824d1f0e196443e821b10e6025405f8099091e05cc155888d06a1062e00691fd0172051404b84ff07060ac205cc00d23fa062c00f814503d602e20c5c00d23fa007c36a8007001a051404b84ff0ade14240c585d109b6022c158800f04aa0a34355850102de5304a3e860d14cd062e2b782cb04720a343a88501298207940fe860d13ea4edc1664145801a47f400681452476020a0a2c00d01062c5c1d48350822f018c185401f801a47f400f40ef9ce2123c8a1401f803e07ac1da802b014a025c003800d09fe0944223863c803f00348fe801e818b0a34024826527f1007e0f580a5076a025c27f800d000e0944014828d2982007a006c00d25f6062a02fc191262d003602f8f2b2c0e017c795800d1d0a00e400391a509fe062c918919d0aa61744062828f2e5653048b980bd2365031602f8007234a3cac0068e850316) (ReplayFast.packedGroup 6 0x56c40cc848a81fb2d7c1a240f581f6037404b80d10062006407a8e7f2b62065c0f240fb81a2037425f803105ca006400286d5014a0b4c07e8b5f1cee56c40bf83052066255c0d6855701f503f616984292b62065c85c40dd800a09b2068c0cd055a00c400282d306a25f4c23140cd800a06bc04140cb82a605a475f40c7835a07d2018c019000a00c406580c5a62a39c2018c00503e6006400386d5018a033421280cb1ce2451c02380dd21f203446ef86330062031a06ec005019a06f421240d1a29612341e59142819b0014786856f018a00146ef8019019a39c46f090f90d564504162902d076e44ea066c0050379032e0028326818b0014786800501a100660398005000e1b540528019019a0ed42b7907f05ca03140938fb90a12044c2808305173d03160628007019a001483f80191db2032c06e40c5800e0334002907f272621f444480c500323b6425f83b521420f44169908d16be22dc7dc86852019033608a80c5000a136c07e818b27262204453819b03660134a0d814b03b2079c1eb8fe502ea132c066904282eb630c0ba41e7aed62a440cc916d02a2410a0ecc19b01fa06cca0d814b28ea01340c593931102229c08a80c500aa01cc00384db0bd2099499a8b5303ce049c0ec80cd208a56f482641e7aed62a4481941b38336062c9c98881114e045413980fd003201cc00384db01ea437c2f48265266a407486981852ed6049c7e3850902ca64ba0cdc18b018a03f425f84db033606cc0fb81e72cb2506445b8fe50296132c82141e781fa062c0cd81b303cd07de25f8b5f03cf0f5c8ce81e585a645b20d9c19b03164e4c44088a7022a031407e84bf00aa01cc00384db0ade17a413293350366049c28481d9283222dc0a58fa928ea2d4c2809045327641320ecc56f0a1217a47ed816525a614045a9801f175906ce5af83fd22e5066e0c5811504e6439415e90ba831703148fe80c5000a03f48a69243000a045e86482c321f103f60628019000a3c348fe827e81eb02942b7823e818b001c057811500e600140038019064e020c13981672476568416983512cb25f4c03e401980325c0c00380af022a00640398005014a001c04b86d5064e18f417281d904e6059c07a8127018903d6319825100620cda062c305159900660628019000a001c8fe84e0818b00648fe8019000a0314c4d800501ea03468a682c901a103d616a919d236610ec05540d1800a43e2062c4db018a0b548ce8283234903168a38283229100660028007003224ac10f4019800a0c9c01591fb272500567238e81001b05844f181b7155221da002c0050032003415891fd1d090016002801932ca003600a8005001a001c36a80550072045406886ab279a0ba4164887d10fe220443988af10de229c24c94db00ee09c407a80fd097603148d584e326724b542e791af07b61d0c8d18cad036e45c410187e5050d031604b80a525aa031408b940f234a41240a79474818b1f0c062411783ce25aca3040fd84d20ab431998d52f5a5334caa83292f0a62f207ac02b233a062c8cd40d1801a001400380d101ab003c08a80a5091e4b5488791150bba51d41ee8161204a5b4c7e440d18932003408a80050072015400a823309b6444c6e48dcd02d217a4a6d80ab059621c443a81b5036647e44378f8700ee0bac12b40c5a34a09eca3a4015801a005400284db01a20314c8880d501ea0b046e090e5203a053c26582591f8d03d68128dcf2232053c265821c81a3001400a800d018a133cc8880d501a20b049e68dc121ca2204c1988a704b217e47e384c921c103466e79119306609642fc8fc92dce4452062c005002a003426d80c50582034486f40c5822a00e402a80c522250356c85800481a3003400a8115000a00e402a84db018b536c055887110ea10c48fc886f01aa3e1a055c1150bd24b6a03fc09702d21a0203ec02b024e0c2a010c5f50bd20bc200cc073002a00140068007014a1b54024801926ba008403f816900fa58548d5843f241e5c6c029810d287e469203fc0210032001c05286d500fa5c0c8ce407d861a137c14681e506520cbc06284f30886045c03e402180320124002800d0daa0b2403f8169004210fc907971b00a60434a1f911480ff001416480192e06444a010c4490009006601080190ade0c3426f8005001a136c156800f049a14d43559141058a086c1a883b704aa00fca93887110ea47e444584b6804300ac010972700320ab2010c269005601242068065014a001400c82ad001a001c26d86d5049a14d4010835100fe0a243bf80ab029e058410d819b04a902ae14485f507b6093412c8255022202ac10d818909622e5a055c1ad28ee13b203fc7e500ca0c3426f828d00925a04adb987b06b2096431b862f31a213cca9181890f1e121c481854d0835008600782c5000900662828004802b001400a80d1003203f4002800d000e136c05286d503ee05a42f4807f05360214086802100825364438887723f2229c1028431065a0b7cc6884f3015604a40299760804307dc03f96dd0536021408698971a3a613418684df000a003400380a50daa1a8c8a080f5008e04649078021044d07de0fb91fd233907de00280ff8592444a07ac5e902d2025cc8394d910ee229c0ff81ab31fa4072069c097208663f40d5820d2d0e02b2068d703003101fe87199350009))) (q (ReplayFast.packedGroup 6 0x34c2cc91868083010400cc031035a053c09880150a66025c00280a500ee137c8d88019009d00c600a85330062031426f80cd233a46acb0a80d3a356384c9ae954509ce04bc2758513095652548d2851d0b7217fc37b966705f2248caaa40c58062010600a960b1d0900c600a8533000a01dc26f91b11c2246748248169008208cc031911900623faa020d513230e017426a829b1a3a613404b90e50172010467c98fc80ef00540668395002a193c9d08a3b1c26467474285130046014c2f4816929b6045401c887510ee21bc46d88a700ee0314138965f066a1a72066c0052361005629980cd002a0404b8180d3051a03fc0d6814f0bd20e3c45299470401006603181a10031034e06980d521be2a348c040d58b3242f2069c06509d6173c069810d02224d3cc8940d3800e4342027c0b9053602140d0803315bd005606684df0a66013c00a902d2e0603549ae903f012e01fc06980631761035616d901c81a7410c7d481a1134d0336299801517c6034c7388043019a17a425d914681a714cc00a804f17c6644406984bb019a6592069cbe3012e03540a3812901a66592094c28f0c9e4e8451d869d00465474b62835681ab035473d85991cfd035601c8043284e17a48c040d3808617a428140cda0d2010e0a78115007261fc2764027800a17a42cc800723120434032934e80330a3456f8033010900562998043002a006401399112e0604c48a38fe526ba278c006918110e246648fc85671a8e544c14d8d1d010a460426a80d2804f010c09a8043027500660218533000a3fb40b089e3001a21dc8d388f300324b548cf40199fda15bc2f48501291a14240948b54802b010c29980270466035472380150032033206ac0d5028f03fc09ac23300320fea013c0430a6604d409d8027002a033696a8e7e804f644c00680cd0932009c8d140cd822a0154c8389e310ea21bc06680770c9e4e841388e8b0d321a743ad86410e7e148496a89908277644c16d8018826b049c0028fed01e605844f1800d10ee469c47992d50a12467c2f48501175a5234094c5ff236903ce23381111c99010e2998043009e64440798101812e09b2079c4df051a018c079929e80c70a348ff971b09ce018c03081210956629205cc29b0d3621eca24404f800a0fda021c0950a66010c05c81011bc239c4094804f228d04a608a85e902d2536c055947510ee45244538567313607fca38894a8203010ca4f40b9808600148a74043812a14cc0a381010252010c73f8d3b009f12ec2b0813507e21acc25c4043814a010c28184bb026a4b541e74043809e0294147804301aa0f8a021c0bf0c9e4e8402198970d3a37fc05c41298a66051c080996502d217a42b780bf00aa045401c848f29b602aca3a887510ee126443788a700ee07fc13881ab0252120406291a301e645c416684390bfe46ba094d1830ace627416691690bfe10e48c54101800a3a1c0028101233e035616480d48203045400285e902d2536c055947510ee469c453856703fe06acc4e82cd22ea17fc21c91b4819b015443891f92856123c8c192d52301031651d8053002e4e843278115007201dc0ff827133361a7405cd83900f35474b628c7e80b33a1c247918880874b54b69403182c200fc08885e90a02549caa9826110e221d443b849b23f2222c45388f300b208ec0ff82050b060024173833a803305a42f4811113c614041308877114e23cc10281ff008652342c18381068606d49744007835a0e3c45284ec800b00c400283b50172001c4954005803215bc28480070daa00140528305006202e4172962f1f7100660628079262a0314066976b017200c400c80071cae0ae472c40cd80f203140188007019a56c40cb907302024282066c0310032001c72d4079806201e2062c0310172001c4958ed88173001c018800520fd00c605280b9012e00c4094856f247608fa018c0b9019a4c5400c8031019a02e406281290ade025c052823f2cb204ec08884bf012239dc0b1815107aa394c740818726720f8209dcfeb05a63f6a094c0c505ca02e406680310032001400380a502524c5408886d502ea39fa094c0b9019a00c400c93151c8d031600280cd0172006406240b9819a05b496a8129084a062c05c816107aa04ea0b6c18b025205b20c5c129019a00148a3818b25aa45220c5c0a50252109400280311fa6058426d86d5036e56bc45191f9126a02b2094c031000a001c36a80a502520b9405c811102e902e6018800501723a9a094c031000a136c36a80a51e1a3f4ca93803f10e221d48fc888b047624d41bc40cd8032001419382b1019a0114094802b2b0605e2094c0cd02520ab40188255022200141938019056217a43a0821b17e20d444a888a5114622248fc84a682eb15bc2808509164a03445694129825200ac002832705aa020c00c82b10826124a094c005064e00c412a82d50106044417286d5014a15bc2f481650a021d04169850904360d440c2949281fb14040b2811125a603ee00081112e0d03d6088928916a50346c6c830906ea0d940944031806247f4068403181ea0dbc01880d101ea5dac1a8843505ca17a40b596031522086a07ac03101bb023404140d18062006426d80d101ba03d474295b1029605fc0cb8199209245cc8ce81ad0aae17a424a40f581a2037425f8031003203ec07a8b5f01fa) (q (ReplayFast.packedGroup 6 0xc340528305000a281c5ce843b236904067a6814f20c5035606381890ac212ec06a40e7835a06dc82f40d58bf20f1a063c4bb0831002e2fc83ff0fba051c005400d82d617a4088850101a9002600692fb0012243c00a4009822e0024006809d897e37ba04dd183091e3a0203cc153262623bc2f7403b8c9e139c9d0803b09d500360948009001a01e404d809d0062568204ec0152fa6115a04dc02b0bd2020c1588043043501e60068129001201e41a8809b002a10d4015808301560ac203cc009013600240c08015001a04a4015808302d22bc418f82d501563a12006c00900f200340cb8351026a04a400a82ad005617a410d802f944223bc109400d801a04d403c8129002a00ac2f4821b005e06b40a584312c060c4c584402f801a005409a821b035a2c0418f8b08801b04d400680a5026a4b9c0948015005e027427b402f805617a4186861718ce2d24017843b236502760638065002a04a401585e9026a01e40d283c1000a205c400809d0856109c08080ca813b002409a80a50139032e5b88b3d07b22c9a03ccb4100f204d409480e70242032ccb0832282432b7c0d68cee81cf04d403c84f7001b002400a830d014a02741ba800d052a1fe204ec0472a7e077a03cc0c7026a00240238129002a0c34052806500f20274254813b01ce172494a880123d2008459e8aed160e07b40f78ad71692048423540e7814a04ec023809d0956185c09e835101ce10d456f8ae9035a215482181fb0f7a2bd209ed51300ca011c18697d3027a04fc4008771112e01941e2826b06fd04f6a89806506ce483209dc047013a12a4a89830d25ce04f4be9813b02c22fcc2e282a110160e1c0064161aa26019428e81df027f0dcc906413b8c2e16ec5f9813a827b0c341a880e7183e10d4574413b808e027425592b9242501e601585e901962bb4080807915bd04062dd8482818f04d409480a5018e07843078101160d04d60048c79026a00240948015098e0c3409d8181121d04ee2b387e9072e1fe209ac13f002904a609a9235001101e60d6821a80db2e2468b8be0805f0a2421d8715169500360ef842b08420c3a004c009002a3fac15e8fc8801300340888501025200240368509262a01e2006c02f00da4672004c129005e00340368015233a17a408887410a02059400285091e56412401f95532a4e126c438887510ee47e444588a701ae2d4c4a88009236657bc09d4129855a00be094800d00da044400a8509022e12fc98a8127326e04440528e7f07c639fc18692ed234210ec38a84990cae466c32795d7005e2e9209dc5670bfe20045ff85c919d204f4b618ca2825300340368111002a0c340528509005617a40b285010e82035410d8351038a06140078b9105c263645f392b92d8e5482006c06d001a467407e91a4820317742f482d6801b01b400692fb014a0a9c01581b702010036036801503d203f40068f2480db04a407f813b25aa029474291a5091e51d48c3814b029a1264824806d235504ee09480ff022e049c96a813a828f12ec2ba92c507fd04ee00a8111014a04ec0528187028e01b415e81518a2e39aa0a3c2bd066239aa09dc1e1099903fe07f82ac826b0ab40e280148263123c0e4412982624bec09884bb2dca04a48d2800d1e5504c6156812981fe4c5408bc44b002903fe23b801481ab10d4bd54079824e2b4a036c46d274201b418098a1075d010624691ac803f00147964015803e005491a801f002a130c9e38041003e005415680d500f2003a06ac2b104aa086c0d6814d099650bca2192cd093d01e6261818728320b0c0b34041a5f6005600f8015079100ee2559868803f00ec8a3803b064e010498a80410076007c8a684bf022e2d7c17e401f807601047388115229a12fc2f481271fa6492c28481650e8203f45d68b91205a452497681850fda007c5df8b990bfe4b7c4a58ba8808300ec00a8f0c8077005401d8079005500ee0208015007659cc156403b8082137c00a803b01fe0352080c60f0bd2095428481110a022eb41158c2e81ff068c24240d5802a010426f803b0105034ea1d949c80774c5401d404f9f8e3fa403b8fee807700146ae8f2d09ce12b401d8047017264949ae8a632a8a01949b980cd0caa4d3c14b989b023262344f8852517f6199201dc5e9165a2e9c01d804f324a3c9caa281b709b24efc28988ed11ae13e201dcba7165a001479695131e4200ec90e8f2680770a6c68e808524223a9c0888ba70a122cb4275984d31363cbca4688f1111600ec19f80d300920922069cea70bd23bb400989051e2e3afcc7581d30b7a083428d40cd9dda04bc79480771e5d02e603180b8809f2e9c2848b2d009e0a3406685ff312a06a45ff40cd9e523cbc0fe80c58e1a53d2027cf29025e3d2c6758ce10e1a0c6a020c0150082013c17992fb1e79013e02082ad0082013c9868127054608e2027c041002a3caa020c0150082013c03cd2fb1e49013e02092fb009d01de38681be809f010400a80051ab63cb471f804f1e4e552c24785131e424e84070404f809e00147968d5d075603849d08a3b0c9e60e428e8023002e139c2558a8f23ba01e434e404f9c7e04540938509174e2b4a00fc7bd0f6a007a020c01501060ac408a807d32ba00c600782c706a10066002822c802b00548a685332e06005429980310032010426f80cd233a) (ReplayFast.packedGroup 6 0x1949ad96670efe1424b2f812f19ea19ec67640478002015424c80392346466c8d786591aa6411c7f480bf02ee050cc6784b5042208f2019c001308a48c4186848100b600cc7418e89008e013c09780771cc5013e18683ad000e0d32019c00109d6173c27384ab061a0eb4c22923109024d4c032954514c64d6cb33829d0a12144c45f8655025e1bdc02788b9244e540c2809847005e0314019405b9cfe466c22291a12cce04bc60a877f18c5011eb0d80470efe1c3424c85091cfe391c3da850119ee5ab467a404789323a22021c0010a32466a019d1a31fd20414823402fa3523fbc082904c804f652c23e40259e56113c01283ab000206e4004802501c1001e22a8a99000d009600081b924623c946ad826f324a3cac9ae9845019900669188000801300ec2739845095661aa000c00500020024851400bb1564032004c00b25f60022005c0011db2002c006c92b20fd002e00491fd00160004220400b8016000400683c3051e0c34620864f14761a7400b8025090260e41f7400d801a002e0048001001647f4850400b851a00240248073046600041868c4100161adc84d80190cc6139c05c9211241e5c6cc4b84ad0a12005403080f93152067cc718393035215445fe8bef18022f54601874f107609f200cc00126ba64a200ac5011f710036000909f00020392005d70300130004057400786560cbc17c98de8003000400391fd0031001e12e8001800a00540048001000e00340058435005e17a4013906304ea5a72017c00523a60b1c89840278bd200bc002904a801b03fc08b800d009605fcaa0400d801200147f68009000a46c401980150012001c002800d233d001e0008009002a0c340028007001610d40528305209624d4251400781fe4b540038117000203fc0048015061a0014052923501e6049c01984350086058c80080271c99010e0c38b8f08d2078c9878605075e016c5ca8b932d7a14c45cb4033800a00240009174800f03fc96a8015001203fc00081172c0a56c40cc800b086a0c3400280a503c2039c58080070ed2177456481112001009e08a85dd036e5bc4a1c8202801700148ba4007861a2c1c3028901154d000607f8033013a0004004800b008e001400380ff002a009c06185e900f202040218e868103001404a40798bd200147a68ecd1c8206b408a947500f22b5c7a285ff1e9d009e01980090016011c002801501aa0204013809585aa418a040c0051e9a0af47834007800e054c0b48ecc800f61dc79f40018002011c019800b01fe002400a8005014a0204acb96b9000e17a479f905d035a19a429d80e31605001e00280ab000e412a040c001008e00cc00580ff0012005400281190102038c053904b035a2c0c29d8007835a052c2d1810d061a2c1c00385ff08620fb4297840f2c062bfc586840b08461e5c1e98095161d001e5838b010bfe10ec7a79065000e4752053c0ff0066000408c808102960434023800b0782002400a830d000a02943a381df081610bc2108427014e17a48cf40a78356168c06980ad05c2029c21d80fb019502b65938b23087603ea040c0470016002400a8005010202ae05581ad0cd22b7c0a98f3e8157418c16a8ecc8103011c00583c101fe002400a830d000a02943a381df081610bc2108427010217d42f48f3f20ba053c5718af707b22b9a040c5a301020b84053843b019617fc07d8f4f20ca16648ea40a796722d443cc937e812b24fc3fd408195c62c9c59181010bfe10ec16a8f4e80030014004800b0252011c073810d002a02040a580d303fe228c00082e12246046cb7491328003228c8fc88a510e602b405384d90002417c8e68d5f1e89020600280090016011c07380a503c2005456f830d014a0c140408afa808f03fc02384bf0066060491f404780660054023979902f9020606d81690235011e0198181017e002400a830d014a011cacb97690612020453b81d3247a24dc1874081814a002400a830d008e565cbb483090066060400580052e4a05f4bac84fb01020b8406d811b10f244ca040c00515f62b8c0db81ef239a3d140558e92808f00cc08c80bf030254ac02380a529520254005800901a236d40638567290a4cfc1bf884f0101031e002924f2a8a031c8cf40d18066005418697590ff1031e00291a706724622061c005233d00ce00480051fda0014004800b0222031c00580c30012005418680a500660344002850902422c0c59281ad133d030e004800501863fb206ad1d305aa3cfa061c0090016030c0888005018f14240908ad2818700240028fed000a0054004800b018e029418680d10186142409080d481f717fc2dd9545237903565a383111649030e10698e301861f22063c00b01fe002400a8005018e12fc0c288b72b6203cc09380d520060af47e740d5861a0294182800501aa059407e81331715035689882b721e9031e004800b002a001406380d502220014090813501f650fa09ac00523ae0b547a241298bba17a48e641218a02467a06aca2f02ca3cfa063c00520060b54758400b81fe045c00584bb033a48fa005c0ff022e067425d8009018e156c00540c7818e03fc08b819d2b62049c002800901e602940f080e71591031e07f800901aa03fc0638117033a005418680a5024231d413c92330036560a090c015000a002408b80ff033a56c407980c7024e)))) (q (q (ReplayFast.packedGroup 6 0x1b5405382b1007203e41538559008200acab9828910ca1fd424785db04860aaa020c55909ae1a8c04480a302ba357c438957500824dba017c02f001d03e6200801a805f029c158802f0146094416081671f7a09a424882ab2b6a45f2079c00f014e0ac407380f3055a0394160816681e7025c05188cb015e028cae1957a81db141400340e7845a029c67980a32ca2193c31e40e5801e0b8c05180e3064e0074ca982ab049a0944072809500ba594418b865a81cb0074bd6801a81c7029c18682b10146123c7ae97950c790006000832481c3000445040dd8002253a06dc0011f1103560008d7081a700047ac40d180023dba066c0011ecd032e0008e9c818f00047a840c580020492061c0011f1502fe0008f9a817b00047cc40b980023daa056c0011f2902ae0008f78814f003c0518a5b064e0aec04180a50146296c231401b8002006a052c0a314b60c9c91d852880df1404037406d800215bc03640a38002096a021d4db10ee229c021409b8046005c07640958002007400d408d85620a9c12a88910435022e0008f60810f00047c9408180023e3203fc0011f2d01e60008f7e80ef01ac6c1891b062e5674083845d2de901b636a801a80cb00047c8406183d60ed202ec73f0e5618bc219405b8c2213aa02ac5650f4a12e2014c2d106b900860b988c08037096c001c02b000600a40278a5b00b607ac02e8127045e17a40358d83211e0c3466d801b0a1208a402a8351004218f430781db23ba625202ed95d06a2006e00d8a5b0a7e568202dc05b015e246c0358d83211e006c52d94cb038e142411495a100ba296c48d92b1038e0c3466d917d00d6532c6c1908f02960db431e844d0c1a120c12f85210e76064a02ec30d19b614fc1a8863d032211344fa860d17fd016e20280ae8037296c6799525009608a4284801b098a0c3466d8a5b211e016c0f585e9045e049c02a863d00420ec4307405baa4a005c6c1891b211e1314050830d19b6296c0578209038e5bd431e4029800600a4027d57b009d01562848229175900a6041802914b60ac2014d979005202ba027ca5b32a639ea023c5e929b60454cbb40438bd24bc2019d74f29960bdc01181f080530c3466d8a5b0c7a2d9c6794003800600aa010c0210c2e2eb2001c327005214a4193808d015e010c0018033045214242f48127045e2eb431e86170fb657145d7831f063a0c4c5d18b9b053e2e7a021c0032ed60372020d803055500cea9e80828007000c1a84029805200cc19382ad08ae60040fc403b8096020a019c029035e2c5c041402980520d4423c8326805300a491d808306a20b441934029845a0d44017802902be0ae40ab402980660d44014803b0146060a01dc351057e04c2019c351006605540a0815f16620ae401d403386a200cc15f81ce80670d4415f80331dfa00ee03592b12b76550c10c81bb1236121c12584d70ba206ac47f403396623bf2017c351058a003a00fc1852b6100662409839007661ac30884ab09c5001e00e82ac800b025c340807f0fa9000602391fd000e00040028019045a46c4b248fed003e00bc8cf8121045a59247f68e870226490c02f90e722ea1ef40b8834101b2222c47880250b02469c2ab8539209500be0178018803f001c0028001045a011463e89248033001c002801f236200cc00f8043000a001c00c80411d0e00e402a919f045a0004c2291b50fda115498d91a7255a354c32c834b1fda412c3ac81228087007c0038005236200cc0028007008646240008019045a12348d684eb02f60a6cc4780868087001400391b1003e013c0194041800248c4023403385aa453a00cc01909d6011a00cc043000e00040028033003208b4303801f00b600043038007000a022c8cf91b1234e46d48c484d90f6a11bc02e8913000a001c0009189271e010202ed19f0a123fb40b7812128fa1aec67b401f800e007a021c043000a00040038019008e181c02dd14f233e46c46ea91b48087011c0008607000a001c01980190b9e139c254804f1e5a467c8d891a7236a3a1c2a987b500aa00e49dd865905ba354c0a5904b22ea3fb4c67939108aa083c03693ed0085013e9ae8f2d218a46c2023c005000e08b2021c0f10eba5b144618b768067180411640198c1608b2003c25d000e4bec00c82ac805f4a940004019800e4bec00c4027afb21b7425c40258a02091a00cc00700620004c00848480131cb4c304007800206e498d80250012001c00c8395005e123c08e4019800e009400c8543234900660dc800109ce12ac14e86f70fe61bd432284eb0b9e48c400484d90032461c8ce805d0a2a154c013401989b200040dc84e709560a7437b87f30dea191427585cf2462001c0048025005e017428a847d11aa23ec2d685532525001e0dc801900120094000830d24620eb4137984509ce13ac25585cf2aae026c1ca8007091e6592003c001061a0eb473d9181231600e42a980bd1aa645a47f0800721d500be16a914280330024b348009004a49ac2468710801300940dc80190012000200cc001003200bc8d291ab233a154c2e884992aa63a149a98fea805f00cc017811d09322be48a5402f803200ccaa288bf0a2611ec021800126a6139cc2284eb309a12ac14e82a92cce173c37b88b9244e05249ab802e80670004918984509d6613402380331d0a46ac8ce91b326a6) (q (ReplayFast.packedGroup 6 0x6847f28111007a000452d9430807b451c0008fe5022200c404b81a10f0200f43e081db158e01ecc7188ac807b3f940888031012e06843c09430805700bc0158ded000100ae0178277007600ac25f826c8057000401d804f005600f417f954d00fa00bc2b381d7006202f402a81033292052401980af01d66274093805f15b62b440858ad880bf045404f404f8002075c05a403d8002553401883c2807700c4003403387ea4f82017c00101ca00cc00081d7016a0bec2b3802f00460524033806b3136521cbfd8001005e019c03581d7016a0bec01d85230e7e47f439686393036296c3c48e61226d00ee000856703ae65642e685ff009d00ce000856703ae3b7c017806900ce1b7c048837f00d629048ee832f07360bd2017d75d000100ae2298000805302ac27540198126000605191fd0052000407f80ca8003028c015802f013e00e400c807f061a0eb40f5856f0002037c2a985d10042030c07380cd05860342017c02b003201fc01786a701a100be0f580df00024d4c04084d108de17442a980892dd6129447688fb0d1e143c23880c2803300ac2b780a300fe03b404580d5003200ac03f808901a21a9c051935d01020a3406a8001091a2f0405695f900c6030c21f97a7010d006604f803b091e00640404001800200a607e8064800300a404f80a30002139c25e84eb0bfe00bc03f4029806600a2017c0c70a0200bc01980010b46037c05f80ad0bd20444a46877f11e2123446d80810ae6153a019c00100be00f4019806d02020382036c0010062022c06380ff019600cc01780f480bf028cc4d80be807b00f406380ff019600fc0518033000200c407e82d500f20a6cc2680851a3a044403780d331fa0834197403d81e60002019c0010062049c06380010b4603f4284814501bd000607e800100c900ae015806d01b500be051814b02de56c40654001810e00f401980cb0002017c01780c280bf017c0514001818e03f428480f90146022c0888165277e23b447891f51116522406c80d30066032c00f92430001007e00f8185024e2e4201ec0870ba2154c06380fd01f201fc01e9221019504068fe80a281ff4bec05140fdae06028a07dd453277101be2f4806e81eb03d4a9340f980ca140406340df811600c4043403b81be00ec01980ca81e700c404540f182d2010a076c2db0199039e0c68455069e4a9cbbf82910549037e06f807e81c7123c04f40df8ade47f400d40cf819e22540e08177071a579a059d5e72a2e02cc05340cf8ce254c40e08dd680ef423c03b40c5b1be0cba05ec093097102e62848b9080634c6c018403385920342018c0a30172076c30095bb006600c40e693270952364c05e85c6817356ec018801b017227dc019803103b602f69c5804e817300c42bb801a8067073430197f7012602e405e95bb25aa532cc5c81db2e9e008c00b896d2b92117c110901b296a59ac20d91db018a1444838972b0066069a062d74f039a62e40188302817b094405e80b92b765cb40e686032fee572205ec1cd0062006c7aa80e28173180c0e685c70952539c01884e9003500c698d94b7006102be20e83ed01d5015604984b30dde01542e640ab80d6246cace8d83020e033a053c451031a476c04d860b0449026e228818d23b60d2498c822501e2026c5de922d2b125a9a04fc09f09ce0ac2052c5db26c1027e15884bd1d0a12fccb28e3e81230774bb7408d897e075cb3b8e1f077202d203ec56703ae2982027c80f03ba013a036c2bb01550186003801d254a006a020c04123fa19cc1a8405da9e22054027c42d016901068fe80410d5a006a020c095098a0244c2684b8807700ec05e403d80764bec00e80c480774bec03692fb012e0184003402f858e0342015c2d5059202e200cc019005312640564027805225bc7864007800e006c013808300560f5c0b340278056059c01380a301260934128800f05760b14164832706a20ab4ca982ab012a017423287f70c6e42d2003c02f0056059c00380a50105001e051802f14b60c9c16a8006805f001c0158167001e00bc01d9659008100ee017801d0056059c01384fb015e093412880a3007600f4018913f32ba027c059808d19322312020c2c9010500ee017802b02ce00ec01ec0ed010500ee0c293b280630c9c23b8006805f00c4003402dac521c82015c00f092e003c015802d043500ae0518a5b056200f406f802709f602bc01d8255021e50b444391f5005e54e40278efb005500ee01d80de805b037c016825500776574017402d81be00b4017c2c1010500b605780a314b60ac4073803b054d009e0138351005a020c079800e804f02bc05382b1005e095401382a7005a020c01dd5390056003c01d821b030a4ecca0b816705860ab201dc5d7291206c4084402f805a00ec0178082804f00b40418027007600becae83512a4a003c16382ac804f009c1938477000e00b40418027064e00bc0bc819d0035009e12a80af014e0ac4087802d0106039c10d814d00822b1c03e80a30126130c0ce802681e70b1c15f82ad2476059a027c0a31236013a073c0a301cb114c0274027804e0ddc56740e3805a020a020c0a7024d00be016808308ee0ab4a0d8456805b00b40718326805b025c05180e7005a02bc46582ad01ca133a008c011094204da016c02f055a00b4073802f055a1a8c05180f30436) (ReplayFast.packedGroup 6 0xc341d68317006a00249e5809714b6027c0d3802f05164cea007c00f005a6444001400f8006001418683ad012e139c25d80e71941002e00095e509d500260008a5b013e123c1f5400580124ce4002802900850016002802d00ae41ca002c0010046000c0049339000a296c04f804f008e000452d809f0006536c43b88a7004640fc97b989b23050026000802d14b6027c004800f0086002c02f40438002296c1c5400b8002000c52d809f00160b24a6d90728017000452d809f004621dc479800b26262df2005c0030046002a007c0010046000c004802d000a246c0d583cd0002000c52d809f0072026443b88a7022a010c0ff85f52341002600080190976008c52d809f00124134806811525aa4114247903f2c52246c82580c12aa212ba004c001005a01740d5891b016a0bec96a8009213a003c85140098002000c52d809f029e123c004405d897600b402e92d50002000c52d809f007246a4c41909c80bb003c834800114b6027c0018039091e01740a781153101017600090972c52428a007c0010ab2296c04f86a3091e003c84b80552149003e0008a5b013e000c01c800e805b0174016802900020174016911900464124035891b0356360c18b908f0006296c04f830d075a018c8ce806504a60b143058feb22e6476cc6340658002018c18683ad00ba45f448d81ab00d6360c18b908f0006008c52d809f2092467488c8253058a3fac04d917280c748c4016405d809e461a02dd1f500225d9a02bc2c90005012600080bb0006008c5e8855914b6027c02b846f0072022446e8899055e21a2007c14f01f50026000800314b6027c01c8023207e460c8c486a301f5000e00192fb00123cac8fe80028013003c0048035887a0002004c00309ce0004001800f061a0eb418b84bf00124f2c1be80628013000452d8003097e002403583aa8013002400184bf006a0004011800314160124058922d001e116c91886b7007a00c402d820b034e03a4197839f1772017202dc0010046000c5058049245a003c22d836b06d248c435b803d061a0eb40188a5b00b601441978291096a0e4402ec7ed2d520f7a02dc00f061a0eb40624049aee2003a01ac00f2ee2000400184bf001e00f40188a5b1cde0eaa004c0010032003c22d836b06d2000c25f92310d6e00f418683ad00620c5c0118a5b2b6a029c028804900ca0174004803504621cacae0805b097e48c435b860b174e1f9c0334009800201240018023062e0da4ada800f0d6e0dac918830d075a029c52d84bf00a2019401e803100ba116c06484f100b6182c5d3800900cf30dc797406580321cec39c80c90631016e275800280930004035800314b612fc1d5403d80020c341d6951713e658a4018831709ce12ac01e80490cba1ce4c228810801f003c02d40638002356c18b8d5d06fd0126024800080530004011802880b70004001802314b600a41d5404985f61bda007d2fb0007001c02482ad0092000c041800f0002016c16383512bfa005c9a2801a80b754e402d40038006020a016c00114b65682001c00107ae0c3466d8a5b005a000a02dc35101520ccc15f833c80ab0004351806b0fea1bf4052404980c2020a011c0010046012452d80552b860d4a02ac001061a008c66d804913e6006c000975b0091013e0008a5b01c5012601180068067349c000402f80ea2b82011c023005e018c019804900020c5cace96512a52148403b98ee80930004019802300c6012418b8a5b013e123cabc83eb1bea477498182f480670004011806300920c5c52d809f2c520bec360803308ba4b8cabc40338002296c3df809e80470004017802305f6013c05a4023800200bc02488130066008c52d809f00ca0004019806314b624dcc72812c80470004017806314b6139c25484bb0046184409683a1073201c2011c0012a6207049f28023028604ac8f28215074201c2019d70300aa00cc017977100b50196ae1805f891e462a02ac00123fa00bc024881300aa018c18b837f1c360004031831723fa00bc024881300aa0dfc3ba87350e4e49e402f8065246254c40e087e70a0e008c5c48c9708aa085cc3998f080cb1dec6d980dd1b5e36dc37e81c280bf017c031c00100ce0744058405f800247f401780491026015418b837f000200bc8fe8a5b013e045470280010ef6384c1f58e170dfa14545db40558002296c04f830d06e20d8c1d68c411c2a04b47078e031c3204545e24033ae06000402a8063009200bc40983171236197c2738001005e02c42758611016a008c48d8049095205240a198f10066085c39487891cc22e2402f40638002015405884eb004600bc8fe804909ce12a425d86112d0663c202fc00114b60bb202ac001005e013e0e0970300b5012600082f703aa02d201ed347000100ae00080490f810036000800d005601143e0402b80020034984800d097e139401e802b000200c404f8115022602ac2478fba807b00c40938509007a2b4c01885bb024e14ac56a403da5d60036018802b0342142c0068a64802b0234000400d8056000401e8031002a027c52d800c802b00c401e86bd006200f484d8031007a00540188781012e06840398127017100f604b8031007a00ac0d08055009e027a02ac031012e00ac0d0803d02d2269c0008a5b0f820124863404f82d200c403980b6807b00ac04b80310f02))) (q (ReplayFast.packedGroup 5 0x274019939f02b20594016805b00850056006803b0092572c01280432c9200ca006c049097e15bc018800d002a010c6f7802d0bd2288403440418052010491d82bf0035016646b80038aa612f412e906900b2135c01740018002000c067407581660002013c003004d01ce00180ee80e3000c136406d8006377a035d531000101a6001913a80cf000c92540658a6e0002031c2370001017e1f3800080bb4e5c000405ba562000202cd63f0001015ea97800080ab246c00040519f0a0002027c003229901260018326808f000c7864043800641fa01ec0031bc100ee0019148806b000c8a3403380063f4a017c003229d00b6001902c8053000c87c40238006450a00dc003219100660588000801f075c000400b83960002002c06b0001000e00191fd0009000e01d800504ba006c00187d90011000e00180050013023c14440038002000c00380050012097400d830d19b6296c27a84610c120efc190818f31824cac3c3850d0e7653c440a80f70445000e00c8007000a002412e801b09820c3466d84b30aba000c364808f10661dd419083468007001412e801b096659f41a88023000e157c1de82a700061f642c285890b1626541af904d06aa056c4de4009800a097400d80330982000400c959d2ca2541c48d83150939001600280030a0a00b2002c02d0046001401e800b001e00a400485532462410a004c0010046412c007830d075a0c5c01a803100124f2c1d0845b14b6027c247903f1236015410793d3209900a6000802d000a00f4005800f061a0eb418b8035006200249e583a1023e116c52d809f0ab200a47f6848f1fc2246c02a820f27a63fba014c001005a001401e800b001e0c341d68317006a00249e583a1005e00a402b911a805f001401e802f00860004016800500160c341d68317006a000c00493cb0742003c01484d70d46008c5e88a5b013e01241229231230100be0008a5b02a100a600084d70d4602ec001802317a2043452d809f0072246c0d58207041e4f0c02d89bf139a221c29e80d6801f00c400182c92229002e000802d0006001401e803114b6027c011800f0016469c8228fe70052246c88a81ab058a094c8b791990c0e2ed2014c6a30062008c822918308de134c0149231233100a600080030112296c04f855728fe1a12005c001001e001418683ad062e00d400180092796296c04f802300520a6491885b7009e002c81f9181048a3f82005c00114b6027c005802e8053001491880288087000452d8058805300a40008005006200f4001800f061a0eb418b803500124f2c04b8a5b013e56d40288e6f2af100a6000802d0006001400780230b6e) (q (ReplayFast.packedGroup 4 0xdc025800104c60b3c15e957d1f8a06740c881852182419c0029018801714a40004005822201ba001c00b1465000600080352e060122000c003001a47d40008031008606ac007802d0aae4eac0198153027200f40368005008e00540124005809212fc6f780128007012400c801700a2027c0008031008600540204001801a235c01d85d10002008c247850f013e06ac02840018076174400d80470092000c021803d000a0004016815d0112154c00691f50ade01b402a805f0356027c008803900b2013cbf38021005e01d403440058036011c044803b0aa600348fa8033007e0014016936d01764f7c0d580550032008c029846f2ebe218c1598028800b000c0218057000a01aa00dc003008600348fa80492c92016c019802d26da4ec40d5805d0322004e03483a70051000e01d800d0ade01240f585d70006011c015809f022a123c011805500b206ac02780450096013401980670a12006c1298165002600b400f8068808b00ec0248003008347bc023402b8006011c01e804900da011403240038006005404f4003801a235c024805103565c14011805f000600acc88804e802b123c078802303560152002c00500e5003600691fd009100360068015008d0096031809e802b013c1648028801b23b40248041009e003401d801500d2) (ReplayFast.packedGroup 2 0x647f400040038006025400040038002130427380070062002400e80050fca130400580070062093c0ca95730d863c7c30484f52cde157c42e80031029002e0028459000d00168fe835100c2009a000c071001612fc8f792430142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39361 : (runProg 6 (evenMask 217) (s39361,get4 s39361 0) p39361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3245,Z7285,(R u1 Z3 1)⟩,⟨(R Z801 u8 8),Z4286,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1548 u86 86),(R Z5161 u120 120),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2470,(R (R Z6548 u34 34) u98 98),Z2470,Z2470⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3386,Z7425,(R (R Z190 u72 72) u100 100)⟩,⟨Z1018,(R Z4634 u120 120),Z1018,Z1018⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5538 u120 120),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2662,(R (R Z6843 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z550 91),Z3763,(R Z7575 u85 85),(R u91 Z550 91)⟩,⟨(R Z1195 u85 85),(R (R Z4773 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2130 44),(R Z5819 u120 120),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2863,(R Z6965 u85 85),Z2863,Z2863⟩⟩,⟨⟨Z703,(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z7735 u34 34) u98 98),Z703⟩,⟨(R u27 Z1395 27),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),Z6176,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3074,Z7109,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3269,(R Z7320 u85 85),(R u65 Z24 65)⟩,⟨(R Z827 u72 72),Z4444,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z6582,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3463,(R (R Z7450 u34 34) u98 98),(R (R Z297 u72 72) u86 86)⟩,⟨Z1037,Z4676,Z1037,Z1037⟩,⟨(R u37 Z1882 37),Z5672,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2700,Z6902,Z2700,Z2700⟩⟩,⟨⟨Z605,Z3860,(R Z7602 u85 85),Z605⟩,⟨Z1219,(R (R Z4814 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2219 u108 108),(R Z5864 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2881,(R (R Z6992 u34 34) u98 98),Z2881,Z2881⟩⟩,⟨⟨Z719,(R Z4108 u120 120),(R (R Z7758 u34 34) u98 98),Z719⟩,⟨(R u91 Z1430 91),(R Z4975 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2381,Z6276,Z2381,Z2381⟩,⟨(R u121 Z3137 121),Z7150,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3285,(R (R Z7354 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z918,Z4510,Z918,Z918⟩,⟨Z1630,Z5312,Z1630,Z1630⟩,⟨(R Z2592 u98 98),Z6729,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3591,(R Z7495 u85 85),(R u65 Z441 65)⟩,⟨(R u22 Z1101 22),Z4728,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u101 Z1939 101),Z5707,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u22 Z2768 22),Z6923,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z665,Z3890,Z7640,Z665⟩,⟨Z1324,(R (R Z4846 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6016,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2943 121),Z7026,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z752,Z4164,Z7805,Z752⟩,⟨Z1500,Z5044,Z1500,Z1500⟩,⟨Z2421,(R (R Z6364 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3181,Z7199,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3316 u120 120),Z7394,(R u65 Z116 65)⟩,⟨(R u91 Z970 91),Z4548,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1652,Z5390,Z1652,Z1652⟩,⟨Z2646,Z6795,Z2646,Z2646⟩⟩,⟨⟨Z497,Z3690,(R (R Z7526 u34 34) u98 98),Z497⟩,⟨Z1151,(R (R Z4752 u8 8) u72 72),Z1151,Z1151⟩,⟨(R (R Z2035 u8 8) u38 38),Z5796,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2821,Z6942,Z2821,Z2821⟩⟩,⟨⟨Z682,(R (R Z4004 u8 8) u72 72),Z7676,Z682⟩,⟨(R u27 Z1377 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),Z6078,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),(R (R Z7072 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z772,Z4207,Z772,Z772⟩,⟨Z1516,Z5087,Z1516,Z1516⟩,⟨Z2444,(R (R Z6456 u34 34) u98 98),Z2444,Z2444⟩,⟨Z3202,(R (R Z7248 u34 34) u98 98),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3252,Z7295,(R u1 Z9 1)⟩,⟨Z806,(R Z4300 u120 120),Z806,Z806⟩,⟨(R Z1552 u86 86),Z5171,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2477,(R (R Z6554 u34 34) u98 98),Z2477,Z2477⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3413,Z7431,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1025,Z4642,Z1025,Z1025⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5556,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2666 36),(R (R Z6847 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3787,(R Z7584 u85 85),(R u91 Z558 91)⟩,⟨Z1199,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1199,Z1199⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5834 u120 120),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2868,(R Z6970 u85 85),Z2868,Z2868⟩⟩,⟨⟨Z707,(R (R Z4044 u8 8) u72 72),(R (R Z7739 u34 34) u98 98),Z707⟩,⟨(R u27 Z1400 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z6190,Z2361,Z2361⟩,⟨(R Z3099 u108 108),Z7115,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3273,(R Z7330 u85 85),(R u65 Z28 65)⟩,⟨(R u1 Z836 1),Z4464,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1592 91),Z5205,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2563,Z6618,Z2563,Z2563⟩⟩,⟨⟨(R Z322 u8 8),Z3475,Z7463,(R Z322 u8 8)⟩,⟨Z1041,Z4692,Z1041,Z1041⟩,⟨(R u101 Z1891 101),(R Z5676 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),Z6908,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z614 u108 108),Z3868,(R Z7608 u85 85),(R Z614 u108 108)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z4822 u8 8) u72 72) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u44 Z2224 44),(R Z5869 u120 120),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2931 121),(R (R Z6997 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z723,Z4120,(R (R Z7762 u34 34) u98 98),Z723⟩,⟨Z1468,Z5010,Z1468,Z1468⟩,⟨Z2392,(R (R Z6310 u34 34) u98 98),Z2392,Z2392⟩,⟨(R u121 Z3144 121),(R (R Z7178 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3294,(R (R Z7359 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R Z930 u86 86),Z4522,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1640,(R Z5348 u120 120),Z1640,Z1640⟩,⟨Z2616,Z6756,Z2616,Z2616⟩⟩,⟨⟨Z455,Z3614,(R (R Z7502 u34 34) u98 98),Z455⟩,⟨(R u22 Z1105 22),(R (R Z4734 u8 8) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u37 Z1959 37),Z5724,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2800 u120 120),Z6928,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z670,(R (R Z3978 u8 8) u72 72),(R (R Z7647 u34 34) u98 98),Z670⟩,⟨Z1345,(R (R Z4852 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6034,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z2947 57),Z7031,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z757,(R Z4176 u120 120),Z7810,Z757⟩,⟨Z1504,Z5065,Z1504,Z1504⟩,⟨(R Z2432 u103 103),(R (R (R Z6409 u34 34) u85 85) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3187,(R (R (R Z7217 u34 34) u85 85) u98 98),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,Z7399,(R u65 Z126 65)⟩,⟨(R u91 Z979 91),Z4596,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z5403,Z1656,Z1656⟩,⟨(R u36 Z2650 36),(R Z6807 u85 85),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z502,Z3696,(R (R Z7530 u34 34) u98 98),Z502⟩,⟨Z1164,(R (R Z4757 u8 8) u72 72),Z1164,Z1164⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z5801,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨Z2830,Z6947,Z2830,Z2830⟩⟩,⟨⟨Z686,(R (R Z4015 u8 8) u72 72),(R (R Z7688 u34 34) u98 98),Z686⟩,⟨(R u91 Z1381 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6092,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),Z7090,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,Z4227,Z776,Z776⟩,⟨(R u22 Z1520 22),(R Z5111 u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u44 Z2448 44),(R (R Z6494 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3206,(R (R Z7253 u34 34) u98 98),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3260,Z7301,(R u1 Z16 1)⟩,⟨Z813,(R Z4406 u120 120),Z813,Z813⟩,⟨(R u27 Z1559 27),Z5177,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2484 u108 108),(R (R Z6559 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3441,Z7439,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1029,(R Z4659 u120 120),Z1029,Z1029⟩,⟨(R u36 Z1828 36),(R Z5583 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2682,Z6858,Z2682,Z2682⟩⟩,⟨⟨(R u44 Z578 44),Z3824,(R (R (R Z7589 u34 34) u85 85) u98 98),(R u44 Z578 44)⟩,⟨(R u22 Z1203 22),(R (R Z4785 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5849 u120 120),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2872,Z6976,Z2872,Z2872⟩⟩,⟨⟨Z711,Z4052,(R (R Z7744 u34 34) u98 98),Z711⟩,⟨(R u91 Z1422 91),Z4912,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2369,Z6214,Z2369,Z2369⟩,⟨(R Z3103 u108 108),(R (R Z7131 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3277,Z7338,(R u65 Z32 65)⟩,⟨(R Z878 u85 85),Z4478,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,(R Z5281 u120 120),Z1606,Z1606⟩,⟨Z2578,Z6660,Z2578,Z2578⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3536,Z7476,(R (R Z348 u72 72) u103 103)⟩,⟨(R u22 Z1051 22),(R Z4710 u120 120),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u101 Z1899 101),(R Z5698 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2734 101),Z6915,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z618,Z3876,(R Z7621 u85 85),Z618⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4827 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z5954,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2935 121),Z7003,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,Z4142,(R (R Z7766 u34 34) u98 98),Z728⟩,⟨Z1477,Z5026,Z1477,Z1477⟩,⟨Z2406,Z6336,Z2406,Z2406⟩,⟨Z3158,Z7187,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3302,Z7372,(R Z87 u98 98)⟩,⟨(R Z934 u86 86),Z4528,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1644,(R Z5369 u120 120),Z1644,Z1644⟩,⟨Z2627,Z6767,Z2627,Z2627⟩⟩,⟨⟨Z475,Z3620,Z7509,Z475⟩,⟨(R u22 Z1109 22),(R (R Z4740 u8 8) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u37 Z1969 37),(R Z5747 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2804 u86 86),Z6932,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z674,(R (R Z3984 u8 8) u72 72),(R (R Z7651 u34 34) u98 98),Z674⟩,⟨Z1351,(R (R Z4858 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2276,(R Z6050 u85 85),Z2276,Z2276⟩,⟨(R u57 Z2951 57),(R (R Z7043 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z761,Z4182,Z7839,Z761⟩,⟨(R u22 Z1508 22),Z5076,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u44 Z2436 44),(R Z6418 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,Z7227,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z139,Z3372,(R Z7411 u85 85),Z139⟩,⟨Z989,(R Z4608 u120 120),Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5409,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2654,(R (R Z6819 u34 34) u98 98),Z2654,Z2654⟩⟩,⟨⟨Z508,Z3745,Z7543,Z508⟩,⟨Z1170,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1170,Z1170⟩,⟨(R u121 Z2100 121),Z5808,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2850,Z6951,Z2850,Z2850⟩⟩,⟨⟨Z690,(R (R Z4022 u8 8) u72 72),(R (R Z7693 u34 34) u98 98),Z690⟩,⟨(R u91 Z1385 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2332,(R (R Z6130 u34 34) u98 98),Z2332,Z2332⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7098 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z783,Z4242,Z783,Z783⟩,⟨Z1532,Z5125,Z1532,Z1532⟩,⟨(R u44 Z2452 44),Z6520,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3210,Z7259,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3265,(R Z7307 u85 85),(R u65 Z20 65)⟩,⟨Z822,Z4418,Z822,Z822⟩,⟨(R u27 Z1566 27),(R Z5187 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R (R Z6566 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3449,(R (R Z7445 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z1033,Z4668,Z1033,Z1033⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5596,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6887,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z593,Z3841,(R (R (R Z7594 u34 34) u85 85) u98 98),Z593⟩,⟨Z1210,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1210,Z1210⟩,⟨Z2209,(R Z5857 u120 120),Z2209,Z2209⟩,⟨Z2876,Z6983,Z2876,Z2876⟩⟩,⟨⟨Z715,Z4087,(R (R Z7754 u34 34) u98 98),Z715⟩,⟨(R u91 Z1426 91),Z4919,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,(R (R Z6256 u34 34) u98 98),Z2377,Z2377⟩,⟨(R u57 Z3118 57),(R (R Z7135 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3281,Z7349,(R u1 Z36 1)⟩,⟨Z898,(R Z4500 u120 120),Z898,Z898⟩,⟨Z1622,Z5292,Z1622,Z1622⟩,⟨(R Z2588 u98 98),Z6696,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u1 Z408 1),Z3570,(R Z7490 u85 85),(R u1 Z408 1)⟩,⟨(R u22 Z1097 22),(R Z4720 u120 120),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5703 u120 120),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2755,(R Z6919 u85 85),Z2755,Z2755⟩⟩,⟨⟨Z642,Z3881,(R Z7630 u85 85),Z642⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4838 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),(R (R Z5990 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2939 121),Z7022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4155,Z7771,Z739⟩,⟨(R Z1495 u85 85),Z5033,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,(R Z6350 u85 85),Z2414,Z2414⟩,⟨Z3174,(R (R Z7192 u34 34) u98 98),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3311 u120 120),Z7384,(R u1 Z99 1)⟩,⟨(R u27 Z945 27),(R Z4540 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,(R Z5386 u120 120),Z1648,Z1648⟩,⟨Z2641,Z6782,Z2641,Z2641⟩⟩,⟨⟨Z482,Z3663,Z7520,Z482⟩,⟨(R u22 Z1113 22),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u37 Z1973 37),Z5752,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2810,(R (R Z6936 u34 34) u98 98),Z2810,Z2810⟩⟩,⟨⟨Z678,(R (R Z3996 u8 8) u72 72),Z7665,Z678⟩,⟨Z1355,(R (R Z4871 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z6058,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z766,Z4198,Z7850,Z766⟩,⟨Z1512,Z5083,Z1512,Z1512⟩,⟨(R u44 Z2440 44),(R Z6432 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3198,Z7234,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z175,Z3380,(R Z7419 u85 85),Z175⟩,⟨Z1011,Z4616,Z1011,Z1011⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5415,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2658,Z6833,Z2658,Z2658⟩⟩,⟨⟨(R u91 Z541 91),Z3752,(R (R (R Z7568 u34 34) u85 85) u98 98),(R u91 Z541 91)⟩,⟨Z1183,(R (R Z4768 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2112,(R Z5813 u120 120),Z2112,Z2112⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6959 u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z699,(R (R Z4028 u8 8) u72 72),Z7699,Z699⟩,⟨(R u91 Z1390 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z6146,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7104 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z793,Z4252,Z793,Z793⟩,⟨Z1539,Z5135,Z1539,Z1539⟩,⟨Z2463,(R (R Z6536 u34 34) u98 98),Z2463,Z2463⟩,⟨Z3234,Z7279,Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3246,Z7290,(R u1 Z5 1)⟩,⟨(R Z802 u8 8),Z4288,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1549,Z5162,Z1549,Z1549⟩,⟨Z2471,(R (R Z6550 u34 34) u98 98),Z2471,Z2471⟩⟩,⟨⟨(R Z191 u100 100),Z3388,Z7426,(R Z191 u100 100)⟩,⟨Z1019,(R Z4636 u120 120),Z1019,Z1019⟩,⟨(R (R Z1813 u100 100) u103 103),Z5540,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u36 Z2663 36),(R (R Z6844 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u91 Z554 91),Z3776,(R Z7576 u85 85),(R u91 Z554 91)⟩,⟨(R Z1196 u85 85),(R (R Z4775 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2150,Z5820,Z2150,Z2150⟩,⟨Z2864,(R Z6967 u85 85),Z2864,Z2864⟩⟩,⟨⟨Z704,(R (R Z4038 u8 8) u72 72),(R (R Z7736 u34 34) u98 98),Z704⟩,⟨(R u27 Z1396 27),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),Z6178,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3089,Z7110,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3270,(R Z7321 u85 85),(R u65 Z25 65)⟩,⟨(R Z828 u72 72),Z4448,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1586 91),Z5192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z6588,Z2537,Z2537⟩⟩,⟨⟨(R Z298 u86 86),Z3469,(R (R Z7451 u34 34) u98 98),(R Z298 u86 86)⟩,⟨Z1038,(R Z4680 u120 120),Z1038,Z1038⟩,⟨(R u37 Z1885 37),Z5673,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),Z6905,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z608,Z3861,(R Z7603 u85 85),Z608⟩,⟨Z1232,(R (R Z4815 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2220 u108 108),(R Z5865 u120 120),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z6993 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z720,Z4112,(R (R Z7759 u34 34) u98 98),Z720⟩,⟨Z1446,Z5003,Z1446,Z1446⟩,⟨Z2382,Z6280,Z2382,Z2382⟩,⟨(R u121 Z3138 121),Z7173,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3288,(R (R Z7356 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z924,Z4512,Z924,Z924⟩,⟨Z1634,Z5331,Z1634,Z1634⟩,⟨(R Z2593 u98 98),(R (R Z6738 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3593,(R Z7498 u85 85),(R u65 Z443 65)⟩,⟨(R u22 Z1102 22),Z4730,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u101 Z1940 101),(R Z5721 u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u22 Z2771 22),Z6924,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z666,Z3891,(R (R Z7643 u34 34) u98 98),Z666⟩,⟨Z1329,(R (R Z4847 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6018,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2944 121),Z7028,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z753,Z4168,Z7806,Z753⟩,⟨Z1501,(R Z5051 u120 120),Z1501,Z1501⟩,⟨Z2427,Z6366,Z2427,Z2427⟩,⟨Z3182,Z7200,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z7395,(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z4550,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,Z5394,Z1653,Z1653⟩,⟨Z2647,(R (R Z6796 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨Z498,Z3691,(R (R Z7527 u34 34) u98 98),Z498⟩,⟨Z1152,(R (R Z4754 u8 8) u72 72),Z1152,Z1152⟩,⟨(R (R (R Z2058 u100 100) u103 103) u120 120),(R Z5798 u120 120),(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R (R Z2058 u100 100) u103 103) u120 120)⟩,⟨Z2824,Z6943,Z2824,Z2824⟩⟩,⟨⟨Z683,(R (R Z4006 u8 8) u72 72),Z7679,Z683⟩,⟨(R u91 Z1378 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6082,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),(R Z7082 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z773,Z4210,Z773,Z773⟩,⟨(R u22 Z1517 22),Z5103,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2445,Z6472,Z2445,Z2445⟩,⟨Z3203,(R (R Z7249 u34 34) u98 98),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3257,Z7296,(R u1 Z10 1)⟩,⟨Z807,Z4302,Z807,Z807⟩,⟨Z1553,(R Z5174 u120 120),Z1553,Z1553⟩,⟨Z2481,(R (R Z6555 u34 34) u98 98),Z2481,Z2481⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3415,Z7432,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z4644,Z1026,Z1026⟩,⟨(R u36 Z1825 36),(R Z5568 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2667 36),Z6848,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z560,Z3818,(R Z7585 u85 85),Z560⟩,⟨(R Z1200 u85 85),(R (R Z4781 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2166 u108 108),Z5837,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2869,Z6971,Z2869,Z2869⟩⟩,⟨⟨Z708,(R (R Z4046 u8 8) u72 72),(R (R Z7740 u34 34) u98 98),Z708⟩,⟨(R u27 Z1401 27),Z4907,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,(R (R Z6194 u34 34) u98 98),Z2365,Z2365⟩,⟨Z3100,(R (R Z7118 u34 34) u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3274,Z7332,(R u65 Z29 65)⟩,⟨(R u65 Z859 65),Z4468,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z5233,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2568,Z6628,Z2568,Z2568⟩⟩,⟨⟨(R Z323 u8 8),Z3508,Z7467,(R Z323 u8 8)⟩,⟨(R u22 Z1044 22),(R Z4696 u120 120),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u101 Z1892 101),Z5677,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2716 37),Z6909,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z615 u108 108),Z3873,(R Z7609 u85 85),(R Z615 u108 108)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z4823 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z5870 u120 120),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2932 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z724,Z4122,(R (R Z7763 u34 34) u98 98),Z724⟩,⟨Z1469,Z5021,Z1469,Z1469⟩,⟨Z2401,(R (R Z6311 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u121 Z3149 121),Z7179,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3296,(R (R Z7360 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R Z931 u86 86),Z4524,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1641,Z5354,Z1641,Z1641⟩,⟨Z2621,Z6761,Z2621,Z2621⟩⟩,⟨⟨Z459,Z3615,Z7503,Z459⟩,⟨(R u22 Z1106 22),(R (R Z4735 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u37 Z1960 37),(R Z5734 u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6929,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),(R (R Z7648 u34 34) u98 98),Z671⟩,⟨Z1347,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1347,Z1347⟩,⟨(R u44 Z2242 44),Z6038,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2948 57),Z7033,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,Z4178,Z7811,Z758⟩,⟨(R u22 Z1505 22),Z5066,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2433 u103 103),(R (R (R Z6410 u34 34) u85 85) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3188,(R Z7219 u85 85),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R (R Z7401 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),Z4600,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,(R Z5404 u120 120),Z1657,Z1657⟩,⟨Z2651,(R (R (R Z6808 u34 34) u85 85) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z504,Z3727,Z7536,Z504⟩,⟨Z1167,(R (R Z4759 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120),(R Z5803 u120 120),(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2831,Z6948,Z2831,Z2831⟩⟩,⟨⟨Z687,(R (R Z4016 u8 8) u72 72),(R (R Z7689 u34 34) u98 98),Z687⟩,⟨(R u91 Z1382 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),Z6094,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),(R Z7095 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z777,(R Z4238 u120 120),Z777,Z777⟩,⟨Z1527,Z5113,Z1527,Z1527⟩,⟨Z2449,(R (R Z6496 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3207,(R (R Z7254 u34 34) u98 98),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3262,Z7302,(R u1 Z17 1)⟩,⟨Z815,(R Z4407 u120 120),Z815,Z815⟩,⟨(R u27 Z1560 27),Z5180,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2485,(R (R Z6560 u34 34) u98 98),Z2485,Z2485⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3443,Z7440,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1030,(R Z4660 u120 120),Z1030,Z1030⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5584,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2688,Z6876,Z2688,Z2688⟩⟩,⟨⟨(R u44 Z580 44),Z3828,(R (R (R Z7591 u34 34) u85 85) u98 98),(R u44 Z580 44)⟩,⟨(R u22 Z1205 22),(R (R Z4787 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2170,Z5851,Z2170,Z2170⟩,⟨Z2873,Z6977,Z2873,Z2873⟩⟩,⟨⟨Z712,Z4054,(R (R Z7745 u34 34) u98 98),Z712⟩,⟨(R u91 Z1423 91),Z4913,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,(R Z6244 u85 85),Z2371,Z2371⟩,⟨Z3105,(R (R Z7132 u34 34) u98 98),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3278,(R (R Z7343 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z883,Z4480,Z883,Z883⟩,⟨Z1618,Z5282,Z1618,Z1618⟩,⟨Z2580,Z6666,Z2580,Z2580⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3563,Z7478,(R (R Z349 u72 72) u103 103)⟩,⟨Z1060,(R Z4712 u120 120),Z1060,Z1060⟩,⟨(R u101 Z1901 101),Z5699,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2738 101),Z6916,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z621,Z3877,(R Z7625 u85 85),Z621⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4831 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z5962,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2936 121),Z7006,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z729,Z4146,(R (R Z7767 u34 34) u98 98),Z729⟩,⟨Z1483,Z5027,Z1483,Z1483⟩,⟨Z2407,Z6338,Z2407,Z2407⟩,⟨Z3166,Z7188,Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z88,Z3303,Z7374,Z88⟩,⟨(R Z935 u86 86),Z4532,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1645,Z5382,Z1645,Z1645⟩,⟨Z2630,(R (R Z6769 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨Z478,Z3642,(R (R Z7512 u34 34) u98 98),Z478⟩,⟨(R u22 Z1110 22),(R (R Z4742 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u37 Z1970 37),(R Z5749 u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6933 u85 85),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z675,(R (R Z3988 u8 8) u72 72),Z7661,Z675⟩,⟨Z1352,(R (R Z4868 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u37 Z2278 37),(R Z6052 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z7053,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z763,Z4184,Z7840,Z763⟩,⟨(R u22 Z1509 22),Z5077,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2437,(R Z6419 u85 85),Z2437,Z2437⟩,⟨Z3195,(R (R Z7228 u34 34) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z141,Z3373,(R (R (R Z7413 u34 34) u85 85) u98 98),Z141⟩,⟨Z1001,Z4610,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5412 u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u36 Z2655 36),Z6821,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z509,Z3746,Z7554,Z509⟩,⟨Z1180,(R (R Z4765 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z5809,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6953,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z691,(R (R Z4023 u8 8) u72 72),(R (R Z7694 u34 34) u98 98),Z691⟩,⟨(R u91 Z1387 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R (R Z6131 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7099 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z784,Z4244,Z784,Z784⟩,⟨Z1533,Z5129,Z1533,Z1533⟩,⟨(R u44 Z2453 44),(R (R Z6533 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3211,Z7266,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3266,Z7308,(R u65 Z21 65)⟩,⟨(R Z824 u72 72),Z4420,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1571 27),(R Z5188 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R (R Z6568 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3451,(R (R Z7447 u34 34) u98 98),(R (R Z294 u72 72) u86 86)⟩,⟨Z1034,Z4670,Z1034,Z1034⟩,⟨(R u37 Z1879 37),Z5601,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2697 u100 100),Z6889,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z596,Z3854,(R (R (R Z7595 u34 34) u85 85) u98 98),Z596⟩,⟨(R u22 Z1212 22),(R (R Z4796 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2211,(R Z5858 u120 120),Z2211,Z2211⟩,⟨Z2877,Z6986,Z2877,Z2877⟩⟩,⟨⟨Z716,Z4092,(R (R Z7755 u34 34) u98 98),Z716⟩,⟨(R u91 Z1427 91),Z4943,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,Z6258,Z2378,Z2378⟩,⟨(R u57 Z3123 57),(R (R Z7136 u34 34) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3282,Z7350,(R u1 Z37 1)⟩,⟨(R u22 Z901 22),Z4502,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1626,Z5305,Z1626,Z1626⟩,⟨Z2589,Z6700,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z411 1),Z3572,(R (R (R Z7491 u34 34) u85 85) u98 98),(R u1 Z411 1)⟩,⟨(R u22 Z1098 22),Z4722,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u101 Z1933 101),(R Z5704 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u22 Z2757 22),Z6920,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z643,Z3882,(R (R Z7633 u34 34) u98 98),Z643⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4840 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z5992 u34 34) u98 98),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2940 121),Z7023,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z742,Z4156,Z7793,Z742⟩,⟨Z1496,(R Z5038 u120 120),Z1496,Z1496⟩,⟨Z2415,Z6355,Z2415,Z2415⟩,⟨Z3175,Z7193,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3312 u120 120),Z7385,(R u1 Z100 1)⟩,⟨(R u27 Z954 27),Z4542,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z5387,Z1649,Z1649⟩,⟨Z2642,(R (R Z6783 u34 34) u98 98),Z2642,Z2642⟩⟩,⟨⟨Z485,Z3666,(R (R Z7522 u34 34) u98 98),Z485⟩,⟨(R u22 Z1114 22),(R (R Z4749 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u37 Z1974 37),Z5789,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2811,Z6938,Z2811,Z2811⟩⟩,⟨⟨Z679,(R (R Z3998 u8 8) u72 72),Z7673,Z679⟩,⟨Z1356,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1356,Z1356⟩,⟨(R u101 Z2304 101),(R (R Z6062 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),(R Z7069 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z768,Z4202,Z768,Z768⟩,⟨Z1513,(R Z5084 u120 120),Z1513,Z1513⟩,⟨(R u44 Z2441 44),(R Z6438 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3199,(R (R Z7238 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z181,Z3382,(R Z7420 u85 85),Z181⟩,⟨Z1014,Z4620,Z1014,Z1014⟩,⟨Z1765,Z5416,Z1765,Z1765⟩,⟨(R u36 Z2659 36),(R (R Z6839 u34 34) u98 98),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u91 Z544 91),Z3754,(R Z7569 u85 85),(R u91 Z544 91)⟩,⟨Z1184,(R (R Z4770 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2117,Z5814,Z2117,Z2117⟩,⟨Z2860,(R Z6960 u85 85),Z2860,Z2860⟩⟩,⟨⟨Z700,(R (R Z4032 u8 8) u72 72),Z7719,Z700⟩,⟨(R u91 Z1391 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2350 u38 38),Z6150,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7106 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z796,Z4258,Z796,Z796⟩,⟨Z1542,Z5136,Z1542,Z1542⟩,⟨Z2464,(R (R Z6538 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3237,Z7280,Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,Z7293,(R u1 Z6 1)⟩,⟨(R Z803 u8 8),Z4296,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1550 u86 86),Z5163,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2475,(R (R Z6552 u34 34) u98 98),Z2475,Z2475⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3390,Z7428,(R (R Z192 u72 72) u100 100)⟩,⟨Z1021,Z4638,Z1021,Z1021⟩,⟨(R (R Z1814 u100 100) u103 103),Z5541,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u36 Z2664 36),(R (R Z6845 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u91 Z555 91),Z3780,(R (R (R Z7578 u34 34) u85 85) u98 98),(R u91 Z555 91)⟩,⟨(R Z1197 u85 85),(R (R Z4776 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2162,Z5822,Z2162,Z2162⟩,⟨Z2865,(R Z6968 u85 85),Z2865,Z2865⟩⟩,⟨⟨Z705,(R (R Z4040 u8 8) u72 72),(R (R Z7737 u34 34) u98 98),Z705⟩,⟨(R u27 Z1398 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,(R Z6182 u85 85),Z2358,Z2358⟩,⟨Z3093,Z7112,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3271,(R (R (R Z7322 u34 34) u85 85) u98 98),(R u65 Z26 65)⟩,⟨(R Z829 u72 72),(R Z4456 u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1590 91),Z5199,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6610,Z2541,Z2541⟩⟩,⟨⟨Z300,Z3470,(R (R Z7452 u34 34) u98 98),Z300⟩,⟨Z1039,Z4684,Z1039,Z1039⟩,⟨(R (R u37 Z1888 37) u38 38),Z5674,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2708 37),Z6906,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z612,Z3862,(R Z7606 u85 85),Z612⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4817 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2221 u108 108),Z5866,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6995 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z721,Z4115,(R (R Z7760 u34 34) u98 98),Z721⟩,⟨Z1447,(R Z5008 u120 120),Z1447,Z1447⟩,⟨Z2388,Z6304,Z2388,Z2388⟩,⟨(R u121 Z3142 121),Z7176,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3291,(R (R Z7357 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z925,Z4518,Z925,Z925⟩,⟨Z1635,Z5338,Z1635,Z1635⟩,⟨Z2594,Z6752,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z447 65),Z3596,(R Z7499 u85 85),(R u65 Z447 65)⟩,⟨(R u22 Z1103 22),Z4732,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u101 Z1941 101),Z5722,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2784,Z6926,Z2784,Z2784⟩⟩,⟨⟨Z668,(R (R Z3974 u8 8) u72 72),(R (R Z7644 u34 34) u98 98),Z668⟩,⟨Z1330,(R (R Z4848 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u44 Z2239 44),Z6026,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2945 121),Z7029,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z754,(R Z4174 u120 120),Z7807,Z754⟩,⟨(R u22 Z1502 22),(R Z5053 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2429 u103 103),Z6390,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3184,(R Z7202 u85 85),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,Z7397,(R u65 Z118 65)⟩,⟨(R u91 Z973 91),Z4552,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1654,(R Z5399 u120 120),Z1654,Z1654⟩,⟨Z2648,Z6797,Z2648,Z2648⟩⟩,⟨⟨Z499,Z3692,(R (R Z7528 u34 34) u98 98),Z499⟩,⟨Z1158,(R (R Z4755 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z5799,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2827,Z6944,Z2827,Z2827⟩⟩,⟨⟨Z684,(R (R Z4008 u8 8) u72 72),Z7680,Z684⟩,⟨(R u91 Z1379 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6086,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7084,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z774,Z4220,Z774,Z774⟩,⟨(R u22 Z1518 22),Z5104,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u44 Z2446 44),Z6484,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3204,(R (R Z7251 u34 34) u98 98),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3258,(R (R Z7297 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z809,Z4304,Z809,Z809⟩,⟨(R u27 Z1554 27),Z5175,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2482 u108 108),(R (R Z6556 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3417,(R (R Z7434 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1027,Z4652,Z1027,Z1027⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5581 u120 120),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2675,Z6850,Z2675,Z2675⟩⟩,⟨⟨Z565,Z3822,(R Z7586 u85 85),Z565⟩,⟨Z1201,(R (R Z4782 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5847 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2870,(R (R Z6972 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z709,(R (R Z4048 u8 8) u72 72),(R (R Z7742 u34 34) u98 98),Z709⟩,⟨(R u27 Z1403 27),Z4908,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R (R Z6196 u34 34) u98 98),Z2367,Z2367⟩,⟨(R Z3101 u108 108),(R (R Z7128 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3275,(R (R Z7333 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u65 Z866 65),Z4470,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z5277,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2571,Z6654,Z2571,Z2571⟩⟩,⟨⟨(R Z324 u8 8),Z3512,Z7474,(R Z324 u8 8)⟩,⟨(R u22 Z1046 22),Z4700,(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨(R u101 Z1893 101),Z5678,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2729 101),Z6911,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3874,(R Z7611 u85 85),(R Z616 u108 108)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4824 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2226 44),(R Z5871 u120 120),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2933 121),(R (R Z6999 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z726,Z4126,(R (R Z7764 u34 34) u98 98),Z726⟩,⟨Z1470,Z5022,Z1470,Z1470⟩,⟨Z2403,Z6316,Z2403,Z2403⟩,⟨(R u121 Z3150 121),Z7180,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3297,(R (R Z7361 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R Z932 u86 86),Z4526,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1642,Z5360,Z1642,Z1642⟩,⟨Z2623,Z6762,Z2623,Z2623⟩⟩,⟨⟨Z471,Z3616,Z7504,Z471⟩,⟨(R u22 Z1107 22),(R (R Z4737 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u37 Z1961 37),Z5735,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6930,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z672,(R (R Z3982 u8 8) u72 72),(R (R Z7649 u34 34) u98 98),Z672⟩,⟨Z1348,(R (R Z4856 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6044,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z2949 57),Z7034,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z759,Z4179,Z7835,Z759⟩,⟨Z1506,Z5072,Z1506,Z1506⟩,⟨(R Z2434 u103 103),(R (R (R Z6411 u34 34) u85 85) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3192,(R Z7223 u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,Z7405,(R u65 Z129 65)⟩,⟨(R u91 Z982 91),(R Z4605 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,Z5405,Z1658,Z1658⟩,⟨Z2652,(R Z6810 u85 85),Z2652,Z2652⟩⟩,⟨⟨Z506,Z3742,Z7540,Z506⟩,⟨Z1168,(R (R Z4761 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u121 Z2093 121),Z5804,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2845,(R (R Z6949 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z688,(R (R Z4018 u8 8) u72 72),(R (R Z7691 u34 34) u98 98),Z688⟩,⟨(R u91 Z1383 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,Z6098,Z2325,Z2325⟩,⟨Z2998,(R Z7096 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z778,(R Z4239 u120 120),Z778,Z778⟩,⟨Z1529,Z5115,Z1529,Z1529⟩,⟨Z2450,Z6510,Z2450,Z2450⟩,⟨Z3208,(R (R Z7255 u34 34) u98 98),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,Z7303,(R u1 Z18 1)⟩,⟨Z816,(R Z4408 u120 120),Z816,Z816⟩,⟨(R u27 Z1564 27),Z5184,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2486 u108 108),(R (R Z6562 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3445,Z7441,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1031,Z4662,Z1031,Z1031⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5586,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6880,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u44 Z583 44),Z3829,(R (R (R Z7592 u34 34) u85 85) u98 98),(R u44 Z583 44)⟩,⟨Z1206,(R (R Z4788 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2175 44),(R Z5853 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2874,Z6979,Z2874,Z2874⟩⟩,⟨⟨Z713,Z4078,(R (R Z7746 u34 34) u98 98),Z713⟩,⟨(R u91 Z1424 91),Z4914,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,Z6248,Z2374,Z2374⟩,⟨(R u57 Z3106 57),(R (R Z7133 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3279,Z7344,(R u65 Z34 65)⟩,⟨(R u22 Z894 22),Z4488,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1620,Z5283,Z1620,Z1620⟩,⟨Z2582,Z6678,Z2582,Z2582⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3564,Z7482,(R (R Z350 u72 72) u103 103)⟩,⟨Z1068,(R Z4716 u120 120),Z1068,Z1068⟩,⟨(R u101 Z1902 101),Z5700,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2740 101),Z6917,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z639,Z3879,(R Z7627 u85 85),Z639⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z5978 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2937 121),Z7010,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z732,Z4148,(R (R Z7768 u34 34) u98 98),Z732⟩,⟨Z1489,Z5029,Z1489,Z1489⟩,⟨Z2409,Z6340,Z2409,Z2409⟩,⟨Z3172,Z7190,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3306,Z7376,(R u1 Z89 1)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨Z1646,Z5383,Z1646,Z1646⟩,⟨Z2632,Z6774,Z2632,Z2632⟩⟩,⟨⟨Z480,Z3647,Z7513,Z480⟩,⟨(R u22 Z1111 22),(R (R Z4743 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u37 Z1971 37),Z5750,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2806,Z6934,Z2806,Z2806⟩⟩,⟨⟨Z676,(R (R Z3994 u8 8) u72 72),Z7662,Z676⟩,⟨Z1353,(R (R Z4869 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u37 Z2284 37),Z6054,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),Z7056,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z764,Z4186,Z7842,Z764⟩,⟨Z1510,Z5079,Z1510,Z1510⟩,⟨Z2438,(R Z6426 u85 85),Z2438,Z2438⟩,⟨Z3196,Z7230,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3375,(R Z7415 u85 85),(R u36 Z161 36)⟩,⟨Z1005,Z4612,Z1005,Z1005⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5413 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2656,Z6823,Z2656,Z2656⟩⟩,⟨⟨Z510,Z3749,Z7555,Z510⟩,⟨Z1181,(R (R Z4766 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2106 121),(R Z5811 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6956,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z694,(R (R Z4024 u8 8) u72 72),(R (R Z7695 u34 34) u98 98),Z694⟩,⟨(R u91 Z1388 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R (R Z6132 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7101 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z787,Z4246,Z787,Z787⟩,⟨Z1536,Z5131,Z1536,Z1536⟩,⟨(R u44 Z2454 44),(R (R Z6534 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3219,Z7267,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3267,(R (R Z7310 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R Z825 u72 72),Z4424,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5189 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z6570,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z295 u72 72),Z3456,(R (R Z7448 u34 34) u98 98),(R Z295 u72 72)⟩,⟨Z1035,Z4671,Z1035,Z1035⟩,⟨(R u37 Z1880 37),Z5623,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6891 u34 34) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z602,Z3858,(R (R (R Z7596 u34 34) u85 85) u98 98),Z602⟩,⟨(R u22 Z1214 22),(R (R Z4797 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2214,Z5861,Z2214,Z2214⟩,⟨Z2878,Z6988,Z2878,Z2878⟩⟩,⟨⟨Z717,Z4094,(R (R Z7756 u34 34) u98 98),Z717⟩,⟨(R u91 Z1428 91),Z4968,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2379,Z6262,Z2379,Z2379⟩,⟨(R u121 Z3132 121),Z7140,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3283,Z7351,(R u1 Z38 1)⟩,⟨Z911,Z4504,Z911,Z911⟩,⟨Z1627,(R Z5307 u120 120),Z1627,Z1627⟩,⟨(R Z2590 u98 98),Z6719,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3575,(R Z7492 u85 85),(R u65 Z434 65)⟩,⟨(R u22 Z1099 22),Z4724,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u101 Z1934 101),Z5705,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2764,Z6921,Z2764,Z2764⟩⟩,⟨⟨Z647,Z3883,Z7637,Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4842 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),Z6006,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),Z7024,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z747,Z4162,Z7796,Z747⟩,⟨(R Z1498 u85 85),Z5039,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2418,Z6358,Z2418,Z2418⟩,⟨Z3178,Z7196,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3314 u120 120),Z7386,(R u1 Z101 1)⟩,⟨(R u91 Z964 91),Z4544,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1650,Z5388,Z1650,Z1650⟩,⟨Z2644,Z6789,Z2644,Z2644⟩⟩,⟨⟨Z488,Z3670,(R (R Z7523 u34 34) u98 98),Z488⟩,⟨(R u22 Z1115 22),(R (R Z4750 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2011,(R Z5792 u120 120),Z2011,Z2011⟩,⟨Z2813,Z6940,Z2813,Z2813⟩⟩,⟨⟨Z680,(R (R Z4000 u8 8) u72 72),Z7674,Z680⟩,⟨Z1357,(R (R Z4873 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u101 Z2307 101),(R (R Z6064 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),Z7070,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z770,Z4204,Z770,Z770⟩,⟨(R u22 Z1514 22),Z5085,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u44 Z2442 44),Z6452,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3200,Z7242,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3384,Z7423,(R Z188 u72 72)⟩,⟨Z1015,Z4624,Z1015,Z1015⟩,⟨Z1791,Z5417,Z1791,Z1791⟩,⟨Z2660,(R (R Z6840 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u91 Z546 91),Z3756,(R Z7570 u85 85),(R u91 Z546 91)⟩,⟨Z1193,(R (R Z4771 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u44 Z2118 44),Z5815,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2861,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z701,(R (R (R Z4034 u8 8) u72 72) u120 120),Z7721,Z701⟩,⟨(R u91 Z1392 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u38 38),Z6156,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,Z7107,Z3052,Z3052⟩⟩,⟨⟨(R Z798 u8 8),Z4272,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1545,Z5139,Z1545,Z1545⟩,⟨Z2465,(R (R Z6540 u34 34) u98 98),Z2465,Z2465⟩,⟨Z3239,Z7281,Z3239,Z3239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3251,(R Z7294 u85 85),(R u1 Z7 1)⟩,⟨Z804,(R Z4298 u120 120),Z804,Z804⟩,⟨(R Z1551 u86 86),Z5165,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2476,(R (R Z6553 u34 34) u98 98),Z2476,Z2476⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3412,Z7429,(R (R Z193 u72 72) u100 100)⟩,⟨Z1022,Z4640,Z1022,Z1022⟩,⟨(R Z1815 u100 100),(R Z5555 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R (R Z6846 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z557 91),Z3783,(R Z7579 u85 85),(R u91 Z557 91)⟩,⟨(R Z1198 u85 85),(R (R Z4777 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5832 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2867,(R Z6969 u85 85),Z2867,Z2867⟩⟩,⟨⟨Z706,(R (R Z4042 u8 8) u72 72),(R (R Z7738 u34 34) u98 98),Z706⟩,⟨(R u27 Z1399 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2359,Z6188,Z2359,Z2359⟩,⟨Z3096,Z7113,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3272,(R Z7324 u85 85),(R u65 Z27 65)⟩,⟨Z830,Z4460,Z830,Z830⟩,⟨(R u91 Z1591 91),Z5201,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2554,Z6614,Z2554,Z2554⟩⟩,⟨⟨(R Z321 u8 8),Z3472,Z7462,(R Z321 u8 8)⟩,⟨Z1040,Z4688,Z1040,Z1040⟩,⟨(R u101 Z1890 101),Z5675,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2710 37),(R (R Z6907 u34 34) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z613 u108 108),Z3866,(R Z7607 u85 85),(R Z613 u108 108)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z4819 u8 8) u72 72),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u121 Z2930 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z722,Z4116,(R (R Z7761 u34 34) u98 98),Z722⟩,⟨Z1455,Z5009,Z1455,Z1455⟩,⟨Z2389,(R (R Z6309 u34 34) u98 98),Z2389,Z2389⟩,⟨(R u121 Z3143 121),Z7177,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3293,(R (R Z7358 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z929,Z4520,Z929,Z929⟩,⟨Z1636,Z5345,Z1636,Z1636⟩,⟨Z2600,(R (R Z6754 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z450 65),Z3613,Z7501,(R u65 Z450 65)⟩,⟨(R u22 Z1104 22),(R (R Z4733 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1957 u98 98),Z5723,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2796,Z6927,Z2796,Z2796⟩⟩,⟨⟨Z669,(R (R Z3976 u8 8) u72 72),(R (R Z7646 u34 34) u98 98),Z669⟩,⟨Z1344,(R (R Z4850 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6030,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2946,Z7030,Z2946,Z2946⟩⟩,⟨⟨Z755,(R Z4175 u120 120),Z7808,Z755⟩,⟨Z1503,Z5061,Z1503,Z1503⟩,⟨(R Z2430 u103 103),(R Z6406 u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3186,(R (R Z7205 u34 34) u98 98),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R Z7398 u85 85),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),Z4595,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1655,Z5400,Z1655,Z1655⟩,⟨Z2649,Z6798,Z2649,Z2649⟩⟩,⟨⟨Z501,Z3694,(R (R Z7529 u34 34) u98 98),Z501⟩,⟨Z1160,(R (R Z4756 u8 8) u72 72),Z1160,Z1160⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120),Z5800,(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2829,Z6945,Z2829,Z2829⟩⟩,⟨⟨Z685,(R (R Z4014 u8 8) u72 72),Z7683,Z685⟩,⟨(R u91 Z1380 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6088,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),(R (R Z7085 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z775,Z4226,Z775,Z775⟩,⟨Z1519,Z5106,Z1519,Z1519⟩,⟨(R u44 Z2447 44),Z6488,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3205,(R (R Z7252 u34 34) u98 98),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3259,Z7299,(R u1 Z15 1)⟩,⟨Z810,Z4404,Z810,Z810⟩,⟨(R u27 Z1558 27),Z5176,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2483 u108 108),(R (R Z6558 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3420,Z7438,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1028,(R Z4658 u120 120),Z1028,Z1028⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5582 u120 120),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2677,Z6857,Z2677,Z2677⟩⟩,⟨⟨Z576,Z3823,(R (R (R Z7588 u34 34) u85 85) u98 98),Z576⟩,⟨(R u22 Z1202 22),(R (R Z4783 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2168 u98 98),(R Z5848 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2871,Z6973,Z2871,Z2871⟩⟩,⟨⟨Z710,Z4050,(R (R Z7743 u34 34) u98 98),Z710⟩,⟨(R u91 Z1421 91),Z4910,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z6210,Z2368,Z2368⟩,⟨(R Z3102 u108 108),(R (R Z7129 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3276,Z7337,(R u65 Z31 65)⟩,⟨(R u65 Z872 65),Z4472,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1598 91),Z5278,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z6658,Z2574,Z2574⟩⟩,⟨⟨Z326,Z3519,Z7475,Z326⟩,⟨(R u22 Z1047 22),Z4708,(R u22 Z1047 22),(R u22 Z1047 22)⟩,⟨(R u101 Z1898 101),Z5679,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2732 101),Z6913,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z617 u108 108),Z3875,(R Z7620 u85 85),(R Z617 u108 108)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z4826 u8 8) u72 72),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u44 Z2227 44),Z5872,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2934 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z727,Z4140,(R (R Z7765 u34 34) u98 98),Z727⟩,⟨Z1476,(R Z5025 u120 120),Z1476,Z1476⟩,⟨Z2404,Z6332,Z2404,Z2404⟩,⟨Z3155,Z7182,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3300,Z7371,(R u65 Z69 65)⟩,⟨Z933,Z4527,Z933,Z933⟩,⟨Z1643,Z5366,Z1643,Z1643⟩,⟨Z2626,Z6765,Z2626,Z2626⟩⟩,⟨⟨Z472,Z3619,Z7506,Z472⟩,⟨(R u22 Z1108 22),(R (R Z4739 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u37 Z1962 37),Z5737,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6931,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z673,(R (R Z3983 u8 8) u72 72),(R (R Z7650 u34 34) u98 98),Z673⟩,⟨Z1350,(R (R Z4857 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u44 Z2246 44),Z6046,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2950 57),Z7036,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z760,Z4180,Z7836,Z760⟩,⟨Z1507,Z5074,Z1507,Z1507⟩,⟨Z2435,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2435,Z2435⟩,⟨Z3193,(R Z7225 u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z7408,(R u65 Z130 65)⟩,⟨Z985,(R Z4607 u120 120),Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5408 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2653 36),(R Z6812 u85 85),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z507,Z3743,Z7541,Z507⟩,⟨Z1169,(R (R Z4762 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u121 Z2096 121),(R Z5807 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2847,Z6950,Z2847,Z2847⟩⟩,⟨⟨Z689,(R (R Z4020 u8 8) u72 72),(R (R Z7692 u34 34) u98 98),Z689⟩,⟨(R u91 Z1384 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z780,(R Z4240 u120 120),Z780,Z780⟩,⟨Z1530,Z5118,Z1530,Z1530⟩,⟨Z2451,Z6514,Z2451,Z2451⟩,⟨Z3209,(R (R Z7256 u34 34) u98 98),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3264,Z7304,(R u65 Z19 65)⟩,⟨Z819,Z4412,Z819,Z819⟩,⟨(R u27 Z1565 27),Z5185,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2487 u108 108),(R (R Z6564 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z247,Z3446,(R (R Z7444 u34 34) u98 98),Z247⟩,⟨Z1032,Z4664,Z1032,Z1032⟩,⟨(R u36 Z1837 36),Z5587,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2695 u120 120),Z6886,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z592,Z3830,(R (R (R Z7593 u34 34) u85 85) u98 98),Z592⟩,⟨Z1208,(R (R Z4794 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨Z2875,(R (R Z6982 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨Z714,Z4080,(R (R Z7747 u34 34) u98 98),Z714⟩,⟨(R u91 Z1425 91),Z4918,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,(R (R Z6254 u34 34) u98 98),Z2376,Z2376⟩,⟨(R u57 Z3112 57),(R (R Z7134 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z35,Z3280,Z7347,Z35⟩,⟨(R u22 Z896 22),Z4492,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1621,Z5291,Z1621,Z1621⟩,⟨Z2585,Z6688,Z2585,Z2585⟩⟩,⟨⟨(R Z352 u103 103),Z3569,(R Z7489 u85 85),(R Z352 u103 103)⟩,⟨(R u22 Z1096 22),(R Z4718 u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u101 Z1903 101),(R Z5702 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,Z6918,Z2753,Z2753⟩⟩,⟨⟨Z640,Z3880,(R Z7629 u85 85),Z640⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4836 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5986,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2938 121),Z7011,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z733,Z4154,Z7770,Z733⟩,⟨(R Z1494 u85 85),(R Z5032 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2411,Z6344,Z2411,Z2411⟩,⟨Z3173,Z7191,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3309,Z7383,(R u1 Z92 1)⟩,⟨(R u27 Z941 27),(R Z4538 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,Z5385,Z1647,Z1647⟩,⟨Z2639,(R Z6780 u85 85),Z2639,Z2639⟩⟩,⟨⟨Z481,Z3661,Z7519,Z481⟩,⟨(R u22 Z1112 22),(R (R Z4744 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u37 Z1972 37),Z5751,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2808,Z6935,Z2808,Z2808⟩⟩,⟨⟨Z677,(R (R Z3995 u8 8) u72 72),Z7663,Z677⟩,⟨Z1354,(R (R Z4870 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u37 Z2285 37),Z6056,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),Z7057,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z765,Z4188,Z7846,Z765⟩,⟨(R u22 Z1511 22),Z5081,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2439,(R Z6430 u85 85),Z2439,Z2439⟩,⟨Z3197,Z7232,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3376,(R Z7418 u85 85),(R Z162 u8 8)⟩,⟨Z1008,Z4614,Z1008,Z1008⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5414 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2657 36),(R (R Z6829 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z511,Z3750,(R Z7567 u85 85),Z511⟩,⟨Z1182,(R (R Z4767 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2109 121),(R Z5812 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2856 u103 103) u120 120),Z6957,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z698,(R (R Z4026 u8 8) u72 72),(R (R Z7696 u34 34) u98 98),Z698⟩,⟨(R u91 Z1389 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7102 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z789,Z4250,Z789,Z789⟩,⟨Z1538,(R Z5134 u120 120),Z1538,Z1538⟩,⟨Z2455,(R (R Z6535 u34 34) u98 98),Z2455,Z2455⟩,⟨Z3233,Z7278,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3268,Z7312,(R u65 Z23 65)⟩,⟨Z826,Z4428,Z826,Z826⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z6578,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3458,(R (R Z7449 u34 34) u98 98),(R (R Z296 u72 72) u86 86)⟩,⟨Z1036,Z4672,Z1036,Z1036⟩,⟨(R u37 Z1881 37),(R Z5648 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6901,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z603,Z3859,(R Z7597 u85 85),Z603⟩,⟨(R u22 Z1216 22),(R (R Z4798 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2217 u108 108),(R Z5863 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2879,Z6989,Z2879,Z2879⟩⟩,⟨⟨Z718,Z4096,(R (R Z7757 u34 34) u98 98),Z718⟩,⟨(R u91 Z1429 91),Z4970,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,Z6270,Z2380,Z2380⟩,⟨(R u121 Z3136 121),Z7147,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3284,(R (R Z7353 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z913,Z4506,Z913,Z913⟩,⟨Z1628,(R Z5308 u120 120),Z1628,Z1628⟩,⟨(R Z2591 u98 98),(R (R Z6721 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3589,(R Z7493 u85 85),(R u65 Z437 65)⟩,⟨(R u22 Z1100 22),Z4726,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u101 Z1935 101),Z5706,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u22 Z2766 22),(R (R Z6922 u34 34) u98 98),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z656,Z3886,Z7638,Z656⟩,⟨Z1307,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2236 44),Z6010,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2942 121),Z7025,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z751,Z4163,Z7803,Z751⟩,⟨(R Z1499 u85 85),Z5040,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2420,(R (R Z6362 u34 34) u98 98),Z2420,Z2420⟩,⟨Z3180,Z7198,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3315 u120 120),Z7390,(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z4546,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1651,Z5389,Z1651,Z1651⟩,⟨Z2645,Z6790,Z2645,Z2645⟩⟩,⟨⟨Z491,Z3689,(R (R Z7525 u34 34) u98 98),Z491⟩,⟨Z1148,(R (R Z4751 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u36 Z2028 36),Z5793,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2815,Z6941,Z2815,Z2815⟩⟩,⟨⟨Z681,(R (R Z4002 u8 8) u72 72),Z7675,Z681⟩,⟨Z1358,(R (R Z4874 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u101 Z2310 101),Z6066,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),Z7071,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z771,Z4206,Z771,Z771⟩,⟨(R u22 Z1515 22),Z5086,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2443,(R (R Z6454 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3201,Z7244,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3385,(R (R Z7424 u34 34) u98 98),(R (R Z189 u72 72) u100 100)⟩,⟨Z1016,Z4628,Z1016,Z1016⟩,⟨Z1811,Z5530,Z1811,Z1811⟩,⟨(R u36 Z2661 36),(R (R Z6842 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u91 Z548 91),Z3757,(R Z7572 u85 85),(R u91 Z548 91)⟩,⟨Z1194,(R (R Z4772 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 Z2129 44),Z5816,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2862,(R Z6962 u85 85),Z2862,Z2862⟩⟩,⟨⟨Z702,(R (R (R Z4035 u8 8) u72 72) u120 120),(R (R Z7733 u34 34) u98 98),Z702⟩,⟨(R u91 Z1393 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2353 u38 38),Z6170,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u44 Z3069 44),(R (R Z7108 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z799 u8 8),Z4278,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1547 u86 86),Z5158,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2469,(R (R Z6546 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3240,Z7282,Z3240,Z3240⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39361 ok39361)
