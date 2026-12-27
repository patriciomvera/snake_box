import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s28038 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 70927023841377) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 1026927928967725100) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 96765009854512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 8707863089876363362336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 401441) (lf 3391773) (lf 401441) (lf 401441)) (node (lf 131404458762415) (lf 1080981571400237142) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 8560009904213916385294) (lf 5302181903) (lf 5302181903)) (node (lf 68727060930667) (lf 1071953475720052784) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 101165808427156) (lf 3293521) (lf 101165808427156) (lf 101165808427156)) (node (lf 466983) (lf 9371702679952213475356) (lf 466983) (lf 466983)) (node (lf 53332287332425) (lf 8191093040436098662420) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192107185) (lf 1153042459476590672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191075032088930599054) (lf 3408255) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135012671697354924) (lf 8265096218100487585864) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 9371950412022486253726) (lf 891797393983979546) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 113643749955258445950943288))) (node (node (node (lf 1597603) (lf 70926620958785) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 878307492533633076) (lf 3288670245) (lf 3288670245)) (node (lf 48933703852101) (lf 16576544836) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 90165322743844) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801187861) (lf 3326251) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688745) (lf 1117019164512288870) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 8117360104038119899150) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007368016167084) (lf 108857020432452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 981886983952629915) (lf 3277151) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 9297933724652820332584) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 1071938082557165588) (lf 14832853203) (lf 14832853203)) (node (lf 1007699) (lf 8781713150650979549278) (lf 1007699) (lf 1007699))) (node (node (lf 6509830169) (lf 1144021517937393688) (lf 6509830169) (lf 6509830169)) (node (lf 12953575599) (lf 9150593984532266614870) (lf 12953575599) (lf 12953575599)) (node (lf 53332555735073) (lf 7305649331493499338784) (lf 53332555735073) (lf 53332555735073)) (lf 16980599019))) (node (node (node (lf 581639) (lf 9482770506747171569856) (lf 581639) (lf 581639)) (node (lf 1044936280432255142) (lf 1135014320964337722) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 745549) (lf 129750358917200) (lf 745549) (lf 745549)) (node (lf 132506789404873) (lf 1153011673150914596) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6641530511650192507012) (lf 3440955) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 9371702677753190219800) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726246480931749908) (lf 999877188910710798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 999920069864292420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572230805) (lf 3244397) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622745) (lf 9150422822457658785832) (lf 12416622745) (lf 12416622745)) (node (lf 105181121517887267174711324) (lf 6493974574551758274586) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 9224480056518695862450)) (node (node (lf 1008911880453062808) (lf 878307491057238046) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268019740704) (lf 1112518860265586708) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106993846205060452603936802) (lf 8781442900588476366880) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 14020102025499227553884))) (node (node (node (lf 13691617436) (lf 3211535) (lf 13691617436) (lf 13691617436)) (node (lf 11879686309) (lf 1035937878545055816) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 6051225688587089690638) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1062946276330995760) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 8412670144302153367576) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 6493974571253223391252) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202577) (lf 1071965570347958342) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 52228882915343) (lf 3375481) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953542829) (lf 9372080988917983051816) (lf 12953542829) (lf 12953542829)) (node (lf 105785658228184424664186958) (lf 8191093043734633545754) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980549861)) (node (node (lf 88255274378863047984037892) (lf 963877533915988008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1112510064977739808) (lf 565315) (lf 565315)) (node (lf 107598678058756990325784612) (lf 8781541979780278698016) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 70927023726655)))) (node (node (node (node (lf 286739) (lf 70927023808577) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 878300895061114926) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 990890336124108848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777123) (lf 8781713116566119088160) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1225023082331373582) (lf 3178785) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 855780697969049742) (lf 1026943873429831776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972615) (lf 6493992582353198022670) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930605) (lf 1044931877553242160) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 32437539397651) (lf 3359063) (lf 32437539397651) (lf 32437539397651)) (node (lf 93696104730989123072213014) (lf 9371846795140289593372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 48933972287513) (lf 792714903646765076) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303419347177) (lf 1062977062656868432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1318945) (lf 878296495538143256) (lf 1318945) (lf 1318945)) (node (lf 1135012671294636188) (lf 9371909869724328706120) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010329693) (lf 999883785980477466) (lf 70925010329693) (lf 70925010329693)) (lf 141303956185273))) (node (node (node (lf 303109) (lf 141304358904033) (lf 303109) (lf 303109)) (node (lf 7046832169) (lf 1026927929504596020) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 135802974240838) (lf 5973286981) (lf 5973286981)) (node (lf 66527500754985) (lf 1044925280483311652) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371656237060) (lf 3391797) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288703017) (lf 1135039060579942512) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 8781442890692871716878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298240007367613317292) (lf 1062958370958917700) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143888236565) (lf 3309923) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 8486285992607378423848) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 999880487445594132) (lf 16846151899) (lf 16846151899)) (lf 2007267)) (node (node (lf 88521357631641) (lf 878307490923020316) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 792711603165724686) (lf 12819325087) (lf 12819325087)) (node (lf 70925010214945) (lf 8191093047033168429088) (lf 70925010214945) (lf 70925010214945)) (lf 17114816731))) (node (node (node (lf 13355835527) (lf 3162371) (lf 13355835527) (lf 13355835527)) (node (lf 7181033517) (lf 1008913531800387648) (lf 7181033517) (lf 7181033517)) (node (lf 12175328519692063703106) (lf 140749501890640) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 128108608430249) (lf 8560280132286187012132) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957683957892) (lf 3375425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 7379481339386699038744) (lf 132503030833321) (lf 132503030833321)) (node (lf 120960574963860) (lf 1152999578523009038) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372026984762366017742) (lf 1153042459476590660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805813397) (lf 3211631) (lf 10805813397) (lf 10805813397)) (node (lf 16711688377) (lf 7822284270745919422504) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 720660608680460314) (lf 139103322218709) (lf 139103322218709)) (lf 8121131093)) (node (node (lf 15235063971) (lf 1080971123556745246) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 98416626106394) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 87966836359200) (lf 1876069) (lf 1876069)) (lf 16980599021))) (node (node (node (lf 9961593105864873598982) (lf 3277077) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1417381) (lf 1144024264971190339) (lf 1417381) (lf 1417381)) (node (lf 6241755205) (lf 693632413846421518) (lf 6241755205) (lf 6241755205)) (node (lf 1925227) (lf 891809489148756016) (lf 1925227) (lf 1925227))) (node (node (lf 2214797333) (lf 3260743) (lf 2214797333) (lf 2214797333)) (node (lf 31339638464533) (lf 9371900836136794882072) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 720657310145576980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129722695761) (lf 8781641079862801956934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357615247) (lf 3473785) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980074677) (lf 9371846803936382615596) (lf 16980074677) (lf 16980074677)) (node (lf 140202833862871) (lf 792718202181648410) (lf 140202833862871) (lf 140202833862871)) (lf 16443547829)) (node (node (lf 125906229436579) (lf 1080956277062393896) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630403) (lf 1153019921635999776) (lf 1630403) (lf 1630403)) (node (lf 134705812644005) (lf 999887084515360800) (lf 134705812644005) (lf 134705812644005)) (lf 141304358887647)))) (node (node (node (node (lf 1204357) (lf 70926889590897) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 963877534318641198) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 1044933531652653104) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 792723699739787300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570256915) (lf 3375401) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715618958) (lf 1135030264486920288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 8191093037137563779086) (lf 14966972559) (lf 14966972559)) (node (lf 110016382146554406048989228) (lf 8707854091473201627184) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 50031738707987) (lf 3539287) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515671) (lf 9371846796239801221150) (lf 1515671) (lf 1515671)) (node (lf 66526963769369) (lf 8707655917696434176020) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153054011731837160) (lf 999920069864292440) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 35736342749209) (lf 900827138058944536) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 9371981927318366765128) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018337) (lf 1153006175592775706) (lf 53332690018337) (lf 53332690018337)) (lf 1121531563521933496))) (node (node (node (lf 4630814725) (lf 141304224751841) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289447) (lf 1135014320561684532) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047094345) (lf 120952453726259) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 8117459195324550135844) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 86321931657349) (lf 3522869) (lf 86321931657349) (lf 86321931657349)) (node (lf 7583703085) (lf 1144052856904466556) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 990869989521653774) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826572574823) (lf 122052099571780) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1279039888305635348) (lf 3539301) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120639541) (lf 6862999535715749363752) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 1153002877057892372) (lf 1810525) (lf 1810525)) (lf 2023635)) (node (node (lf 123705863954585) (lf 1008913529384468508) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 135799216144398) (lf 17114325151) (lf 17114325151)) (node (lf 141302345474209) (lf 792721499911225376) (lf 141302345474209) (lf 141302345474209)) (lf 9372081034554964132026))) (node (node (node (lf 335897) (lf 3326211) (lf 335897) (lf 335897)) (node (lf 1342130966965370924) (lf 1116999922857476160) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 5903624714399380570126) (lf 1925325) (lf 1925325)) (node (lf 136904835899593) (lf 8707908128071660404772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838675991) (lf 3506497) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497320616) (lf 7379535382582227583000) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134155184283796) (lf 8707908115977032499214) (lf 134155184283796) (lf 134155184283796)) (node (lf 9372026984762097385646) (lf 1153049056546455620) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14832378013) (lf 3342703) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 9371810772940340330536) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344076) (lf 8707583863400931000346) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8389566517)) (node (node (lf 29140078370853) (lf 878297596123529256) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559281) (lf 806241101060374560) (lf 17248559281) (lf 17248559281)) (node (lf 59930430971973) (lf 1062937480237973536) (lf 59930430971973) (lf 59930430971973)) (lf 17249050861))) (node (node (node (lf 113261375897743) (lf 3424537) (lf 113261375897743) (lf 113261375897743)) (node (lf 1433647) (lf 1026937276360065108) (lf 1433647) (lf 1433647)) (node (lf 1810637) (lf 6051252710184853962766) (lf 1810637) (lf 1810637)) (node (lf 876643) (lf 8707755012281399296048) (lf 876643) (lf 876643))) (node (node (lf 84628054252200188107210772) (lf 3195211) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568007182266614972436) (lf 7379409283991684235292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106603593) (lf 8707583860102396117012) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129722499121) (lf 127550328864848) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 105014166282383) (lf 3219847) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953493661) (lf 8412616113201252728878) (lf 12953493661) (lf 12953493661)) (node (lf 140202699612375) (lf 8707655920994969059354) (lf 140202699612375) (lf 140202699612375)) (lf 974951)) (node (node (lf 125906229469349) (lf 1135014319756378152) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 891811143516471332) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1099005867797004452) (lf 1153009474127659040) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1335431) (lf 70926889525313) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1080971124630487086) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 108863664209988) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 8560081973902582349860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 1117018065000661092) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096337) (lf 792711604306575374) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823917) (lf 8707908134668730171440) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10404369013426501148690) (lf 3277149) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466519) (lf 7084324435803647606824) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 81369766592532) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011597586608) (lf 8707863122861712195676) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 4362346525) (lf 1026927927625547800) (lf 4362346525) (lf 4362346525)) (node (lf 8523341883) (lf 8265105231896812109908) (lf 8523341883) (lf 8523341883)) (node (lf 53332555800657) (lf 8781650062872800903194) (lf 53332555800657) (lf 53332555800657)) (lf 8389615707))) (node (node (node (lf 1105927) (lf 141303956250817) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 1008913531397734458) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15570903238) (lf 127555362160720) (lf 15570903238) (lf 15570903238)) (node (lf 108807456308923179341512744) (lf 999889283538616356) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108257235077) (lf 3473719) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583834161) (lf 7379454317788934766616) (lf 7583834161) (lf 7583834161)) (node (lf 51132995510293) (lf 1152999578522910734) (lf 51132995510293) (lf 51132995510293)) (node (lf 110620845065368920025317422) (lf 140746078945348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805813403) (lf 3457383) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 9297969753449839362088) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 8707863083279293595668) (lf 68725718556701) (lf 68725718556701)) (lf 2056371)) (node (node (lf 123708011454617) (lf 1135014318951071772) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806208975238511067168) (lf 1112477078823108628) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 140752589668512) (lf 8117360113933724549152) (lf 140752589668512) (lf 140752589668512)) (lf 70926889492573))) (node (node (node (lf 9740205152083657146372) (lf 3178761) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 7315267629) (lf 963880284506996808) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 666610815545278478) (lf 1794243) (lf 1794243)) (node (lf 136905372803241) (lf 96762929381424) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268893319) (lf 3195205) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564863656) (lf 8412616101106624823320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232641470535) (lf 6493947549655459119124) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926084202605) (lf 990900775847329862) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1810589) (lf 3359091) (lf 1810589) (lf 1810589)) (node (lf 12819325083) (lf 9150593959243499175976) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 738675005847797786) (lf 1826911) (lf 1826911)) (lf 16980582645)) (node (node (lf 55528894341157) (lf 864783491928686632) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695649) (lf 1112497970349654048) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162274341) (lf 8117459193125526880288) (lf 59930162274341) (lf 59930162274341)) (lf 16980484317))) (node (node (node (lf 663567) (lf 3244315) (lf 663567) (lf 663567)) (node (lf 7449468943) (lf 1135023667417153620) (lf 7449468943) (lf 7449468943)) (node (lf 7449747535) (lf 720654011073822734) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 990888681219424304) (lf 16040943843) (lf 16040943843))) (node (node (lf 87971199107220) (lf 3342667) (lf 87971199107220) (lf 87971199107220)) (node (lf 12148056213) (lf 7822176177757792567324) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348761) (lf 738671707312914452) (lf 53332287348761) (lf 53332287348761)) (node (lf 111225898279995991730552880) (lf 999920069864292432) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 122606218076303) (lf 3441021) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980025517) (lf 8855337977568157040698) (lf 16980025517) (lf 16980025517)) (node (lf 8265145767599913156766) (lf 990876586591420442) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2023655)) (node (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 98418102403120) (lf 1630279) (lf 1630279)) (node (lf 61029942616163) (lf 8560280130087163756576) (lf 61029942616163) (lf 61029942616163)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 155655) (lf 70927023841345) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1080971124496269356) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 135801497845808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 8781650066171335786528) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 663585) (lf 3490077) (lf 663585) (lf 663585)) (node (lf 131403519221903) (lf 1117010368419266646) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 8707583856803861233678) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 1153018270220681264) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1269787) (lf 3277139) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 7822194192156302082076) (lf 516135) (lf 516135)) (node (lf 66526963769429) (lf 8560027921910960783380) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303419363561) (lf 1062971565098647632) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671697354908) (lf 8412670170690432434248) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1843297) (lf 8781541976481743814682) (lf 1843297) (lf 1843297)) (lf 113643749955258445950812216))) (node (node (node (lf 873787397950718084) (lf 70926084087873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128485) (lf 900827139937992756) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 129754385449028) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 90165859614756) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83417800140907063963435012) (lf 3457327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 1135033563021803622) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 8191147080333092323342) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 108857557303364) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983818403986) (lf 3318163) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023591) (lf 9371720700947792756776) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 891794095449096212) (lf 16846135515) (lf 16846135515)) (lf 111830139851395718072385586)) (node (node (lf 53330676293657) (lf 878294296783290396) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 9150621006130030886998) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313249) (lf 738678305187987488) (lf 70925010313249) (lf 70925010313249)) (lf 16980599003))) (node (node (node (lf 4764852231) (lf 9482770506746634698944) (lf 4764852231) (lf 4764852231)) (node (lf 1044936280432255140) (lf 900827140743299136) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876621) (lf 135805524607056) (lf 876621) (lf 876621)) (node (lf 132506789404841) (lf 990882084149723172) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822122132367603810436) (lf 3506491) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 7379472332187444281368) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 1044913185855504398) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735727) (lf 1044956066809086020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286299) (lf 3309933) (lf 1286299) (lf 1286299)) (node (lf 16711622837) (lf 9297996775047603634216) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715324264476) (lf 720660607338283034) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 2007157)) (node (node (lf 303139) (lf 900827138461597726) (lf 303139) (lf 303139)) (node (lf 11806492703664302850080) (lf 806232304564568090) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15504023779) (lf 9445525687243228184608) (lf 15504023779) (lf 15504023779)) (lf 14020102025498824900700))) (node (node (node (lf 112161730035844) (lf 3490065) (lf 112161730035844) (lf 112161730035844)) (node (lf 1450157) (lf 1080973874818842696) (lf 1450157) (lf 1450157)) (node (lf 5436448837) (lf 6493947546356924235790) (lf 5436448837) (lf 5436448837)) (node (lf 9150634525732254580904) (lf 1071953475719954480) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 8486457120597125791768) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 720657308803399700) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084202545) (lf 1044943972181147718) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 86441664369572614550798358) (lf 3408249) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542813) (lf 7822203208151649861676) (lf 12953542813) (lf 12953542813)) (node (lf 105784551419033653416149022) (lf 8560027925209495666714) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980549845)) (node (node (lf 88255274414891845003001860) (lf 1008913530189774888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 1062947929088426016) (lf 581699) (lf 581699)) (node (lf 130307766132963) (lf 9445624766435030515744) (lf 130307766132963) (lf 130307766132963)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 548883) (lf 70927023743073) (lf 548883) (lf 548883)) (node (lf 11342766243) (lf 878307492130979886) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 1112510066051481648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 9445795903220870905888) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410598) (lf 1035951072684589152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 738668408778031118) (lf 16040714439) (lf 16040714439)) (node (lf 68726792429645) (lf 1062946276331159600) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515699) (lf 8265096193911231774748) (lf 1515699) (lf 1515699)) (node (lf 66526426865689) (lf 792714904183635988) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507057856689) (lf 1071986461069115472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18144022470681) (lf 878297595049787416) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 9371954905720602493000) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 1044919782925271066) (lf 53332690051105) (lf 53332690051105)) (lf 1153058410315284712))) (node (node (node (lf 565253) (lf 141304358904001) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 1035935128759353396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047028805) (lf 1062958375723958342) (lf 7047028805) (lf 7047028805)) (node (lf 57731273269289) (lf 1062939679261229092) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86321931657363) (lf 3424565) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 1144046259834699888) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 9445525677347623534606) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1071965570347876420) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521691) (lf 3391845) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 9150368779262130241576) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 1044916484390387732) (lf 14967070875) (lf 14967070875)) (lf 2007251)) (node (node (lf 106113677910173) (lf 900827138327379996) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 806241099852414990) (lf 17114325179) (lf 17114325179)) (node (lf 106390194929471083827036192) (lf 8560027928508030550048) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 17114816699))) (node (node (node (lf 13355901063) (lf 3195139) (lf 13355901063) (lf 13355901063)) (node (lf 3959791651) (lf 1026927930309902400) (lf 3959791651) (lf 3959791651)) (node (lf 1695949) (lf 1062970470351863900) (lf 1695949) (lf 1695949)) (node (lf 136905372803301) (lf 8707854084876131860516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7822230220957885309060) (lf 3408193) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 7822203197156533583896) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 8707854072781503954958) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762366017710) (lf 1062971565098647620) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10805813397) (lf 3260783) (lf 10805813397) (lf 10805813397)) (node (lf 12416524441) (lf 8265006128515753967656) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 8117288053041151606810) (lf 123709890928797) (lf 123709890928797)) (lf 8121131061)) (node (node (lf 1351717) (lf 1116999920575774750) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 135800021450778) (lf 12953526449) (lf 12953526449)) (node (lf 59930430972003) (lf 990879885126303776) (lf 59930430972003) (lf 59930430972003)) (lf 141304224719085))) (node (node (node (lf 95668115988614) (lf 3326229) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906218149) (lf 1144024269602144328) (lf 15906218149) (lf 15906218149)) (node (lf 7315497029) (lf 8191048001141289992206) (lf 7315497029) (lf 7315497029)) (node (lf 7449976939) (lf 8117459201921619902512) (lf 7449976939) (lf 7449976939))) (node (node (lf 48930482233365) (lf 3293511) (lf 48930482233365) (lf 48930482233365)) (node (lf 64324987297813) (lf 8265105198911463276568) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 8117288049742616723476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 62129722695729) (lf 8781650087062056714310) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014166282395) (lf 3506553) (lf 105014166282395) (lf 105014166282395)) (node (lf 12550774941) (lf 8486529189186280128556) (lf 12550774941) (lf 12550774941)) (node (lf 123710025162911) (lf 792718202718519322) (lf 123710025162911) (lf 123710025162911)) (lf 16443416757)) (node (node (lf 99517413531813) (lf 1080971124227833896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1153057305031344160) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611234) (lf 1044923081460154400) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358887615)))) (node (node (node (node (lf 1335429) (lf 70926889590881) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1008913530592428078) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964805) (lf 1062947930162167856) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 792723700276658212) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3408169) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664227982) (lf 1144037463741677664) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 8560027918612425900046) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630434348) (lf 8781641067768174051376) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10404224882845128286226) (lf 3211609) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023609) (lf 6420241649148895789096) (lf 2023609) (lf 2023609)) (node (lf 66526426767385) (lf 8781442893991406600212) (lf 66526426767385) (lf 66526426767385)) (node (lf 1085498367919587504) (lf 1062970465587003480) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 53328528793625) (lf 954870333587488792) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 9372026963314640552008) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329681) (lf 8707854079378573721626) (lf 70925010329681) (lf 70925010329681)) (lf 1153058410315186360))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1220741) (lf 1220741)) (node (lf 101716705222821) (lf 878307492936286266) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047159881) (lf 120958292295760) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 8781541981979301953572) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477609) (lf 7822122132363240767512) (lf 4362477609) (lf 4362477609)) (node (lf 51133264076869) (lf 1044913185855406094) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856897071) (lf 127550328799300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1279072873855819802) (lf 3359079) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 4362543145) (lf 7084360464600666636328) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057755) (lf 990873288056700948) (lf 68725987057755) (lf 68725987057755)) (lf 2023603)) (node (node (lf 123708011454623) (lf 1026927927893983260) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 1062947927880466446) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 7305703374689027883040) (lf 140752589668572) (lf 140752589668572)) (lf 2072701))) (node (node (node (lf 598041) (lf 3514795) (lf 598041) (lf 598041)) (node (lf 1342130966965354530) (lf 1135014321366990912) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695939) (lf 6051198666989325418510) (lf 1695939) (lf 1695939)) (node (lf 136904835899561) (lf 8781695104366632828964) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838725143) (lf 3522881) (lf 5838725143) (lf 5838725143)) (node (lf 1080961229026328744) (lf 7822284261949826400280) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 8781713106670514438158) (lf 1761367) (lf 1761367)) (node (lf 9372022478413690945710) (lf 1071986461069115460) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286293) (lf 3441009) (lf 1286293) (lf 1286293)) (node (lf 4228341787) (lf 7822320299542938452008) (lf 4228341787) (lf 4228341787)) (node (lf 8265136760400524181660) (lf 8781370839695903424538) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 7852564565)) (node (node (lf 55528357437477) (lf 810740296400142376) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559265) (lf 1112485875721568288) (lf 17248559265) (lf 17248559265)) (node (lf 59930430971941) (lf 1071944679626932256) (lf 59930430971941) (lf 59930430971941)) (lf 17249050845))) (node (node (node (lf 927837191354310790) (lf 3490073) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719375) (lf 1035944475614822484) (lf 3288719375) (lf 3288719375)) (node (lf 1941709) (lf 6493974567954688507918) (lf 1941709) (lf 1941709)) (node (lf 16040960235) (lf 8781541988576371720240) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622757) (lf 6641584557038233780252) (lf 12416622757) (lf 12416622757)) (node (lf 66526426882133) (lf 8781370836397368541204) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926084153393) (lf 129749620555856) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 122606352326799) (lf 3375485) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953428125) (lf 9371846805035894243374) (lf 12953428125) (lf 12953428125)) (node (lf 122610245099679) (lf 8781442897289941483546) (lf 122610245099679) (lf 122610245099679)) (lf 974935)) (node (node (lf 125906229502117) (lf 1144021519011135528) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 98417297195044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 990879885126467616) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9445881521099734106302)))) (node (node (node (node (lf 1597575) (lf 70926889394241) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1116999921649516590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 5369266227) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8707655926492527198244) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688749) (lf 1135032463510175844) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298487368) (lf 7305703364793423233038) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104396091565) (lf 8781695110963702595632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564839) (lf 8264916056523206393896) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 990873288056537108) (lf 6241869851) (lf 6241869851)) (node (lf 1007733) (lf 8781650099156684619868) (lf 1007733) (lf 1007733))) (node (node (lf 6509830173) (lf 1080971123154092056) (lf 6509830173) (lf 6509830173)) (node (lf 4228243487) (lf 9150548947436481200212) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313305) (lf 8781713113267584204826) (lf 70925010313305) (lf 70925010313305)) (lf 8389615675))) (node (node (node (lf 122887) (lf 141303956119745) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 1026927929907249210) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15570903238) (lf 135805256138832) (lf 15570903238) (lf 15570903238)) (node (lf 132506789404901) (lf 1044925280483409956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117110136316053) (lf 3506487) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191848) (lf 7822176175558769311768) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 64327672045589) (lf 891790796914212878) (lf 64327672045589) (lf 64327672045589)) (node (lf 110621361578709332567638062) (lf 120952453791812) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10805813403) (lf 3309929) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 9371756729744811786280) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715726983244) (lf 8781650059574266019860) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1859795)) (node (node (lf 864779649745649816) (lf 1144021518205829148) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11806492703664705568816) (lf 98416223453204) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140752589652128) (lf 8191147090228696973344) (lf 140752589652128) (lf 140752589652128)) (lf 68727329366109))) (node (node (node (lf 11544002692) (lf 3227913) (lf 11544002692) (lf 11544002692)) (node (lf 7315234853) (lf 1008916274136809539) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 8191020979543525720078) (lf 1925315) (lf 1925315)) (node (lf 132506789159081) (lf 990888681219326000) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429659287) (lf 3227973) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 9371846792941266337816) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151126) (lf 693635711844433940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946257) (lf 999907975236288582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 8855464068462118993960) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701911) (lf 738675006653104154) (lf 69825498701911) (lf 69825498701911)) (lf 16712114405)) (node (node (lf 55528357404677) (lf 878307491728326696) (lf 55528357404677) (lf 55528357404677)) (node (lf 141300197630113) (lf 98417028759584) (lf 141300197630113) (lf 141300197630113)) (node (lf 64328208785445) (lf 8191246169420499304480) (lf 64328208785445) (lf 64328208785445)) (lf 9445872513900345131228))) (node (node (node (lf 3288604687) (lf 3277083) (lf 3288604687) (lf 3288604687)) (node (lf 91277957943850287122137102) (lf 1144030866671910996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 720654011610693646) (lf 5436465167) (lf 5436465167)) (node (lf 16846282987) (lf 999895880608383024) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278484) (lf 3178833) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16443154597) (lf 8264898035527627112476) (lf 16443154597) (lf 16443154597)) (node (lf 66526426882121) (lf 738671708118220820) (lf 66526426882121) (lf 66526426882121)) (node (lf 111225898279994892218925104) (lf 1044956066809086032) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 122606218043535) (lf 3539325) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980025501) (lf 9371846811632964010042) (lf 16980025501) (lf 16980025501)) (node (lf 9371954918371161194654) (lf 999883785980379162) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2023639)) (node (node (lf 8412490009117514285188) (lf 954870334929666092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 891811144321777712) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273482279) (lf 8707854082677108604960) (lf 57731273482279) (lf 57731273482279)) (lf 2105473))))) (node (node (node (node (node (lf 286727) (lf 70927023808625) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 1116999921515298860) (lf 3154452519) (lf 3154452519)) (node (lf 127008023109831) (lf 98418102566960) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 9445732852826087604256) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 663601) (lf 3440927) (lf 663601) (lf 663601)) (node (lf 131403384938639) (lf 1135024766928781398) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 8781370833098833657870) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930661) (lf 990888681219489840) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 32437673631771) (lf 3293523) (lf 32437673631771) (lf 32437673631771)) (node (lf 516119) (lf 8412490002516081475612) (lf 516119) (lf 516119)) (node (lf 53332287332377) (lf 8781388850795878055956) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507192074417) (lf 1071978764487606352) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104910) (lf 878288798956634136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135012671697289372) (lf 9371900862525073948744) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 53332690051161) (lf 84668301574170) (lf 53332690051161) (lf 53332690051161)) (lf 113643491687329514818043960))) (node (node (node (lf 1089541) (lf 141304359002353) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 954870335466537012) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 135805524607044) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 990882084149559332) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703087) (lf 1144040762276560998) (lf 7583703087) (lf 7583703087)) (node (lf 14698602707) (lf 8560081961807954444302) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368015970476) (lf 990900775847247940) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983952621714) (lf 3490145) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 7379481348182792060968) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 81369766690836) (lf 14832853147) (lf 14832853147)) (lf 2023669)) (node (node (lf 6510092321) (lf 774704902311346204) (lf 6510092321) (lf 6510092321)) (node (lf 17114341567) (lf 806232303759261710) (lf 17114341567) (lf 17114341567)) (node (lf 70925010280529) (lf 738678305724858400) (lf 70925010280529) (lf 70925010280529)) (lf 16980598971))) (node (node (node (lf 10134610055) (lf 9482770504547611443392) (lf 10134610055) (lf 10134610055)) (node (lf 3154485283) (lf 954870336271843392) (lf 3154485283) (lf 3154485283)) (node (lf 745551) (lf 130853897093200) (lf 745551) (lf 745551)) (node (lf 136904835915977) (lf 1071946878650351652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957885309074) (lf 3522875) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030849705) (lf 7822194189957278826520) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206549) (lf 1062927584633421838) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507191861423) (lf 1062970465587003460) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 9371783751342576058408) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 7305631313796454940698) (lf 139103053766813) (lf 139103053766813)) (lf 8389599349)) (node (node (lf 811043) (lf 954870333990141982) (lf 811043) (lf 811043)) (node (lf 106115691323553) (lf 1112477079225761818) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772475619) (lf 891800691847757856) (lf 15772475619) (lf 15772475619)) (lf 141304224768237))) (node (node (node (lf 1171471) (lf 3178773) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 1117002671837872200) (lf 15906250925) (lf 15906250925)) (node (lf 6241787981) (lf 693632412504244238) (lf 6241787981) (lf 6241787981)) (node (lf 9150666052579047833768) (lf 1153018270220582960) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214797335) (lf 3211591) (lf 2214797335) (lf 2214797335)) (node (lf 1466515) (lf 8855392002071987912728) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 7305631310497920057364) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856716849) (lf 1071965570348023878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86441664369572614550765582) (lf 3424633) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12550840493) (lf 8412616112101741101100) (lf 12550840493) (lf 12550840493)) (node (lf 105785658228184424664121374) (lf 8781388854094412939290) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980549813)) (node (node (lf 88255274414894044026257412) (lf 1026927928699289640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1112518861070893088) (lf 680003) (lf 680003)) (node (lf 134706081112293) (lf 87966836457504) (lf 134706081112293) (lf 134706081112293)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023743041) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 900827139535339566) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 999897535378866224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 792723698934480932) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 3309861) (lf 1543675923) (lf 1543675923)) (node (lf 1071953480082833550) (lf 1080987068958376032) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893165199) (lf 738668409583337486) (lf 13893165199) (lf 13893165199)) (node (lf 68726792429613) (lf 1071953475720118320) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 32437673615379) (lf 3424599) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564857) (lf 7822320294045380313118) (lf 1564857) (lf 1564857)) (node (lf 66526963769417) (lf 8117360107336654782484) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303419347121) (lf 1153051255569743952) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214846493) (lf 878304192119652376) (lf 2214846493) (lf 2214846493)) (node (lf 4362592315) (lf 9150611991234194735176) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018385) (lf 1062934181703188506) (lf 53332690018385) (lf 53332690018385)) (lf 9445854497302812360888))) (node (node (node (lf 2483200005) (lf 141304358772929) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 1080971125033140276) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333810761) (lf 12013207632) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642341) (lf 1071946878650187812) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477613) (lf 1135043458626453624) (lf 4362477613) (lf 4362477613)) (node (lf 51133264076883) (lf 78070694838286) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856929895) (lf 5906235460) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 51129237069845) (lf 3424613) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639465) (lf 9297942731852075089960) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 1062930883168305172) (lf 16846119067) (lf 16846119067)) (lf 2007219)) (node (node (lf 123705863954589) (lf 954848888547205148) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819226783) (lf 135799216046094) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212065) (lf 8707601881097975398432) (lf 123710025212065) (lf 123710025212065)) (lf 16846250171))) (node (node (node (lf 13356032135) (lf 3227907) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577880981538) (lf 1035935129564659776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 1062970466325332060) (lf 1679555) (lf 1679555)) (node (lf 132506789388489) (lf 8781641061171104284708) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 7822230218754297856024) (lf 132504104607913) (lf 132504104607913)) (node (lf 134154714497172) (lf 8781641049076476379150) (lf 134154714497172) (lf 134154714497172)) (node (lf 8855513644349823500462) (lf 1071978764487606340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1319069) (lf 3285391) (lf 1319069) (lf 1319069)) (node (lf 16711622825) (lf 9150449844055423057960) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 8191075029336124031002) (lf 139103322218653) (lf 139103322218653)) (lf 8389566565)) (node (node (lf 29139809902627) (lf 1135014319085289502) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953526433) (lf 1062947928685772826) (lf 12953526433) (lf 12953526433)) (node (lf 59930162520101) (lf 999887084515262496) (lf 59930162520101) (lf 59930162520101)) (lf 17249050869))) (node (node (node (lf 113260302033030) (lf 3375385) (lf 113260302033030) (lf 113260302033030)) (node (lf 15906218149) (lf 963886881576763476) (lf 15906218149) (lf 15906218149)) (node (lf 7315628109) (lf 8707556835206096961550) (lf 7315628109) (lf 7315628109)) (node (lf 893035) (lf 8191246178216592326704) (lf 893035) (lf 893035))) (node (node (lf 5972893717) (lf 3342663) (lf 5972893717) (lf 5972893717)) (node (lf 11363716797751741530148) (lf 9150548914451132366872) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798001593970114710) (lf 8191075026037589147668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084186193) (lf 120952453791824) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 122606352326811) (lf 3539321) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980074669) (lf 9150611975841031946284) (lf 16980074669) (lf 16980074669)) (node (lf 140202833862863) (lf 8117360110635189665818) (lf 140202833862863) (lf 140202833862863)) (lf 991351)) (node (node (lf 125905692598437) (lf 1116985074618228776) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 806241101328810020) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229092) (lf 1062937480238071840) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304358756543)))) (node (node (node (node (lf 1597573) (lf 70926889590849) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1026927929101942830) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 1112518862144634928) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 8117360116132747804708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3457321) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1035953271707844708) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 8707601871202370748430) (lf 6510223433) (lf 6510223433)) (node (lf 110016824868412175078228012) (lf 8707863098672456384560) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10404368998033204142098) (lf 3178845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564851) (lf 6641602578033813061672) (lf 1564851) (lf 1564851)) (node (lf 103971162662587912732344344) (lf 9445525680646158417940) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153054011731837104) (lf 1153042459476590680) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 4362346527) (lf 963877532842246168) (lf 4362346527) (lf 4362346527)) (node (lf 4228341807) (lf 9372062992111659581512) (lf 4228341807) (lf 4228341807)) (node (lf 53332689952801) (lf 8781641055673546145818) (lf 53332689952801) (lf 53332689952801)) (lf 2056315))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 900827140340645946) (lf 128104984289445) (lf 128104984289445)) (node (lf 15570903238) (lf 120954265763920) (lf 15570903238) (lf 15570903238)) (node (lf 57731139051561) (lf 90165859713060) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 6420223625954293252120) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133264076821) (lf 1062927584633323534) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826438291503) (lf 129749620490308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1279072873855819796) (lf 3408231) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 4362543129) (lf 8264952085320225423400) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 1062930883168370708) (lf 68725987057749) (lf 68725987057749)) (lf 2056419)) (node (node (lf 123705863938201) (lf 1080971123422527516) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953509409) (lf 1112518859862933518) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095008) (lf 792721500716531744) (lf 123709958095008) (lf 123709958095008)) (lf 70926889607277))) (node (node (node (lf 598057) (lf 3547567) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 1144021520621748288) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 6493920524759159963662) (lf 1794255) (lf 1794255)) (node (lf 128108474212521) (lf 891809487940780080) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893331) (lf 3547567) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880044) (lf 7822320290746845429784) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232775721043) (lf 9445795893325266255886) (lf 52232775721043) (lf 52232775721043)) (node (lf 1974385) (lf 1153051255569743940) (lf 1974385) (lf 1974385))) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (node (lf 8254873627) (lf 8412616109902717845544) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976811278492) (lf 9445453626350655242266) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 7852564533)) (node (node (lf 29139809902597) (lf 878300894658461736) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115288670369) (lf 98417028661280) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 1153009474127560736) (lf 57731139018789) (lf 57731139018789)) (lf 139104664527069))) (node (node (node (lf 270351) (lf 3162395) (lf 270351) (lf 270351)) (node (lf 7449485359) (lf 1080980471888609364) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 720654010268516366) (lf 5436465223) (lf 5436465223)) (node (lf 15906726115) (lf 9445624775231123537968) (lf 15906726115) (lf 15906726115))) (node (node (lf 101715631349909) (lf 3260747) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622741) (lf 6862945485923151052828) (lf 12416622741) (lf 12416622741)) (node (lf 48934106603545) (lf 9445453623052120358932) (lf 48934106603545) (lf 48934106603545)) (node (lf 62129454063665) (lf 130849266401360) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 122608365609119) (lf 3391869) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980123821) (lf 8412616116499787612212) (lf 16980123821) (lf 16980123821)) (node (lf 140202699579551) (lf 9445525683944693301274) (lf 140202699579551) (lf 140202699579551)) (lf 2040055)) (node (node (lf 125906229436549) (lf 878300894926897196) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 135800692539428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008067021611172) (lf 999887084515426336) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335443) (lf 70926621089889) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1135014320159031342) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 12013142084) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 8781442902787499622436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46731190542357) (lf 3260715) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 1144039662764933220) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 792711605111881742) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 8781713125362212110384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 837756402579759250) (lf 3162463) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 8412490009113151242280) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 1044916484390289428) (lf 6376087579) (lf 6376087579)) (node (lf 958547) (lf 9445732885811436437596) (lf 958547) (lf 958547))) (node (node (lf 53330676293661) (lf 1116999920173121560) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 9150593983432754987092) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800609) (lf 6493992592248802672672) (lf 53332555800609) (lf 53332555800609)) (lf 8523833403))) (node (node (node (lf 188423) (lf 141303419248833) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 1080971125435793466) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1900745) (lf 129749620490291) (lf 1900745) (lf 1900745)) (node (lf 136904835916005) (lf 1062939679261327396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 8486258962213521129496) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 78071231807502) (lf 64327135043605) (lf 64327135043605)) (node (lf 110621361578709332299202606) (lf 127550328864836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10537361557) (lf 3178861) (lf 10537361557) (lf 10537361557)) (node (lf 12953526453) (lf 7084387486198430908456) (lf 12953526453) (lf 12953526453)) (node (lf 105180088500219139439820828) (lf 8781713109969049321492) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1859763)) (node (node (lf 1008911880453079196) (lf 878294296917508126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11806492703664705568800) (lf 135799618797588) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6913040483) (lf 8560081971703559094304) (lf 6913040483) (lf 6913040483)) (lf 14020102025499227619436))) (node (node (node (lf 13691486340) (lf 3326217) (lf 13691486340) (lf 13691486340)) (node (lf 59926672416805) (lf 1008916280780783688) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 8707529813608332689422) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 999895880608284720) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642899) (lf 3260741) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 7896161310237346398232) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 8781343814799604269076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129856946225) (lf 1044943972181082182) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18144022454295) (lf 3539315) (lf 18144022454295) (lf 18144022454295)) (node (lf 1126004372998078618) (lf 9298275998224501112872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 738675007189975066) (lf 53332690001951) (lf 53332690001951)) (lf 16712114389)) (node (node (lf 55528894275589) (lf 900827139132686376) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602264933327044768) (lf 135800424103968) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 107598678076773038304280644) (lf 8560181050895361425440) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 2089087))) (node (node (node (lf 5436088335) (lf 3293467) (lf 5436088335) (lf 5436088335)) (node (lf 97318524477583) (lf 1008923977362178134) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 8117288046444081840142) (lf 6375989319) (lf 6375989319)) (node (lf 1126030764565946594) (lf 1044931877553176624) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 101165338640532) (lf 3211601) (lf 101165338640532) (lf 101165338640532)) (node (lf 9002839869819446395028) (lf 9150341751067296202780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 738671708655091732) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507192107241) (lf 1062970465587003472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122608365592719) (lf 3359103) (lf 122608365592719) (lf 122608365592719)) (node (lf 16979959965) (lf 7822320312737077985344) (lf 16979959965) (lf 16979959965)) (node (lf 9371954918371161129118) (lf 1062934181703090202) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2039929)) (node (node (lf 8412526037914533249156) (lf 1008900880973979692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 96762392371248) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 8781641058972081029152) (lf 61029942616135) (lf 61029942616135)) (lf 70927023841401))))) (node (node (node (node (node (lf 548871) (lf 70927023808609) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 1135014320024813612) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 135801497911344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214755541699262988326) (lf 8707908125872637149216) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5436219425) (lf 3490079) (lf 5436219425) (lf 5436219425)) (node (lf 131404458745999) (lf 1144031966183538774) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 9445453619753585475598) (lf 7449731087) (lf 7449731087)) (node (lf 62129722662957) (lf 999895880608448560) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 50029859676187) (lf 3490133) (lf 50029859676187) (lf 50029859676187)) (node (lf 319511) (lf 8855337961075482624028) (lf 319511) (lf 319511)) (node (lf 66526426865737) (lf 792714902841458708) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303419363505) (lf 1153043558988234832) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191210140627843072142) (lf 878294296514854936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135009372759752860) (lf 8265105225299742343240) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 53332690051153) (lf 990876586591518746) (lf 53332690051153) (lf 53332690051153)) (lf 113643749955258445145505848))) (node (node (node (lf 172037) (lf 141304358969585) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1008913530995081268) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745221) (lf 108863664291910) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 999889283538518052) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840614172431630340) (lf 3375413) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605737) (lf 1117024662070427760) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8707655914397899292686) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 1044943972181000260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 8412499016312405999656) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 990873288056635412) (lf 14967070931) (lf 14967070931)) (lf 2056437)) (node (node (lf 87046201075363972919820312) (lf 878296495806578716) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325103) (lf 1112477078420455438) (lf 12819325103) (lf 12819325103)) (node (lf 70925010280481) (lf 8117306070738196004896) (lf 70925010280481) (lf 70925010280481)) (lf 17114816747))) (node (node (node (lf 11208351879) (lf 9482761497348356702400) (lf 11208351879) (lf 11208351879)) (node (lf 3959808045) (lf 963877535526600768) (lf 3959808045) (lf 3959808045)) (node (lf 876635) (lf 135805658841168) (lf 876635) (lf 876635)) (node (lf 136904835915945) (lf 8191345250811324891172) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230218758660702340) (lf 3350935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 8412490000317058220056) (lf 132504104607919) (lf 132504104607919)) (node (lf 134155184283858) (lf 1071934784022380558) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773452463) (lf 1071977664975962180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832345243) (lf 3162479) (lf 14832345243) (lf 14832345243)) (node (lf 12953526425) (lf 7379562412976084877352) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928845) (lf 720660608143589402) (lf 123709890928845) (lf 123709890928845)) (lf 8121131109)) (node (node (lf 11208532131) (lf 1026927928028200990) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 806241100657721370) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 87966299488288) (lf 15504007331) (lf 15504007331)) (lf 139105067180253))) (node (node (node (lf 3154370575) (lf 3227925) (lf 3154370575) (lf 3154370575)) (node (lf 15906250925) (lf 1135017070347386952) (lf 15906250925) (lf 15906250925)) (node (lf 7315529805) (lf 693632413309550606) (lf 7315529805) (lf 7315529805)) (node (lf 9150666052578913616040) (lf 891809488611885104) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5972893719) (lf 3227975) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 9150539907251877609496) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 720657309608706068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084186217) (lf 8707854103567829532742) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 88521357615255) (lf 3449251) (lf 88521357615255) (lf 88521357615255)) (node (lf 12550840477) (lf 8486403088396713525292) (lf 12550840477) (lf 12550840477)) (node (lf 140202833862875) (lf 792718201376342042) (lf 140202833862875) (lf 140202833862875)) (lf 16443547861)) (node (node (lf 99517145063587) (lf 1035935127954047016) (lf 99517145063587) (lf 99517145063587)) (node (lf 811075) (lf 1071955128343183392) (lf 811075) (lf 811075)) (node (lf 130307766132901) (lf 990879885126402080) (lf 130307766132901) (lf 130307766132901)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1106053) (lf 70927023611969) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 954870335063883822) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 1112511165563125808) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7305703376888051138596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3326245) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176731410574) (lf 1117015865977405536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040845519) (lf 8117306060842591354894) (lf 16040845519) (lf 16040845519)) (node (lf 110016824881924623630630988) (lf 8191345257408394657840) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 50031738740763) (lf 3490135) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515687) (lf 8855337962174994251806) (lf 1515687) (lf 1515687)) (node (lf 53332287234073) (lf 8191147083631627206676) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303419314353) (lf 1153052355081388112) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 35736342749213) (lf 878307490654584856) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 9371972920119112007752) (lf 4362592303) (lf 4362592303)) (node (lf 70925010329689) (lf 1071941381092147226) (lf 70925010329689) (lf 70925010329689)) (lf 1153058410315284664))) (node (node (node (lf 4630683653) (lf 141304224751857) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1116999922052169780) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973352521) (lf 16576610384) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 891802891542118436) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 117110136283283) (lf 3506485) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 1144050657881211000) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995624981) (lf 78071231709198) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826572574827) (lf 120952453726276) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 51129505521685) (lf 3457381) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639449) (lf 9371729708147047514152) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 1071938082557263892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439)) (node (node (lf 106113677910169) (lf 954870333855924252) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 98415820800014) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490593) (lf 8781388857392947822624) (lf 141302345490593) (lf 141302345490593)) (lf 16846119099))) (node (node (node (lf 4899282951) (lf 3318163) (lf 4899282951) (lf 4899282951)) (node (lf 1342130966160048162) (lf 1080971125838446656) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 5682263785514463297550) (lf 1794253) (lf 1794253)) (node (lf 132506789388457) (lf 8560289139485441769508) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2080579607) (lf 3473729) (lf 2080579607) (lf 2080579607)) (node (lf 864788446912544936) (lf 9150395792063801491480) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364884) (lf 8707863079980758712334) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372026984762365821102) (lf 1062977062656868420) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (node (lf 16711622809) (lf 9298023796645367906344) (lf 16711622809) (lf 16711622809)) (node (lf 139103053652125) (lf 8560009910810986151962) (lf 139103053652125) (lf 139103053652125)) (lf 8389566549)) (node (node (lf 55528894275619) (lf 878296496611885096) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953460897) (lf 806234503990509600) (lf 12953460897) (lf 12953460897)) (node (lf 55531981545509) (lf 1044923081460056096) (lf 55531981545509) (lf 55531981545509)) (lf 141304224653533))) (node (node (node (lf 113261375774854) (lf 3408153) (lf 113261375774854) (lf 113261375774854)) (node (lf 1941677) (lf 1008922877850550356) (lf 1941677) (lf 1941677)) (node (lf 15906611405) (lf 8781343811501069385742) (lf 15906611405) (lf 15906611405)) (node (lf 909419) (lf 8560181059691454447664) (lf 909419) (lf 909419))) (node (node (lf 5972959257) (lf 3162443) (lf 5972959257) (lf 5972959257)) (node (lf 11363716797751741530132) (lf 9150593950447406153752) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348821) (lf 8560009907512451268628) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926084186161) (lf 122052099637328) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88521357582479) (lf 3187075) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953493677) (lf 9150422825756193669166) (lf 12953493677) (lf 12953493677)) (node (lf 140202833862815) (lf 8191147086930162090010) (lf 140202833862815) (lf 140202833862815)) (lf 1040503)) (node (node (lf 99517145063557) (lf 1116999921246863400) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042054213) (lf 135800692441124) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040484) (lf 1071944679627030560) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 140204578824415)))) (node (node (node (node (lf 1204359) (lf 70926889525345) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 1035935128356700206) (lf 11745419399) (lf 11745419399)) (node (lf 4899528773) (lf 1071955129416925232) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 8191147092427720228900) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 26941189365801) (lf 1080989267981631588) (lf 26941189365801) (lf 26941189365801)) (node (lf 7583965257) (lf 8781388847497343172622) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091621) (lf 8781650074967428808752) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10404369013426366930962) (lf 3195229) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466535) (lf 6862963506918730334248) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 81369229721620) (lf 1794139) (lf 1794139)) (node (lf 1153054011731804336) (lf 1153043558988234840) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 35736342732825) (lf 1008913529116033048) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 9372081006510169096264) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329633) (lf 8707863086577828479002) (lf 70925010329633) (lf 70925010329633)) (lf 8523849851))) (node (node (node (lf 11074183301) (lf 141303956250849) (lf 11074183301) (lf 11074183301)) (node (lf 128105521225897) (lf 954870335869190202) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646790) (lf 135804450734160) (lf 1646790) (lf 1646790)) (node (lf 66528037642281) (lf 990882084149657636) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516071190661) (lf 3424567) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703081) (lf 7084306412609045069848) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 1071934784022282254) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567834702) (lf 130849266335812) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88521223397525) (lf 3424615) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705081) (lf 9150395800859894513704) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 8707854076080038838292) (lf 68725987057693) (lf 68725987057693)) (lf 2056403)) (node (node (lf 123708011454621) (lf 1116999920441557020) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862469153) (lf 806232304161914900) (lf 70922862469153) (lf 70922862469153)) (node (lf 1153045214564941984) (lf 792721501253402656) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 68727732019293))) (node (node (node (lf 4899282969) (lf 3383707) (lf 4899282969) (lf 4899282969)) (node (lf 3288703013) (lf 954873085252239432) (lf 3288703013) (lf 3288703013)) (node (lf 1925327) (lf 666610814739972110) (lf 1925327) (lf 1925327)) (node (lf 136905372803273) (lf 96762392510512) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10671562903) (lf 3178821) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880040) (lf 8265042148516679974936) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 52232775721031) (lf 5903651739295679725588) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856946281) (lf 108857557385286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (node (lf 11585104751532957909018) (lf 9371846801737359360040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298154428528259072156) (lf 6493992588950267789338) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 7852433461)) (node (node (lf 55528894308389) (lf 878304193193394216) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695665) (lf 135800424005664) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328745918501) (lf 891800692518862880) (lf 64328745918501) (lf 64328745918501)) (lf 16980549869))) (node (node (node (lf 401423) (lf 3195163) (lf 401423) (lf 401423)) (node (lf 61026184060967) (lf 1117009268907638868) (lf 61026184060967) (lf 61026184060967)) (node (lf 6376005711) (lf 7305631307199385174030) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 96762929479728) (lf 16846266603) (lf 16846266603))) (node (node (lf 828750302635278484) (lf 3293515) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101716973625493) (lf 7084306414808068325404) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 6493992585651732906004) (lf 66526963769431) (lf 66526963769431)) (node (lf 111225898279995991999184944) (lf 140746079010896) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87421577519247) (lf 3416479) (lf 87421577519247) (lf 87421577519247)) (node (lf 12148121757) (lf 9371846808334429126708) (lf 12148121757) (lf 12148121757)) (node (lf 9371954918371161194702) (lf 84667764604954) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089207)) (node (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 1062947929356861476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 8191345248612301635616) (lf 1892455) (lf 1892455)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1597587) (lf 70926621089857) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1144021519413788718) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 7986610244) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 891802890871013412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 1080990367493259366) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 792711605648752654) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 9445804919216218685488) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 981871590655615122) (lf 3211615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 9150359772062875484200) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 1062930883168206868) (lf 14967087323) (lf 14967087323)) (node (lf 958515) (lf 8781713149551467921500) (lf 958515) (lf 958515))) (node (node (lf 4362346521) (lf 1135014318682636312) (lf 4362346521) (lf 4362346521)) (node (lf 8523341855) (lf 9298167936022699835476) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313297) (lf 738678304382681120) (lf 70925010313297) (lf 70925010313297)) (lf 17114833147))) (node (node (node (lf 319495) (lf 9482770506747171700928) (lf 319495) (lf 319495)) (node (lf 1044936279962468516) (lf 1116999922454822970) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 630851) (lf 129754385449040) (lf 630851) (lf 630851)) (node (lf 136905372803303) (lf 1071946878650286116) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136283269) (lf 3359035) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783085) (lf 9150341748868272947224) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 990869989521752078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 129749620555844) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537361557) (lf 3195245) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 8264979106917989695528) (lf 12416622761) (lf 12416622761)) (node (lf 105181121531399715726917660) (lf 6051252716781923729434) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 1728691)) (node (node (lf 1008911880453079192) (lf 878297595452440606) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806492703664705503264) (lf 1062947928283119636) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7181492323) (lf 8707655924293503942688) (lf 7181492323) (lf 7181492323)) (lf 14020102025499227619420))) (node (node (node (lf 13691617412) (lf 3162383) (lf 13691617412) (lf 13691617412)) (node (lf 11879686309) (lf 1026930679290298440) (lf 11879686309) (lf 11879686309)) (node (lf 1053962173398220994) (lf 5903651735997144842254) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579048063144) (lf 1044931877553078320) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708439) (lf 3293509) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 8265096191712208519192) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 6051252713483388846100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913489) (lf 1062958370958999622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52229017165851) (lf 3252619) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953542837) (lf 9372062974519473537064) (lf 12953542837) (lf 12953542837)) (node (lf 69825364418591) (lf 8117306067439661121562) (lf 69825364418591) (lf 69825364418591)) (lf 16712114357)) (node (node (lf 88253503491431971867082756) (lf 954870334661230632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 990890335050367008) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 8707755003485306273824) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023726687))) (node (node (node (lf 5436219407) (lf 3326235) (lf 5436219407) (lf 5436219407)) (node (lf 105015240155279) (lf 1026938375871692886) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 8191075022739054264334) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 1062946276331094064) (lf 1941613) (lf 1941613))) (node (node (lf 101165808427158) (lf 3244369) (lf 101165808427158) (lf 101165808427158)) (node (lf 516153) (lf 9297915703657241051164) (lf 516153) (lf 516153)) (node (lf 66526426882073) (lf 8117306064141126238228) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303419363565) (lf 1071977664975962192) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7010483411371519295630) (lf 3383707) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 864793395117523100) (lf 9371846814931498893376) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 9371954918370892693662) (lf 1071941381092048922) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 113643749955258445950943320)) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359175) (lf 98418102501424) (lf 56629748359175) (lf 56629748359175)) (node (lf 61029808365639) (lf 9445723845626832846880) (lf 61029808365639) (lf 61029808365639)) (lf 70927023841393))))))
set_option maxRecDepth 524288 in
private def p28038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc63bb87f0959f0cdc567435d85c20d723fcc7770ff11fce3bb87f289530fac25447918eea1e423c6c7750f191e2e3ba878a8fef1ddc3fb46178ef2185a796c7791e5918663bc86188c271de43094f298eaa3ca230ac7790c2910261f484089e4f1dec79344e58ef61392276c77b09d9139e3bd84e689d71dec275428589260a12399c7331fc13e864178fa095d7194c5754ba38eda2e8a4a5c6bb0aca252c490c94d1241407e19380f505ee030280cc48b08bd148e2919018a03b09f4193494f9246253a80dc7df0d753f56248851f0b5a3f520e6c1cd01453d0e33586ba916b0fd442ecf690d210806463885c83f30c243918f431169004e100801303f10a16023828500dd406629087409ff33fe423e847f1e0919e633c86c8a02f227c43e48bd8612235445e487792e221da330c4370cc1401e2958179200d40560f6823ca0270fac22f49199232253446e5007a00e047a3d4c7a90fe93d8e3ba8f62a0231cd433d86170da5403e2d1853e90eb21d4052896f10c913a63bd84e8926f259c49b5009801e40224adc95b0e4540361388250a01700640fd5009803207da803c01700d9221e4938886a00b167429e493f927e25c447e5003841a0a2a800c77b01be13a2433c95f10cd3ffe43a896f11ad24364b3890c9f97147c7e54ffd8cf2117a7dac77b1f6919e633d86790e813fee0b98fd89ff33bac77084831db53bae23c84771dd53fde2cd853a9fb316bc7ec4ff58fd21b3a2a2c54508bd3fce1f687409fe3162429f4fef875e0a2a7f6c8971279245e4b889169fd73f94007806c9fd3147c2be4fe7812614ac08f4fe588e2053c02e4fe38ef61ddc2c04fe1862e1cf430a493b80561754113893b07e93f7e2258fdd850601ba43dc94d10f53f6e38386ce9fb31fa42be43d988a2112c381860b0d910f261e483d9064d3f5e17282e300453f560b985788b1f163c7ea858d0b323c727eac58f1e021614783458f8b1e16942cd8ef89fa705bc0b883269287081c791457f9246250a2bdc57f08aa15ea7e8c0dd09cd3e1e3bb83ab1f0d1fd63bb87f49f9f0d341204fcd82a2052c2654fcb8b5a155247cc8f908913f2646c88fc8f1f1dd43c744d18eea134242dc95f10b53e763ba86571ecd1e4e3ba879292fb3e744be4f478eea3d1a7e3c34f1e8d3f1632c8fba9f870e9441583dc9f8302d407d435785ba04141ab4fbf85ba0d5a7dec8c912ff25fc4be4fbb8eea0d343c64fb9863a0f727dbc08f022923664b888d889a319742684fb5894613a2469c8d311aa25ea455c96711553ece04f82ee917f25fc45f4fb1875a0a227d7c6431f5939be73e8e6f0822397a7d6c2110c2d3e961d08fa49f57178c3a04fa9830a0bba7c2c775069a3e127d3c7770ad21fd418e84ec9f4b083416182889f471dd4329878c9f231db41988f9085270ebc361820d05253e863ba834d0eb219643c64f9f8cb22562484c3af0d9922c63b6874901621e147ce890890ab215445842ef85b60bba7cec97f12c122564ab88949f370b843d5835c9f3323344b2c96712c93e5e429896a9f2b1b0c1464f93912a255c4b44f918f0a0bb40c2c8a912c506060c0831d03093e3e42a88d290e3259c438493992ae24e27c6c7750eb63e24187878c92b31dd43af83430f19215e42b89590e453e2e454886e9f13170c30b48a992ee22a27c3c7ab0fe922ce42b88b3061124ce4bf89329f0b1d643c6495592ae25527c1c739064d21ce46483b881c30384193485390a621ca7c0c2e10eee1eac3a042fd85be0bf27bfce610f72396a147c97f12110a36146831b051d086e7be80a4838f071c10d4f7d91ba21a64a688689ef7128c2664f798a4a047a7bbc77b01b6128c2734aeb8eea1d6c5754f618eea3dda79dc38f07820c2479d88c88beb1dd47b045c78ef208542e386148bdf1c9c39b84ca820317bc39485f481f3040418880f89eef0d343ae87909eeb0d2c07f8321047d3dce186831b047d3dc63b385ea9edf03fc07e8f6d82920f5e019805c878f0f5c1e383269277237c31c884f909e24ea7b5c26d08e600d402f4f699282236e4af88da89bf1dcc26f415588e200cc0aa805c9ecf0d243c9491391b225c4489440b87d2102a577c77509a30d343c944c989921cac2684aed8e4e1cdc26348a384c2017a121c957114508f611e830f04852bae1a6879095cf2bac5738aed09de2bba7b2c0bb09993d8e1a787929ec30d3c3c84aeb95ba2bac2798ade95bb13dc2818adc9ebf08642e186149eb71bac7ad489792de225a7aec3e108d6174401583f49eb711ac2e886909eb3253448c4f5787c217641fa4f5587c211ac2ec803107e9227e427889e9ea719cc22f4f5180620f841fa81e51e9f237c446c92311193d362938740913325c444c4f379e6e22627a5c52b08bd3d263378275049d3d1e3ac878e9e8b0d1c1ee4f4392ee256a471c96f11c53d0636e86909e7f19b43484f3d8612229c79dc97f11652d9e2fe8b6690bf25bc42f4f3992de21d279bc97110c1222e4af888a9e6b14d43a787be924b249c49240b1893e136a055c0ab0162008a799c48f0da13cc61a58f2f81b603f2363c7770d8e3cb610c86189e5718742de85de9e530cac16d81d905d93c9e06d84e6846308dc118832697471dc43b98ba296df0e341c78b6e9e4b0cac1dd4f238b7a18123bfc76d0efd2b3e1958335159d) (q (ReplayFast.packedGroup 6 0x13e405250e7892205cc03650e582e606f2871c16d037943861ed82d8a1bf22e447d50dd811e146c819494584b6119c374866d0ba61a440f0888f911e251286dcf250cd6430a86cc8fb093507860e181e0a0fb19cc380828309260a1483e86a2a0af023c82b50d782e625c27fec3e91ff94356244840aa1a714ac0c34f5788d63d5a868c6730d9d3f9e0bc8fe69f233e4445d50cf8dd63f42489c25d122540b6019805e922719ac8168912801319b447c887f114200227a7cf4f03c13d6e12c8f5aa19b00ac23484b30852401448c83f2a10311fc84050cba03a43260bd806c8013002408a50c7892201b21fbc0310bb20fda862c66d1171430e47388f0a18300cc09e805c81170fdc255808aa17f19b44774ffd89163ff2127c66d04b2093a85ec66d049d0026004824ea17711c40a2805ca14311a425c906b123242822a1c7b90b46150a85cc3310f0122d62e888b4a127023c0179093214a21942208f39022942de23583f2a13b023c84e50b58f560eac3f9506b805e41aa859c9050f7942c6133805ea15f1fa42c050ad9eb21122277c50109de1002802c4b32009244e2ec89129e83037c27549138cd63d0228ac3f312261452855c7610bd93d6e3368f5aa1531474853c48311714076036901d00dd429625b90931efa0fca435c86b1235130e2618676a14705ec0be8326a03b0eb480e50a18b1641520f2c4e10951022e045800901920b9c0f2509f861a060a84ec15f0a3a04520e6c1cd1091426e337824ea133124c0364f2588fe3c9280cc3e92031424e25b9092a12f01341935095811e0292849c0eb01493d2e33586b30d21259e3398f4a91e7122c4b343558b1214ea1a9c35306aa07e226ac4d511e54246239826d006a018a80cc6732031423e239826700c142364338878a0f71d7c83d508b81821dac061508989a617dc2064fdd89263f7233bc6770ceb19d43a050878d4a117c3d985170a8142163d9853aa107135c200501f8cde070c80f45238a461d0433b845ea10319bc477507f8c2a1cec273504f88fe413a83ecf890d9941ee1a1878e819700740fd40c581960044062507992e20a0c142817102de3f4c11883d505ad404e49a89030bbd1f1e237869f0faa1f1c29190130e8141de33788b8a0d711a48355075891a01ba839c4b9014941c625b83f2a0df105483647cf88de1f3c34f506d8baa0fd2835c4b907e51fe61d587ab0ff13eae2f28faaa0d3147447c50678896115c351506580da011419350638946139a830c6730e021a8a82fc70b0be1417643d8448a0b70f84020841710a223841f950598ce61bf435150578a3a23e443f8114a0ab146429e50378a3240da827c5d5082a413a829c8e311ad41462ea842b07e9413e1fa85fd11ae238c20148e98ac62484474504d91c6216281ed03d2091412e01a826100b515de3f48576a093023c0968114a08f1764047846b07c219b40e1844911f223c443d888f11b604540f280a107ed3cde0348f37049d41160a7847100c1410e019805aa0831d9c267503f897200bc23688791e72236c48a8ffb0d06150281ecfff1ff540ee0e1824e880f182c203503991ae146c45c50378b0a14f27a5c48f1e9540d623687b90dde1a4a819c66d038640c642888f8a05f124c7f5502d917224f2815c3e10bb2105c45a5027a04e093a814c279038617641278fed0d21409e45088f8a04b1c3c130895ca047117436450218e6e13a280fc279049d404625983f2a00f14ac4a64ffb89720fda7fcc5c30bd93f863f488429fb300dc80f4f91929e1ae2005cf390a36002c08a4f658a3222e2005c00b1171045e04781169e4b17f42014f238d72253c4754eeb8126047a56ec7dd09a615ea4bbc48b0c161b32079c0f301ea0c9a4bac48b081125c6141849300e125be336827304a1259e305840a92bf1234024806c92bb08d416c495b8e5e404249dc42b1275255e3a58f90916313cc458494d891e3f624a3c4931ff5250e3b88942925f1dac7b2492d8a222b72495c7711e45181e3b886068c071dc430146058ee218121f9c3e107e50fde1f083f687e30f841f843f587c20fd226dc77309b502c63b980b08f071db43c147878eda1e1a3c0c76d0f011e163b6878489bb1dcc26e47e58ede1f923f3c76f0fcd1f8e3b787e288070f8c20142ed85b60bb2178c2db05e110061f1840092530e3479248d591aa3fe2493c491200d235623a8eea918b2354462484b92ce212a463c9671259214646388509143231c450488f918e223a43fc8c710fd21ae463886a91df25c4477400d92e20032487c927121d241e49389069107249c4414863924e218a491c957125d24764bb895a920b25dc4ba490392ee24aa440c9771101170649185c089432534250484d92be2132473c95f11cd22e64b788b8909325bc42448f792de251a47ac96f12391c8e4ae87228b8324a42e044a192061282479c9050941112647a844891e323cc22448ef91e2112245dc8f7089122e64778448861322ec18448b791720c22425c8b706110036425800c90a32144006484d909a0032424c84900193f461f0842b0ba200ac45ac46b11693f1e09c805d089e047a7d7c7751f8d3e7641c8f9c9f5b1de47d64fa38ef23eba253c4a71fa13e361a68fa28c7b18f47c64f898ef23e227b3c7751ecd3d7e3bc8f5e9ebb10ac7ae440d87d21032203c3e9080d) (ReplayFast.packedGroup 6 0x2d4e03c8cb49573422c26380c281c7038c5a9844b1d7e46146e8918d23222ae41138e2b029a412a8c8c1b1036a01c403682c1231f003c02d518d81da347c01990b096a73ad45a98283092601bc038800f010637440d6805c96a73afc30d8eb501c61c440418dd111463db42d88e2b1a3e13247628227096a2d4a4a5c5191295402e007900aa31711fc2014f2388fe3c8c20151898d722546450895081c7038c75a504da09a0162071d1851ba20b24071885b88ca411476240e3a30a374416682c9058a087436a8c23184a01e465a90751d520f8c23a841b008246248c588fd11f623fc47188f510b6100c2fb918d0b06038c0dd815b02e605bc0b481711d9635f4118851d1d9e23bc2b28f250cd21f7476984930da5038e83a8ea90082106c07181b100b201c4012844b00bd463610e8c23184a07040de80e306963f4c02c822d005238aa8c5cc23184a126c2c181c1037a018402d80d70696112c007901ca31346148c3c14d1ba106fe0718583037d46160418eb4a307161c75a50b1829a42c204ac09502ce047a8c0c14d00b545fe17c81f6a2fb0124479494b80da01bc0ad827112951af6246890111f6253c47a85650ac2056c2698073081a09c42fb86bca2f706b44af4ecd88f211dc76650f5889e43d28bcc33105e1433e23c846320d63f2488048bd85ba0e5c45e5011885240427abc66d219d0e1e0188f5711be227c2bf85d908d6070c12d866d1ea2449c34a82e706a21ecc1c348e988e609bc0304401883a010426b88e9080145de49f8690a2eb00ac212912888070104201517387e6246429d517187420a2a8b7c0df09cd1ca639484cea2db179c350516b8c763d7a8b4c16912bd459e0b9895ea2cb236c1f851638fa21a828b0c3cb04660b62884c32f221102c606980b0a12f0cc43c1404b8096425a8afc96d0f093e4e1158f930f0945768ae8ef3084a3afa8aec429085e3ad20fcc5bd03f1456e024848d0811101e2458406a2b3036c27440ff863a0c3407f49039206258a70cc4811c31455e28587490f0545562a487630fb5454e2b783b10fed324e8a98c8b1926174464a5153a2a617542ec8cd0a2a732d42e98cb2a2a311c40ac8062a1ab13a486a84e6a29f1db419d80cf109510ee32d843aa2870b8416f9142a29b10bc214841d1d41452e8a48ed7084a3a8a8a4c41708363ab2121c243119d44ee05d913a9d4f10a420e8ea6a28f0ff477140d581b203540115145810a01e45d5514382a20f4c3e9838296b7088c5ad51418dfe440a89fc61108191bd637586f51d6944f6231893b87c224ea89dc76b05f944e672b913780ee32b289ac079010a3262899c0771ccd3cee14e82051e7544c62e98b54a17311dc2c6849a97433ac40b08cac973b00bc8944b9b8e9642e25ccc75105de1f0c42a897a92a725944a94b7988f6326a587c7790eee1b22583c04b08152b9e20f843108663b5a496cb79160e041458744f995ce24b45cc84f909ea2e725cccb9b0a0a2e82496c50b125a13fc5cc512f8cd611e445c46818d0222e27edc7e91fb544b646c906a9b57146423b88ee8087010c201477f8efe36ac0418e3aa093056413180609faf048c008805c9ca70d2c11f4e5189ae386602184008eff38ec0428e190efe3944727c14d211d1dfe71d807919261dfc0a68fd69c93146c8244e299232150248dc87f1235358e1f989190a791dfe8968e190efe049c01990b09a07126c85f88fc8eff049c681877f1b5604bc724847100c2098c0408e188eff340c093912f1c9204b46b18e3b010a1dfc70c908f1ca11dfe71d8e2908d2021403c84251c32324c835877f124e236c7298e4f11fe11e436d88eaa25f049c238806104c63864896c0851c7544ae18780fca253118c1f951278cda094a892c04108013f7e015842920e13f5e89290b10066340c0078e29084a3f7c23382831ca619b423c86db224e10e458382c100c2112c238806d1fae3922893cfdf0506394c23c8e29084a257c7eb8e4908e20184160843d160d3f5e0ad83e120d6235c45c800b0a323f5a892c0851c3142c6131805a9fbf42c4037800f1fbe016a858c44b00c23f7e04282631c313f5e6b181791c9d21be23990b08eff098c0a6805b00c2003c7ef807919251c760fb81fb0c962562354c7470efd1a8635084510d51136e068832f01e221b4437828f1152136c38e82ee8f4714ac090421380463f5c10983268f431e843d1845e873b0e743f151238c3e24aa890c28702e201c22a9c471029e154a88fc74b0f0944763ce8fbea2371d3c29c87bea0eb012483a51198f2e1f8a88bc74f066a3eca88acdcb0f7237427cbc7490a1603c47cb8782a227200c888c3930779443e35f87f6a21b0e441de510b89e602c2281c5030f05442604f80f0a20f0e44882c815066e1e0c7cc83bca20719cc352479f8f3e1fd27f8c5191fe1436e28f848f08bd3cce1f190da91d7161c24d484f8fd23cca31cc639109e23aa880c59f0dc2126a87fc4a90ce941562c390548a67126c299868ea1fb24cc30250fb828a018287cc8b9127a1a4a451c035114543de44a88aca1e708ac87985dea0f31c1483c50f588ba1a8a879c903112543c602283c6a1df1e04876cf9907753bae09e8eeaa1d714940914577891e15da874c4491eb214ea09bc13702da3baa32fc7750cbd19d635486a30f4219d2277c40109de))) (q (q (ReplayFast.packedGroup 6 0xbcc0fb52598a4a155a92bc66b20b9071e30681c690eb03a484e8129011e21d292ac0811bd9494e2148e76a4a3057c28e8562a49f10a477a505d8a3a417484e524d88523bba925c15301914836134920c8c1f183c922517d8bb20974348460f891a103c024840b0c1e45f48fdc95f23f641d2924c425248f10ac20b8edca48b109490e51dd827a477247bc8f71279490e13f807107460b52065c011019549062b9840ca1930114864523f9c6e0d6471c523d9c6e426c77f523b8eee1dec0b98580a4730f3c1c4445d889e11743525237808e407291ac27f00e148ce024895f02de40720b8c7790ef60124206406b84fe05c40354fffa0d63ffc724523188f211dc78d522f87aa08dc16c522d99ca41ac6ec522b88f211d46f04e058b0e167c702522983863d3a913c2652349426e0e1909a8a4711bc291522588f21b7c24d522388fe4492910c477243f147445c521d885210ac77850a78a3219bc853521b8e1645b2904c04124114866119920ca42f11e423a8ee8a42b146c28c8d889e3b16542d48f1c82ef01b40bb901ca4271f742b25211892205e4036520f892205cc038520d85e6004a905c7270e6a17c28fec35d06fd41967e990648cbf1de432f51e185a60b541a2823ea037120c80d51d587960b625cec4b71739471e06b80fa89c70be400940dd81ba138a7a7c0311e9d234e40188d29e770ccc79d505b8056416a81ec02f2079429601790a4a3831d348ea50ef856a43ba897c8152381100623e8400a20f119c8974f9786763e5a880c745220d413e23c910089ab00c482743e587ca1352849c129212540fe223903ea29b11ac8fe503788d240da8a5c33123c105d62d781749ca320448e3448189023942808c02b20213d5e12c8f56a29345348a5506f883a4522753c4331d4d140e3a48502a0a300c483745c1805241421f3c3e70b8112861f284a092df09644b74ffb805e3fea4abc2db12ad47fe23991fea3af18748eb51bf866246fa8dac3932369010e2408042a35b0e648d651798e9645e289fc48b227d4126238904887ef11ac1fb511f8662447a88ec399223944862499120a00f05b480349438c46250a42ec46b10ba0fd28ccc47123313ebe4188faea2770d0489d4fb581b63ed2253c77b094d3e363ad8f8ca34b11bc8d25209882a3c92903c3a105212ae628c856289c7036c2718ab892132424364517f806e45fa902c0e90145480e23a841b0805051e29281470aad42867e4849a86b304bc850416b82760d640b5811ca40305b4295813b023d47fe137805ea3fb12dc1fb51fb875a0a2a8fcc34f0f1d401628d8469200947de25a853ca3eb047c22a806ca3e7222c44d51f189063e4281bc4b3206d47be11882d8a3db146429f4ff387d63fca84ec12921393f9e09e8fe6a12b04a484a4945805225123c5c75d0f1547ae1f1851908fa22e28f4c6cd08ae0ec433d91e78ade1fd28f2c41f1e6525161138944826f14ac09b45418a3215027a7cf4f07e9478e0198062916b146485346d187c222d2365c41f1e49115e36884570d9547868df81851735477e2398062a3bb024c08e508388fa420a889c0db01f5234e3cb88d32225476e3cd87bea3b31d343cd86850f79473e3a691cea3af0824359892aa3ab1a343de51d38e8e18cc8e8c3390f01473e346879b0f79455e19d9156a39b0ce431b8786a3971d143c151c981a203c2877c3330c6e1d2c40f90eea38f1d1431b8780a38b081411551c38ea20bba8e0c3370e8a1e6c1de88d391a61ef2577c65915dd46fe3a582eca37b22fc7df51bb8a22425e3a59096a3731e6c7df51b7875e1fda8dac8030fcb1e5c3f251b3874e0d728d8c819078517be2f79154a1bb00b486e495d8e1e25728d7c7bf120a258a882c745220946b63ce87e4a3570cfc3b481f105f946a63af83430f21469e38687d10d4946963ec86a4a347236c47851a187d20fac8ac519f82d204e47e3805d002e112c03647ed8eba17d20bac7ed02ea15f28cec2110475466e190828aa33305648c84f4983863d228cbc0490045464601a9190a32b00d4134805ea327116c369519184d2018a8c6c34b0471460e246804912be10240ad84d30ac54226190823881c7038c7308feb810a3ad26d5c49102e63faa35ec0871ba1038e8ae80e28d6f012448086bd129e111c35b40e39d6a038c5a9485b896a3afa071c85b11fa3ad40418dd11b563b148448fdd21ce3b4c765866f01c61ae41f18ea8a1133ad40418a5b1ba136ae75a80831ba2098c82246b988ca36aa071c0e310b623ec47a8901129e3ad48c686d520ea12344af804904e20b04141815b02d241147698d7d1d8a19bc28d86b92112158a65ac4d30819038e75a9191196a020c6e880e320ea459c1608ecb208a460c762519180f23ad242dceb516a6216c071c43701c5216e75a918d0daa41d402482c101063744873904510b63b2c76291830935463623c847b08ea3b4c65a908b1d5146163268100a1bf3aa4769908b850641d2071ceb516a63ad40418dd101c6296e00790b081c73ad40418dd101c61b547ee90e71da63b34765866f04c6411442d8ec52306146452d894ba1be126a071ceb5010637440a680e31d9e1c14769870f1daa3ad40418dd100f232d4845800f21ce3b2c3ef84790b061b541318061208a112c762866f1295422e75a808321623742071ceb501c6) (ReplayFast.packedGroup 6 0xf846b987bb1c39385e1f08e171d2e35bc7aa85d90db619ac46b885d254a09548228e8ea30341ac874c919206d4366007801102d204e48fa50cda502385a823c51d04b6411a852c06d002e030419e81baa06f146c25c812d0a793f5e7f38fd708ee161c28c83950db63a342598f78872b118c1f08287072a23ec6b592a51d193f5e7438d6f1d2e166495286db1fad3f9e7428e8f246235b4749858d0a3a1b6c92e4fd788f243627e4cfc922513de623183e10cda42fc45c90e911fa235c24d868507e13d461349180980309d45fec66f0386409a48bc5d504ae48a2340c4b3072a404428c88d711ba3d64340853a91d719b43ddc51d0c1f468c7aa43958966166423183e1217223f448b86b8850f11dc47541cd91fe42e2072c20d047502363078287206e39fc6da8fe71c223de473c8f5511ba21a446f889f111a235c2ec846b17fa300401583e1219a19b412d81c303c249f493082531ea2087c11283950f6e1eec7df88c11156212c177808d01ca00f409781cc9ef339fc7088f791cf642946b481450a4a11c47aa88df113e19b412d81c304a60d447eb50a59eaa235c79c909d24f13de673f8e111eaa237c44f8491214a35a40bc81451ef2005c9438072a14b39fc23592b124f13f9e81b8e7f1b6a3f9c73d90a51cf20d6494a8d08a14b00d48524fe7a06e36d49628e79259634247f38d69219b146c09590cd1ced4b2e6818d69258f050c49352c5806a40dc73f90a588d636d473b90a524f3055468450a5a14a42ec6b4526188d60fd492acf690d2940de0159255010237b423592791bda11ac6f480351bca4b146f3901111ba3d6481b812724c14b166f28ded258a4b1a964c04121054b1601a846b005603b425b8fdf11ba21a496290bb1a8d4b1e0aa8ce6a4c70124961525580564954235808124c649e693c8da2a4c7020492a92951bca11ac0158ce701da3f7c25b88dd11c221a410092631b46176412e82211e9e001402c52639bca339c07680f9258a351c0bc926309922b544af8436a58b023c052812d2332379a909c0ef01d23492857c66b08fe22e2809c66b08fe23ba736c469202136de25b90949a0741ac7be907289df429c46b42878c1e021414384ef08f2020c6e044ef810a4b14143802b09de020c6e08d9d0af31b6c33585d904b62172277c085258a0a1c23183e109de020c6dd8dc10db646646dc85158b0e146468144ef8056118c1f084ef010637046dc86db0a2a126c2c1857911ae45d41fa906b095617248098ce08af3124447192a51a8205e4295895f0af236cc26991248a2b0f8447e88fb11b24a9483592c889df00d40158471010636dc85d815500ba35046708127011e03b45ce84b704350a1e962808509de145404190af1b7611dc024849307c200d43368db725861634269907512be0a1c0ad80df030642ec6dc86b9123e2ae228ac49308c639b40418db31b7614546ce8f5511be235c46d889f11c623d447f9287080617dc9638db90a32161c24d80710daa056c9098456a58f36747aa88df113e4a1c46b849308c60f84037800f217619b490f8d408a2b118c33691991b7247ac46b90111b6d13be96280850a2a13bc04190afa58e367256bcf5522ea38542598e1289df124c23183e1010636cc6ce84751eaa237c46b889f250e01bc038800f02f2350433688b90a3636e421b84ee8a2b00ac249808508c62b5c0248083258636dc26991991b7212cc2cc851501da4a546704ad7806a124c962808508c60f8421b80831b6636dc23a866d09de36e480892cb0b32235c47288fd1172449424d85170a36134c3768d411b8605e485744ef9b66010423a8db70056118c238815500ba338407c8127028a3f7c25b80ed15aa350446b88dd0a96023c471886909de2b5a965c3e111b242fc835851b259333847f38d40a58f3d5446f889f250e41d2962c085010636fa961c409081a182c21e52c1897212dc6f952bf9bf241ac67752bd887a102a95dc66d04b21a4a94ac03525294ae6305840ca56f19ac3494917888e236448b83f10d0614ea809c03504d2054c17c80c9003a07fa302c5bd2026181295ac56b0b714ace48e893512854ac68528e76a55f11ac93d8e3ea55b19ac36e9296a5570fa421a5279a4f23d52127c6eb049d4aa60bc895ea14b023c09490a4a54f0ddc0fe52a58a36441a951cd4119c2056c7ff525da4ba126a950c8fb2171466e18e919aa53f17647a7529d8e7617aa94dc5d924e94a6685f891ea52f00c42ec825d10b939b623a84771cd94a56134928aa52716847474185830a45e2948c8e321054a36947928d0a294a3e01784b70a294a3668884b302aa3a42836c03120d94a2e0a9805aa5130c6c0c1528784e249f209fc13f02454a1606b8326a5071f747a152819eaa49fe46f889f24fb19b412d903a849f17443368259049e000442e527b9eaa00c493cc5d924ef0a8446f52758cd62172939d0b91f922e72127cf5b1fda093a938c4ab07e149be1d3828a82e312340b8526d88d60a82935c17900e10a8612e857f0cda0a8479f5073825600ac074808f20e549a60408da2a4cf00ac12c82210bb2078279fc2591e7d3ede0948fb68543227c44681e1054240ea307c60f2291499633681e1111e1a5287cc66b0dba43e2931c03521754986134805aa4bf02046eb460d8c1a1b4a489c3e11225497688388faa4b7)) (q (ReplayFast.packedGroup 6 0x5c0468001001e00d401990e7001200e4083846b07c24abc1ca82f70cd61b743dd929711ae42a471c4039801211ac0468001001e00cc01a8025002e124c890828500da01bc1ca815b04e23ffc2ae9045029e095401c8e771c2249fc3dd4039811e11ac17b84b70f76237c46b88dd113e3ce443480ed014e0294173803902320d44076846b0f76238410088df113e15fc93e90bd17ea2fcc002906500b20f3415b83830f664aea01cc44702160942004c08d0002003c8738033006a009400b8e7f1de638f46968f03044203b40048f0b0072056c4af8edf008241348414039988230f47ff8efd208a095428e808f01da12dc11083e10cde09d40e1903b1136227444f88671116213443d83e5014e078401e803f02320ba401c4009a1ce3c0c28e808f1de603b425b8221188630fc6208c3d07c2124c890828500da01bc832815b04e20ca412b81c30012110c81d889b113a227c433888b109a21ec1f280a703c200f401f811900730bac2e783528013070c0478ef3096e310461e83e11fbe416c7a788df11ae237476f85db0b9e227c42492c3049a00f401f84d309420d4a000c08d002e3f9401c800912be042417a860f0a361a0423583e1255e0bdc33586dd09664a5c717847f215e096413a902711ae000217acfe5092601c4138855d05ea39dc708927f12590bd628d846b07c20bdc49688df11ae15fc44f849300e209c44af814d00b6017412a844f0cda49f445c90351c5e11f472089471c71002601c808d1fca005c0ad817302120bd4083860f0a363ffc1e4814900b6095400442f5821202340b9815b007211ac7f28103002e124c4758bff180639dc73c8e111cf6146c7ff84b31eaa161468488dd02923d6429d87b305e923ae04680170072056c08482f71fca05cc47584b31ffe146c2358103072a052449688df11ba22347ac926709262fd45f98e3905ea1614842492d88d64042475c46b24f638da17bc46b24f638d2084cf51011900e60468fe5002e0f8473f8ef31dfa11a4259851b11d6257c17b8edf1ea238f401883f311ae00e4785847f20ed00e601883f311c2080446f889f04e2257c76f8ef3092601b421b80390442070c12b805920b60934076810d021234b40a48af09237095402d491391ae39b2475cfe51dfa146c77984b308d2310c61f810307c2056c0b98fff1e0634b42c28f6d0292112c7a88e3d00620fcc46b88dd1eb214ec3d982f5214e3c2a3ddc02f20e11abe076812d01491a0623583e11c223a047338f55215e235a307ce371dfe4ab473c455d88d638dc93d8e78820f11ac1f08e7b1c223a0424181068013146c23583e1255e19ac36e92971c72120c45a827521f2235c00490270a72000600083f2879311ac6948cfb1a5e120c489439588d6342493d8cfa85ef257c76f8469241e01c4781844b09263db47858d2d23023ffc835855d20a6488a00bc425002d031681b891b1c91005e046846307c200ac3578085018a005c0078035006643648738e1708ee0bdc2c683c9208a3f9c1ca86db1a250f2612a83c91ae6355c2b1c6db25350f26336847708c60f843dd921f0db64a8217bc3e11ad63a3470981078a3a19ac30740178d5e0214062846307c2467c7f28fd71fca467c3578085018a118c1f0849102e6459c87390c9241e10dc00b804704e20bdc08390110966166446e88db1eb223fc6888f6d0292113c91d83c9093611e423a8e7287931bb436d8e9f182e16bc1e481bc820f0f84231827105ee10dc0158e93181635b460492170db619ac0838f6d0292113c02d825510ba176470a8fd9074e05d438a892c85ef35ac7468e851cd2146c36d84790cd64a9480988fb11ca252424d91250d76160c56e40c58056118c1f08493018a003c01a803321b2439c036806f02b609c4866847705ee16342b18cd911d633da2b1cfdf15ae237c26984d7113e4b0c93e8e0e85ef35ac70990471a15031623183e1161a303c23b80c50b1a1a047f2919f050a448424983e1181635b4604851d20ca0bdc56b8d0d029203cc852815b2532158a56bc0ed251d0bde24984d309ae498c73540c59fca467c14291210926118c7428c05180e35ac2c390652302342c0a480f30a32161c23b846307c219b47bc921f0956235c06282f715ad303e7f2919f0926118c7478e87181e30346b790110966166428d88dd1eb240dc29d853d1a1e1ecc09382f4961b3f948cf846302e6459c21b8c15161a4044259859911ba236c7ac88ff1a223db422789471826126c3768d750a363de2688c46309922e042d78c1309361bb468a90371ae9304e22284750a761ee473a4b0d9fca467c14291210926118c6058d6d181239ac83284750cda304c083c02b07c2132468684b701da3f7c0478b0d11ae237445c8869020e029260ac4932192459c0b98fe5233e0a14890846307c23a146028c071ad639a4193851b08ea19b447888db20d6342c609c14901e64292357c02b08c60f840428e8b1826003c01990d921ce34446b88e951fbe03b423b858d0a3a235c46d928d117223d447f84d309ae42e4738848d12be4b0c0ad8e9d0d5e1592609ce8b1826305423183e1233e3f946b88e910b32146c73684b311ae23747ac90370a7a14ec68881270f663db422582f51d3a11e483b42f5a2420a1483280f305ea0f34062838315da0d72689cd731c3a344c8748f548f77) (ReplayFast.packedGroup 6 0x228c23884612096049c1308f6b006a009c07480a31dfa3ad449f8d0306b20b9c6c68f030d9607da051c0cb0b92098401a82351aae228c238846120963dac1f180a3078f308475781c91d2e0bac75c9011127a42bc28d81431aed0bae11a83c68393050c60940a381d2009c02080cb0b92186c451847108c2412c0938261039611fc14a83f511be235c46e88e10afe238c4348201080601643008d150286028c196822b112622a417687570ea20294475808f1b21028e05480a30972023c6c340cb84c200d411a8d57114611c4230844b2096049c7b583e307f21aac80580cb039201bc796866110b234c45de8ce71a4e34b43dc82eb11da34a242cc8a3089608d4130900b00da056c238846107c61aac42c8dc71bce105c8358fff11ae351c0bc8e8a90b30fe411a803504c2032c80581c90d56228c225806f1e5a198400982e71aae41bc42c4c1388fe0f8c75a8eb124ae35da42cc8a308e2118482581271ed6009c0748859127d19863878660927f3bf475a84b901512166451847108c2412c093847f07c619ac42c8c211d5e3ae43dc82eb11da3ac242cc0e9004e228c23884612096049c05484b9186e2164476cc130979216677c905d0286361a054c0a907e51b2e00c92108ceb304c80584bc878f1c3c4ae82d304fa0f1a25ec4912195110612f8d14844b119c827893f0f11073620d81cd2591087e02086ca82bf057c84e851d1d25057617a90471e3a045e824841707c61aac08b8ded19ce379c239826708d212e483581c300be416c46b800f011e3de47454117a092010420b803108fe0f8c826847304ce018402f81270022003c0a1901d0cea11042348d27186a30c4074808f03862124426885110b2219443c88ed00b2029408b8fb70806087c11284bd096205747c146758082105c018847f07c613548388bbb1a4e34ac337851b0e1623bc45c88e511ae488c1fa83f309a617242558d710e5619d2838c03101d2023c0e1884910b2219446b80590146075c1fa501d9b0e336c5e4846906b213546c48d8b1ea3124474b870b248640741188f50a09b34b477e8d0306b236349638f028c73105c2ea85fd044e18e4904504785ea0f8c75a8dc7008200a4239826700c2017c0e18127001e00cc68b90491d5e050c6bb808f0a36213443c909d022a3ac40ad90c6a07b010423f91e4a0730f8c28c90c325910bd678e82f48f1311b43c44f1d80663c7280bcf5d20a64822808c7b911d5403e2fe86d7083e089c2e9863923153f6628d8dcd1fb201c2792c41f0082089c8268f249ecb11b486e42f5a0de3d9417a8dc69e970ce411542f588d619fc6d182f51e953d968378f65201e11ac8088e34a01f41bc807846b19f640462ec8f4b9eaa237c46b928104b615fc4718f4b2315403e1fc843720de03e407584b715aa3f9e82484c89ecb3ab483780f907f23d92175d0a7122a0baa7b2cd17086e03ac7b2826315853f660bc8d429d23097c7484fd7881e460a7c9c25b0cda174c374917709353e0e2ff83529ef348446a348e78cde462484d41cd91ce07324fac9f503ae28027b2c25b1c413d4613291d49e3b098c9454f1384b607825e0d0491b4d2efe5e08bbf064d3a7e13182d29d2f12448644e959c0237ec2c384b90a32358a685c03104b6342a2b1c0310ac515e601885789d2721dc48f856496db120c82e4b6ba02e40ea58ecb6b163a18a45b64cd982d23362748d2190c9a45821f3c3f325820f9a5fec49b1c0a37dc5fe8dfe9d1f168478e4e8d8b463be2745cde71bd2429c6f7472f8e5e3e0a743d0d3024539d61bb80c69cd712dc2598d369c2f12e425b8f12842f08cc1168326837f41ac46e8f5910d212e47ff808f206e056c0df80a48427084c10b83269c2b03b425b8ad48ceb099435087d70ce935d613291629ae343d487f4d6f8bce138a3e2c7c50e8135b683d878f0eb607f26b5c3d105b1355e16f82e303ed34561e8895c8cbf01141d1865e9a2708c41694d0d844e078232fc65f1a1934461e582d69a1f39b463d4d0d83fa041e16f8106838f011c0e342d187a20b42685c5d924fa47cc0f04cd9827606ea620d0a911f530f633585d10dae217260ac8010935304e12f9218981f0ce47c94c0b8bb24982603c425249d3016212924c97fb164c24d47898f721e22586c1c31e6d02a646e886901512bc639b87da95bb40e4835492d8a161e12475c66b0db21a3a22bc77708ad1fae2ec85d10efd1f8e2d286ed09351e2636c92b68da31b6493a4681879e0b5a271c25f09c5183e0e080d7037914ee33586d71fa10136387848b0c160134583853b0461176e04a82308abb19ac36d8692809b1c3c0264541890a3d92026c48b0c1623cc3328b07009a1e24193853b85021fac22b44a1885232f2221c7b9201d0f9e67484b319d507160e283e68283050492c43e58a3a2ff21e4c6db24e90e5693b8f5485ef120c92842f59bda17646d142eb8b1647b2126c4b90a8107261f681c90045042e4be87e2820f0cf4193408d8baa3d3a00bc6e90da100061f0808d002e00042078009021645748a4924f08d601242469167081641d433585f704e2493412681070dba494a126c4291b09042e000840f002e452402488f32439042628d903c820f14748f840a7a0ea08648fd40018002005c04680091b1a35a4235803924f6356a01cc0351ea1002686c919e8003)))) (q (q (ReplayFast.packedGroup 6 0x41f26a6cfdd050a43c268ac4250ac5245e1118469122d33d636489090f511ca639d8728989710a48494c418d8245aa61dc697215530de2b59062837f00bc0df46f3863a0a22373c6e71d9e3b543798e608dcf30dc72f86e71cc930de37786eb1da130d695381fa98631b0c1d787f298570b148014c23875a0a42296c3190e7e139a072c2c501c904fe296813e982b09bc8a84c1382a60f5a600c5af1fc12ff613787d122812fde0a1919097d3095c6004be7819e144c45e915e97c718dc5cd4215842a008a41dc3490eb620ec3c74bdf902a452a5eec32f013e0bc25ebc7710b7a4aca5eac46324e5036606b80d900d92f465e88f150b0e3bda5e8c5890b263bb25e7c58f1e2e3bbc2cf8f10979b0c84895456d80de0eb403645678ada159c22f485b90b6347a5e0c48d24652efe3ae878e977b179c60e440b809212342054bb380f2179c57185e717722ef42318317062a0c2c18c8bb3000200244758bcd17ee10940e18bbf178241246254bc1811e12e47ff905b02b6257c6154bb9806605540a48bb8977b308c57185e697731cb439f82df05ca131c06448598a560b841728858976f123c7fa4ae988e63db2136c2e305be00d413681f695c70534474493f85c60b941f49196924f19cc23790da91db0b8416f8263079e0dfa42cc16d0249179e04285e68e6321ec72445e78bce01e439845e78bce21640418be310de11cc133800f006601847ee8bd5176e2f9c231842508f219bc1f0904902862f7c56e8bc290b319fc2f3885911d6020c5e748eb8e7a1cb417182df04c200d439285eb03fd21660418bd50052020c12d81c30cda119c2f384250bb2217494f92810daa1bb410e827105ae0f445f4473181062e92392c261006a08d46ab46cb884a106c60c4675a17e2392330c03310dd18063a891da8bcf020c5e8457984de477a291c0c30682032226ac265046a179c90d837b00250d6e2f2852284671094218842f1d7908b6024848d02e208b411984d4827f024c1ad813e89ab428c0364461a0c6155a201c5c50c290f1e780858b1e0d0be687b82ec85eb3924846907285d73524122c599093505de2e4927081473c7405140378d66480a00ec03704be08d417c80c9003a45fa0aec2351add045e94888d6814705dc08b815d01460f8c020841b05d600a41228bb919e22edc23982670cde017c0078ce308c61354677870b209233ac7a88ced0d72429c47e88d7209e0fd467a85c91ae90916051815d022e05dc1758029008211fc1f18263048a3744239866f0386018482481431b96350c232808f0a3640c2122c0a308c6057408b817705d6010426a82630052106c23f83e30cde070c824824505ea47fc00783c720d62b7446b8bc3178a353c8538f511a990f1e6fc8bdf17c2352c7a8808f1bee21448344245828623a44938dfb048a380217acd5115ba37ea175c41b08fe0f8c66f8dad0cde11cc133805f00c2003c6cf846305d634fc56e8bc085d705149088da71b520916277906a82ef028c08b815d083605dc122900f0af2373a122c0a302ba045c1224177883609142bc8ce3083609142bc804108fe0f8c1318bd717aa096c8248dcb1eca08946a18dd502861c3c1e8806100b60b64225800f046e05da122ccdf1b3e106c23383e32092369c83588d7254a429c69f92c71b51087e23286b911fa0a1a0e4c14311d105760518f6b2096228c225846108e2045c0ae821f0836072210fcce319e2405c67741c9839237ec6e883c71c0d07260e486db0cd60f8c1228dcf0bfa087c79188e5207a09c435c8fd8848b0f8c80b92bf11ae4a940a18d4e839337e480b8dca82bb045c451847108c209847b580a307c605746718cf119d610440658cd7254a345447d904f19e905761308035046a355c08b88a308e2118482581271ed6028c20d802702ba37ec6e88e9517ca433c74b82eb1c150576051841b04c2045c451846120960f8c0ae81c9028634546a18dd5254a23ec82741c98836098482583e320d6433c46b92a5028634546aa415d81461b6c3358027083601041308035046a355c08b88a308e2118423f83e31b962f840658d4b011e34546ff815d0cea172442e83f511be235c46d857f129e212434782451e8623fc60a415d8db619ac23f83e31bee31045fe41178106028a065c1432095028e05182f52092100c06580a301d20724013811702ba38dc1e38e3a82bb05747928c3a8807028c6d18bdd02b9032e05180cb05eb2ef40ae8cfa8197032c0e4c0a3082e045a065c0a3022e028c0e482f501950c9613183868393028c074904908e6099c385805f001e07240ae8779064a0c4c39287310eee30dc07b84cf09722b8c57486b115c9072671b923f1a0648446ad4117a08e3882065c0a31c7a310c08b40a39ed6412c451844b08c211c405181c90806032c6e38deb202e37b2201cd171a56405c69641c987f2491c20f8eb2819711fc0658eb31d6a3abc02085fd0dae19ac0e48f331e46146c138926b1aed032e0658efd1e120f1e8359053043d032e80b8efb1a06050c6c540a3914611c423082611ed6032c2e483c70146371c6f38ded082e41ac46f857f202234546f843c781961724451847108c209847b58d171a4e34b420b802b07ea237c2bf90111a2a34c2051c0cb0b92098401a82351aae228c238846120963dac1f180a3082e0f1c75a40a3846a) (q (ReplayFast.packedGroup 6 0x2e6c1da87b3104a20bc34989ed16be24f488e922123590ed617082df07050e761d9861b0bce062417082df07060cac3fd8825105e274a0cdcb2d0ff6303436a82e105be31143c88c3f0e2619ac30d819b076614041ce8189029a450c1c18c33104a20bc2368693127a0ed4195850f13a72d145a08f332221143e195838d077a2334464896512fe2e6c4f68b5f116a46b21dac2e105be274c5988b37167622d419b91111f7a46b21cecc2d03362f6c1da83b3181a1e44389861b165a1fec17082df073a0e0c3e98833105e30cc2ce8b3516b22bec0978f508a03066c1d982e105be1ecc1c18c2d029a0e760ac8bdb0e5a0c2c39f83191866054c5dd80fb099603ac25a8aba833730343c887130c3630fc596872d06161cfc18c82e105be2bdc3d9819b0cae20e441b8c2d168e0e0c5a585010a1e2d247e08ab68337186c57b8c0d188a1fec36a872d0e7e0b8416f819b16662cf44ec8b4d0f360cc45cd8f5112c2258c04b89050c0214c4236839d16a220a45a58f3509962d221cec97f073a46b415d90a71149066e3fd82df07a620ac41e8bdb15fe2c5459a837303362bca57fc2e115fe2c7c5ac837303362bf257fc75106622e6c7a8896112c625fc4828aff162e2d1459f83730f2e2bd429b87be95ff18040978b0106e62c8c57f8b1a96032bec5808aff8b160e643f24af78ff60b8416f8b1315ee0f4c415883517b62d845a18b3916422d743ce839906e60cc45cd8aff1ea2258409491bc95ef2c4c3fd82e105be2c645998b3d169e2d343e9837d104a0cc45cd8c3315ee2d447a88961025a1e741cc91bc962720e44178b4e8f2330346228b2d0e1230e460687090e661cb418b8315061609d41458b1316521a64593861f0f222caa596cc0d0e720c5c18a87f30e2a19fc5d98c4517fe31241458275165a2c4c1358bf2965b303436a8317062a09d45fe828b16262cbc44b869b114a2cb440182ba9f833f347e050ff8c4e2a6287ac58712952ef64768bbc981b43d438386ff181943d687a90ff052a020438c8ae317b543fe87f8bff21fe43d436a8701187230fc3368fd1183943fe87a8bb30cfe1c6487cc8ed0bcd43d638286fd181b30345ff90f1a28a00045fc4c0d810a01dc5d78bc78002307242cc3e30d2624f48f588b9181a146c42c8bc68aeb15d41d880df0fea1cdc27650e98736033c459400d801a044608891268ae315c43d450939b76424c6dc505fa0be17ca86ec44d0d4a17ca86cced10201434e1d082c707b943367688ce0a19734fc12d8d50a1932b9c75350c380f2328285ec9630f0902de1b78371068203f405b805aa1670d0405d80faa15f0c8c91b50ab889a116c3534047808e01b2852c1b9107a0f721abc39706ad26ce227805c804726cc011509988a6464a321c1eb0c8608ea829c29720a54216842909900f601fc6f550999986021c64050938b16161c6da50859b7a329403e8e7c92fb25f48d6508388e61a7a840c03500b541de83b907d80ee021465f5077994201e473c507180ee02146335069851242641454bcf97a22f3a82ec4711145414e1028c0e8163157c058504f84664914759417f8aae16ea08ec11d02fd3a1e2e49053209d0476743811ca0a718cc31689eaa09f27bc553862f15311bc61078e630db6395a107c6f10dba3ada105c20f04150e763ce897f04ea0e72826c46724b91abe01384b50d5d150e2368542a08f1b0c1454ff18f723fc281ec5710d9140e625c8d62a06f049c030479f92121e7a811c469037d407645d894b117215fc46b868f0a6a0fc280bc4ff2391082e1058022a0231d1c3168780a01f0f8423490a68d431c243504ffb841a0a427fac76b03fd3d4e2498f52837f04b40df44eb92be01b402284ea8f971d2c5cd87c5a166258a350c7c50cee1f2c2f286a08f8b1a8c35285e50bc61f127f6c5d90ba63b0a240c48120a63d527f0c56b1e813f6e39d87350a5d34360148d0c84a719b40e186951fda094a605c031181536a623e8da89f531c9c7d447c18f821e027dbcfb71b5a17546e84fb78ba2174c6cf4fa98e6a17ca75ec6471f593a9e9248ea71d7918d631a8f3f83ae1dfa768c1531f513a0e18d830d04713996789888f1e7d32ae6558e649b87023c28d80271da132ae7418cab1f6e370c7eccae300013ede0418e829f5311cc13791e29f0719b48d14cab80f232aa4a9c46b253d1f064a986f88e3718cc0eb8bde87871f0438d87c2877f0b7c19f832685ff0f0c17f83be9ef314348824f518e963ea45cd4f4987763cce7cc8b9a97a315642c78bd084530884114877e818b11a40624f2588da40425eac189014508be2108bd4838f08bc0e34f2388d240da2aec4670ab938162349180850f11941434875804e21d22d0c5a11c092f060b88bc09e2f0e348974f1587c64202084c46902113a562d68e9497fb095c7a448ed829a23b25eec75717b919c62398bfc838b19c40e24b9d88422e72728c3391ca13c462348ffa986f037c61b4bdb8bce2f6a61fcbb3187d0d4e16e83528d6f120c35b47a78f4e117a783c41d25913b565e6918c9da312d4768886b0d5d3b46232859923ed3a5628f85529d27056c08f4e8b8bee134c2bbc7e90aee123c8114e3b89260a1489090649b53107481c4d75891e3f6a1adc5e306b535c60a4904a9a273f7402282830e0a490c6894d6f8292410a6abcfdd0092) (ReplayFast.packedGroup 6 0x17a47fa494b923a320c63a844d07da32042e88a4b1ee204045229199232231f40a984b918a124761378c75002a0fac5d38ba511da3b4460a90ab18a231f425c90411489241e63a83e918ee104463c48ed8f921f5c7f943558a321ee41aa48eb8baa07822b9c57322dd221e10486b51255058e1cb8fbf02c6221c46148c5840a0a7411540178846005a42cc7fb229520d61f08465203920be23285870a32252a357c08f0d5d1eee3cd83568d1f0d1410682388cbf2e9c0b88bd8849f15b40c141c784e6093a052cd47014a02146a040a980620e52052cd431a8e2f145e180a51aa202a462f81c71a7e432c4a28d151a9e354c299c26305d7124c68941c7814a35440548c5f0cda351c212802b08c60f845e28bc304c2228c22584711a96071c1fa88df11ae236c2bf88ff05d6354c14187db0daa1c1c34787b91aa90bae23c86db0a66441a0e3c0a918be228c2388d4b014a35446a3842508c617242e88d4f038e354c23c86db0cbe23f4175465f91b2197a054c0791a8d029605280a91a8e01e462f886f001e00cc7ee8cd71aa6028c6a2907504e2426c44d88db173a3522054c0a5211e049c6a3842508c63b4466b80031a9102967b58d3e800712dc07680290f7602a446e88e103a221a410080a500060162412c4692071197e7368d48838f0a0c0e384930e0a08d47ee807105ae003c00c865e8fcb1ba48508f5c8fb701bc02282d32486085a3dfc2db07223cf439c44bf814212fa3c8c3370f1b063c88643a98752035c2b781b10ff20a140c3475f89fe065c88247598f363efc72491da8e433e2c7d94305832e02742858815220a0c147cb44c18ea60bbc42a897b115e241c88d8f5117321c842e884c08e7f1d2424f891c8e7b0eb494247398ea20bb2399c75d23f11cb65ee8f8b221102c62af839f01621f9448789828e4b1d7c1a182fc8e231d1c28987848beb3d8c2fa875910851b2e49188ac897f1d3c17788af10aa241c4bd84bf0e421efa2a7c15911d1143e1728bbd04d914065d98c1c85cb0b945d98c2d085230fc136872d06161cfc18c82df08e6099c7b78f6b10de2fcc0198bbb099a03b470a84b7087a2b1456681d903a22b8432a8aba876b099c8334315846a004a172c3b5062a19fc136873d0e5a140413185f317e617641728bc904b609b41318bdb0a1e05540a98c3302562c12287cbdb06160c645dd80f701d22b1a172c2e105ca050c091844f00c11406475826c876b179c18ac8ed04d90b8e12d8d14822f045c736426d97fe2ecc33f90f084af05341c3419b862a095c1368c11033609542a782e317d9095e0cd82570a0219fc5d983b517e514060cd8259187d0ed67b5850f03360954171c2e305be0ed43278500876b066c12a82e305be00d40fb426d8c36153c1368c3f062a066c12a8317061609645f68241076909b6136854f862a066c365867f1766095c5ff43b58e7a1cb416f85eb00250c5639c872d062e0c541858319076a153c33f870b0e021c345d98733188a1fcc3c68c4918722fcc4768ed1047e2f6c5dd80f7044e03a455e8ac1157e1ad44048ab5058e2ada2a7c3b5033630fc87c854e8d97066c12d8c3e8a9f096c5f943b58e4a0ed4287c19b04aa1cf439682e305be17ac280c03503fd0ed60e5826d8cfe2ecc287419b981a066c1da8501176630fc38582650e6630e41368ae708722d9c2a7426d8a0230fc0cd826d181a1c2c399867d8092123495e454f8a022ecc6134545892216b40b98fe88a031c440cd826d076a14042a288ed014515166138c1917e21b2c2b14501833609b4280870f0cfe303439e87390e5a0b8416f83e9091a41d416382c10cfa0e041bf87db0a9e1512388c19b0e4a140633f819b181a1c4487c8501183914ee3118f3e84db09b41da819b0daa14ec3858725175e307461f8bf30cd611ac814453b983a3034399819b0e7a1cb418b830b0a021e3429d81cb20be08fc3c882671872175458e47918a023034388453b8a023034388850f9ed62fca280c3b503361c3461c853b187d0ed66068c4504db179c476819b84da2ffc280819b04da0c5c18582391ed62f1a136cbb30cfe09b4000914484db02145fc419b833602141da419b876a066c1108bf3183a140413680008a0301dc5d743b58daa30345ff8bb30cfe1c545ff85e722860f4c604814d182e2ffc5d984670bce11e417082df07060dfc3d9855d127a225c60b866b062e0c54280419b981a1b5418b831505c20b7c596819b182e2ffc23c85e71766119c335914307a630241da838306fe1ecc2ae893d112e1406134828b17da407c42c8bab20ea2fea1cec8cb05fd066e5968c0d03362ecc33f8713073a0ed60a685e6873b2ecc336861b0ff60b8416f839d076a2cf45988af5105620e441a883d168a2d045a18b3f0f2e1d2c5cd8537235d0ed61ce861b1766179c1da85010a1e119c3fd86d50f6620d4412882f0d2627645a88b4d127a44745cd922112f9143e2f382e105be0f4c1c145018c361fec17082df118223144b2897b1736140441c882f070514065a688350ff62d3457e8b5d107a180429b8b58876b0b7c1e98b32873b186c2f3818905c20b7c1d9839d16620e0c1c687fb106620944178b3516762cdc19b83bd119a23244b2897f0f0e16348d6439d8766186c2f381891766119c3fd86d506560e741c683bd119a23244b288bf12fe))) (q (q (ReplayFast.packedGroup 6 0x2e65bf80b906560cdc5bb80e5172902e616480d916fe062405c8b7703d60de45cb80e5172a205465585b10ebe2e1442c8adb036a06c458487bb96221e444648365117e1eec5bd4859902a455c285896d1d0a3e3c29c83011612214e1b58b7a8ebf2dfc89d8adb06ca0ddc5bd8b0903760e3461b875f1711039641b8f9e817302e43a8874b172e3e845ca40b9859203645bf818901722e5c07287fb106e16c417f8b95119a22ac4b282ef012e1cbc3bdc4c917091cbe8ab866788aa2b6c0b4c1b516110396655881515de2e5205cc8330d360df41b68b0916f60e3405c40d996fe0ab45b482b316ae0a8c5b982b91726039406c87fb15822e2c0b4833f16ee0d2c56d834d172a1d2c40a8b970d36199c4548963115e214c14a818906fa2c240dd809b202e2e2461b8b85125a186c38c466785de026c1be8b0882d32dfc15c8b9305662d5c1518b73055a2da407280d9041a0a540b489631152199c11d81cb03da07ac5c78b770eaa0bb2333c6590c9e2e545c788150e8e2e5c1bc8b7705da072c11c416996fe0ae45c982b316ae0a8c5b982ad16d2039406c8ac117161fec0b486590c9e2e5440a8b9706da2dec333871b86f22dda333c61b171e1a6c33386c5970a152457691548ccf1d1c0c4892d15b606d40d88b091622041422a80a1115e220c098416996fe0ae45c982b316ae0a8c5b982ad16d2039406c87fb052a2bbc5ca8815172e1a6c38c40e58652039206cc0d9119a25944558b7f05462dcc1598b57041a0ab45b482b917260a540b48adb0cce0c44186833f069a2ddc5ca91bb22ae425c5c58b8509fe2e2461b84a309d206ec8bd82888ccf0e9c106823b03d6199a1d3c61b0cb2193c5ca8b8f0e8e1e020b4c2a316e60acc5ab820d055a2da415c8b93052a0d2c0b483a68ccf2ddc0b4c169172a3e8432c8b970476072c39c45ef86ee0de458487bb172d0e9e5bb837583d608e20b4cb9b237e186c0e5823a81b32dfc1518b7305662d5c1568b6905722e4c0c483750696039418080d916f50396195833716ee2e540f5865901c903661598b5706960a8c5b9820d055a2da415c8b93052a0e9c1b2836b05160a245bb8b090d8a0cac3c680d916221cbc0b4835c86eb2dfc1518b7305662d5c10682ad16d20ae45c9829503122b6c19a830116f60e9c1b6828b05122e5c360840b06ca0dac66c8b77161206ec1ae809b02e605bc39b8ae709da1cbc4578b89069a214c80b8b9486030e341de42bf85460e3c1e042159ec22e120c2c659235102e61dc88cd11560bbc22a8097170a15242f740ad89fe132c2518b8880970cc453590970a06144427b8b8515b62e248898fb50ef6036c25180b9015a012c193821521a903fe1c783ba80272e545bb871b172e075c3a3833905da22a4465801316d20db41be8b7b16120e3415981990771004e5ca863316ee075c8a5881f17261c6c47b8b9106721d1c17688ad112a23145b986c1043222a446582a700263d2c1808189030a2b6c07f828a8027004c5bf8b7703ae2e54319874706720bb445688a9112a232c7a583010312061456d8f1d01f1004e5bb81d7172a18cc19c801316e608141158893115246fa009cb770b9208741ba82bf00250dd61d081d7172a18cc2e4821d0efe199c331819b058e1de410c837510b2367457f8ada86eb075c0288adb068e06e40798b8b1c263cbc27b8b88857f2ddc0eb8b950c660afc0288adb03722e2c1ba914b10262e5a15fcb950c660afc1d08b7703ae21640288ada95ff075c31987470672061607780e9030a1e1242cc34710b20f72180c30106060ee257ec32b23522dda57dc33707823e648084af786da2dea14bc297238923de19985bd040e075c3aa82ed114e22b44998923112a250c30385e10bbe08ac462866b08fe11ac1538f4311ee1a4a57ac04b08192bce3b98309121e137a0b1c10502c52b9e19791c295c31dc410490e8959b033c45e44db89fe136a563c64d08692b0640d882105662e5c5ca8fa116ad1b3e36482190d9d2afe33986fd0d912af67628fed1c492ade01881e091d700c44754ab5882a245a4fdc6b51d3527b67ff8d3c93b30d6c7a94907841a1cf2476c70122051486188830d030d115605082ee82370c3418881ad0236060a061ce7501850d6e290845506b502a64e98c7311da17244838c750d22320c23589d904d202a463849d993a631cc4768691190631d4226801507d6018c8a8815318fa314425c8259208227ea4e9c44d002a2472476c44d002a23b4639891d84c6017a476cc750d22320c483898318e23d5446f803124da1a446418c750bb231c41348243089a008400a81ff06e2018a348c26f12f90e5622d844d04de23b43524243848631e213dc66d04b61a42121c9d3120e31d44c18c710062247423183f511be15fc446839513b2320c789866d04b64a041998c0b0d22158c1c7820504f6090c8d849d9872a31cc00a886e872b00541ca91ff19050e564e9890718ea260c638803108c60e524e9cc75130631c45d38ba50b92176464188ed04de42aa4c1c26912fb11344a5c01500bd247648e8c8318ea0fb400a801f129631c42ec8a4b0be61d9c3b4897d249631424bec91d190631d44a58c710bb2292c1f685f30ed228843b38a45014212e44d4815918f9252e4a58c75089a008400a83eb233246441348c7d02a6314425c8a45099e) (ReplayFast.packedGroup 6 0x2e545c58b7f1042039484b84f71712035456d874b066e012c06c8b57015a025c05a82ef161222a40ce839c815b0d2c06d80ad01f503665ca8b9b0c361d2c173833700262f8c3148b8f17262e443b385c318822dcc07f88cd11560bb40e585f080972e545bf8b8b01aa2b6c41080e5212e13dc5c48b9b0e960cdc06c88a91196069402540d985da0bbc11180971e622d5a025cb7f10420cdc1de8b7f071a2dec170838b01aa2b6c41080d90566012c1a58b5681cb2e545bf8b8b01aa2b6c410833712da3e3c0728b09033a1e3417f83bd16220e2c1c7838d01ae2dcc5bd82e101b20acc1568b5716d20614106834b10822fac19340e592da3e3c5ca882101ca069417f40e5972a0cdc4b68f8f104206941de838d16f60dac1568b6881ab1d2c41083372376068c4b1896d11523e3c17682ef05fe0ef40e5809b052a0e345848b7b04420dac5ab8b69047a0abc7948b930c9e2e3a05cc1e903ea0352056c0d916fe062453580b916d203945ca8337015a2e2c410816916ee052c0e082ff119a25942818b85227602ec0f381ef0ccd05a641083370e960bfc46688ab12ca3ca417785030f062e3c04b8b8509ee1d9c7bd8b88829703945ca8b7f01722da40c4814b06f602cc5cb91ab171e1a341b38f1716f5052e0728b9516fe02b45c58821066e03640c48adb0a220bfc466837b12ca472c5cb40ad81ca2e5405c8b6901b22dfc0c48215171e052c0da81ad15b62c440678391066e0ee446688ab10e23ca45bb8169015a44041bd8b96815b142c5c2876b0a9602b20b4c097017a03c42858b848297052c05c9080829703945ca8215171e1d1c05c8b6901b22dfc0c482bd16ee052c3b58765170a2e5c40a868d05fe23344658965120a455c3e18adb0a7205a20a5c2bd16ee0cfc0728b9501b22dfc0c482fd012e052c584854916f60da45cb881505fe23344658871110206ec09a85391709152615e8b77067e0bf40a58b09012e03945ca8215171e1d1c5bf833701b206241c683b9119a232c4b28871110206ec0988b85020a2c440d88adb125a186c30f8b910713084411f42bd842a2e3c5bf80e5172a0cdc05c8b6901b2062479481d91152232c17f83b9103e0e3c1c88b9316e62c4416281ad03622c2456d809b208633da10acb7f01ca2e5419b80d903120af446688ab12ca15242ee8b770e960bbc04b8389042a06d40d68adb16223ecc5c287670a961ca405687832202207c5cb8c3b17250e2630d864f1736207c5c9421596fe17745bb80e5172a1d2c19b80d901720af446688ab05de2c240508b85012e232c44081890712085426446678696035606a80fc8bbb03945ca8b7f01b20af446688ab0a92232c440887112ca0cdc0c491ab012e052c5848135026206ec5c287490a722e5c1b48b7b020a2c440d88adb125a186c2ee41bb96fe0cdc0c4913b15b606ec80b85f5986e2e222eec2bd23562334455854921b1153623c904c8a93072c0f891bf16ed0856298854d0a922c245c28749026a115410a42bd866e062417f83b90ff6207c40a838f17262e5c5b9864f0d2e0b1438c421596ee076e04b91aa81cb02e406c8b7f042a0af45b485f5172e0d340c48a690e9a1a340728b85177e3d843fd88370c36191c17f8b931722233446788cb0b7a231c4aa89050bbe177437b86fb078647040ed846908f21ab48948799234503965b485f5172e1a340c486671726206417f88cd119622ac4828405239e0f0c5bb8b7b0a720392333c83715dd17d61a688311e8d0e9e3d28b7a842b02e45b480d9031208547d08aeb171e2e4c3438b8b09322dfc41180d903120bfc46688cf1156255479486fb16ee186c8d4421597162da45bf8b9710360bfc46688cb1156241410a82bd95d62e3a10ac81b1e52473c3468b7716f60f0c29b80e586ce2c2205cc0d916fe02e45c980e5172a08545c5882309320af45cb884319563e341328b8f0d0a3c3215ec0b917262dfc06c80e5172a08545c5849910460d343ba850f03120de45bb832b030a233c4aa837d038206f44838b730bea186c32386f90d662e4210ac34d042a1fec40c8f47172d08560c483a7172e0bfc46688ab057a46a45bb8215080b1d4419591170ccd0af63298b8f0c8e2e4430d893723ae2dcc10682bd05fe1a1446788cb12aa241437b86ab24de47645bd43a786f23ebc4188b7715b632ac7c28f8d065e0af43238b8f030a2dcc5c888cd126e475a072c0b9172603645bf8189066e207c07283a706f206145bb88cd0e9625948088781171e186c31281ed0ec21a747fc8b90874f2dfc5c9881f066e1df40c48b97107e1d1465582bd16e60e3c15f8afb119a2e3c455896503da1e0430d86251722170c10886151f12122c86885ed0ece1da45c2872f16ed03965bf8b93103e0cdc3be8b8b108a126465582bd16e60e3c15f8afb119a2e3c4b281ed0a062e143b380e5172e1d143c087830c36189427b8b911712170c10886151f12101486885ec81cb1d9c0f683790d3a2ddc7869097173646ec36b84f70c36189456d8f0f171217b45c886111f6902e606c8b7f03120b2405c8b8b01ca2e5419b8821195621041bc8b77030a23344558965074e425c28184f7170a2e243b184a3059208f40e59179012e13320c2c30115ed039605c8b8b059203645bf81891f4219645cb881b15fa06145bb82ff119a22ac39c81cb0479)) (q (ReplayFast.packedGroup 6 0x293a156c2ad151e2a444088a8c857b0fa4757841b1d490ab61568aa9103a2ab2156c81710262a9a14bc297101a206455842979556200c554423b80ae267a10ac21514a620445284215903e20645564211868a02e2092cf23212a064c724408788b2049203fc45908a646842c0407b889a005402f826300fe1a440f48df1010e32ac000807b199102d62a580b50991082e54b89e50c6e2a62043ceb900ff01fc4e98caa80ff07a414a80871baa1a4403f41f58ef20c7c191877705121b4a0f7c44d002a017c1b9805c80ff000403f80a883d3113400a81e7829a01720edc25b24c906ee1888fb883630c6418580fc824b007c08f836b0249068e26484a8833b05b43d1419788d214642c49172831f11a48b9418588d238a47884169896e349a0abc4331d59052e1a58906826b0cc48084131868a0b347e140fb8eb617aa072ca1d102a286a06dd16511e103660cd8767158e131c2a38ffc81ab036c06b8580817f1d2449640bb819e0e4445940b987420b0c1ee40af8ea2074417690f7052d02b6161868e81430bb43658f2a8123206415a83ba809713d4068910880270284009837d172d004e00980af16ee02845ca8b7f10a620545cd896d1f1e258c4828961117e2f7c19b8f510e9609541c6879b12520ef43e5866d032a0a8c5b5875880272e540578b770e9602840258b7f066e0dac1be8b7b172e1e6c40a8091002618dc5c78b9301f6233446588ab120a0bb405c87bc81232dfc1be8b97102a0dac5bd879b071a186c3a582db024e160c19b876d16ae02b445388a910aa22fc465896312f646e418090970c021ef428d846d0cfe02ec5c785cb10ae12b4048853d122a3ce40ca8114817707b408040b98cfe186c0e585d302022e3a056c36b16f60df45cb8b5701722dfc3a5833705de025c3bd874b16fe0cdc177809716ae10147d98adb06962dfc05691c717122c442798195220102e65bf88150e960cdc29881570a9618045c28979115625947d9909715b613cc06a40af86ee02860258b9516fe0cdc58480b9172e1d1440a80a116ee02bc5c9836516f60e3405d878112c2258c4b688bf120a3e3c8dc91db02560ef205dc61b0c6e18b43128b57171e2e4419f81f10ed208442e1823b04ca17b2057c8150e8a2c2419b80bb0f021e0c0578adb060a13fc5c28b89186e1eea057c61b0e8a0d0406c8b8f0ed207cc34c80bf0bda44ec4b983650e762e1445f8b7b015e17bc58840d9a3a6187c5ab8b910592084432140bb902a1d14584833712c625b44828f8f0f1a2c4406c8adb0362035c85980ba81b3205419b896d1f1e065c1de838d06ca2dea05fc1f3227602ee5c283650a72476c5bd40a1972a2dfc05c8b97102a1d14584804b066e02843c08f5112da025c04d8f8f15b61e3405d8b1081432e540258b0901722e5c0508b9303362dfc40a8745066e186c06c8b1101ca2e3c05f88a9119603ec5ab82c9202903ee19b8629172231045b9829d01fd02fe17681cb017d03961738b9516fe20543a2804b066e004c30f8b5717221de410880fb212e258c45480e505dd03ee40a8745066e039417788a9119603ec56d830509fe17d45c240fb81ae0d2c193890707162dcc15183ba81cb025c04d8adb03620d2c8e340d98c362e540258b0901722e5c0508b9305ce2dfc40a8745066e1e4446688ab05da0bbc0e5809b15b602fc5c780130c3e2d5c5c882c90696467205fc61b0d320402050cb7f102a1d1419b80a116220e443c890ef119a2d5c455896505da0bbc5cd81cb0136186c3128adb17220d2c1c440a1902a0cdc05f8b850a72028425f8b9909823d44057867f171e186c395929c817f20543a28337186e2e2405f8e5120222e6c84b8b57171e186c27f81ed15b606c47ba40bf866e258c45482ef012e026c56d80bb836203e205ccb0900962e545bf833701722e4c40f80bb01b22e1405f837916ee3d445cd809b12da2b6c7c781b10f1a2c4206cc0bb103e0cdc3a4878112c622a422a871a817718b405d8761171d02fe5bf8b951726207c19b876306f22ddc05d8f51012e026c07c8ada8177186c31b862d0c4a2d5c5c78b9103da1a747fc40b9809620cc34d86c5172a2dfc025837916ee1d2c584833708aa22a4465896306da2dec1c680bb01721e1205dc69b10660cdc30d819907720a5438c40b996f60de45bb874b16120cdc22a88af1106028441980b91622063c0828130817313cc5c4850b15b606c495a40af8a1613cc56d8b890ad63c9a025c0b916d2012c5bb837901722da45ca804b16ee02bc4b1890516fe2e2c4108b970e8a0d941bb8b7b161214dc8ed40b9972a012c5bb80af12da3e3c4b1890511022dfc5c58821066e02e45cb874501762c241b38b7b071a1e6c1dd82590f7902ee0ce853705fe0f0c153868d16ae04d40ed8b8e81730dec584819d055a0bfa057cb7f1716208419b8a6b0a062e1405c8adb0a22068c3c187870e8e186c5c780bb16ae46ac19f81f1015e02fc105823e81770cdc3c18747171e1d145cb87870c361c7c3b582df0eda47343148b9317221de462085c316e630ec79d81f301a22da45c484a3048e0e9c3a040b996fe0cdc5c588210a062e145358341227602ec06c8b5723a602e45c740d996fe0cdc4108503170a02ec8d58b8f0e8e1e0c27b80d5815a2e22025cb9516fe2e2c410833701ca012c2818b848097) (ReplayFast.packedGroup 6 0x4362e1881510122ac207dc1270d6503961f6875b0c9617aa061c3e90cae10d2043c6b302b21acc06181ef010e0df4529408783de1a4403d80e5010e04045258abd0f72038c7678a4f0c3a18bc254408780f61a4407282c9057a07bc04386fb149603ec4ed81d703a6097a07dc6590c8e19745278a4d1486205c3ff83fd149229540fb8a46810f01ec34880e505920af43d981ef07da0f7c1f48a51042a1ff40718a550f7203ec7d1865b0c9e29345218a4b07fa0fec1ff868d0d061a2c52389f70aea0ddc1b58087138228845198d7903ba073c086810f206103ee0f7807b14a2204c52487fd14aa1a443d9821501c60c2c1708a4b0bde18ec07d8a4c85c31a340eb825f93ee0ddc51040fb881e07bc34883eb07d217dc1fe8663148e3ea47d340e580f61a4415e87b303de0fb4010801507d60fa40728a51042a1db43fe87451026038c52a8a490f7203ec30d825f186a0c2c2f785e90c760ce47c08a4d1466081c1fe8a470ad215d479389c117ce263a12fc65b1486107475d40fb80f61a443d981ef042a038c3dc8a510ffa295476184bf149a18a41bc82e10e31039634883ed01ca07fc07d80e5004200545778c3483ff008400a864b0cb230d2072c07b0d220af43d981ef149e205c3ff8a4914aa07dc523907b03de293c3488021002a0394373825f063e07fa072c07b0042005407285ef148619740fe40e58042005431b83fd03fa191c52640c38d66030c072807b0d220c041318f7e860301ec34883b7029a4452164ce2b0f72389215ec3e91d521ee475241f787d60fa425140e580f6206434880e503ee1bec15e82c901c619643dc8e251fda096c50042c98df6280c54b86f90d1a1b5c51642bd8d221bec15e89eb14062a5c34681d31c550af634886fb00f6038c3dc8e25057a1be4346864313c90af671286910df6273c83d864283ef01ec40a87b303de1a4410a8a0501c61ee412d8e2481cb01ec34888190f6607bc010801501ca30d417d85f503ee085407187b9057907de010801503ed039603d86911032008400a80e51f1a07fc4ac8f9f046a280c54b8f7f0d1a0edc8c340e580f620543d981ef0d22085450285c301c616dc34680e515320a6432783011efd030e37b80c305921aca38ec9310b97215417642e187d208d417045b7875e1b0c61542c9889a0054164805e8a8f0fb40e881d314622a6c1d3c7690be50b2603d8aad10122ac42e58a9103de085400d8453074e0b242a383af0d8608348a9806d0521151e03d81ef042a0e9c1648aad10122ac42e58a910036114c07285b7035a01bc4e682a30a8d16de0f78715048627342b785b6874f01ec55688091562172c54881ef042a1a441d3899f036a1c5438e80e5048627341d880d70ade061a38ec2c10d591c5600d845300da01bc3619152874f01444f840c38d661bdc4be83770e2a28c4195871d069a1e3c34886fb1536005400f875d14f21c944cf83a70186027c68f85d31a3a197468c850914cd1c963ae8a79069a0fac1f4879322b213443238a8514ce2a8c27883fd1d451c7651886910df62a6c3aa807b07d60fa44f881d71c56389438e834f0e6629e43c991591c462a1427884b514ce0bc432b8645114e2aa4551871f92661b644a1471d87d60e9c38dc75d098d0e9e4cf8015003e29e406183a68df70fb437d47158d220fb438a8f8d0eb627c42f5865123f217b238ac021002a007c54d907b146207f41a68bbf09a229e45338715133e031c04f85091a311c562688a670eaa0cac0e5807b07d60fa47b18659046a191c8ac8aa915462a1405083fd0dde39520fbd07b03ed1bee3ad85f28df3054c39246f786fa1aca36bc0e31c560764501437d86fa25f2121c19500ce090a2abc07b08b2113400a83eb003e26e42ab8815136e1ccc83d875d099b030426646cb954e2aac3fe8aa88d8b1a1450046b3889a005402e46ad8d861c5234ec56f1f0d12fe1f683e9097d18d64f88a67153618d4518469b952e1a34554420b9d0e082a17dc3ed0042005408085eb05f607da34bc6970d362a4c3fe8a908d37201c4098ab08d2f2ab45578801151d1a3e1f48e1f08363882333c4370cc519361f683e90d823cb2321c9f503a2074c514463794a601ec1f583e9042a293c31e88170ffe29345248a5507fa128c523462d84de1a92315c44d002a18860db805c8bdf290c2f786510429180620c8e548beb17bc10a865114c517be326864b0585106620c8e588bdb08ec53345dd8bba2ac44078a908bbb206c4018a928b97206c4108aac8a07140c55688211521059603281648b872abc4018aac8b0301ec28188151006454c557454994160ae450c454780ce3262288c1b3041a41a2281c81510362a3a260c99d102a263a25fc6bf0c2512b61f683e9154a3eb44f944a987da0fa45268fad13b5128e2b484e488672a843168a94880b187431189ea8787288c1dec32b0e710eee54d862114cd04c622d845302620d1486986d286470c8c87f8a5e8647188419143a7813e33e21cec6290c5629921c4ca6514ce1ff4535437b81ca282a1bcc30b13e10da61f68021002a1c741b3c75b0be10d9621a89dc8647187c532431f804200544ac8f8d03ed0c661238a1a860b0c14551430b93b620544f7430595422054526430180f60fa47c682cd05c310e486482c39486299440a8a66842b08545548aa7102a))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc0c380bf06f2015416141dd842a081c10283050c9a0dea05fc07b042a0fb41f48fa3060a02fc10485b706f502fe556807b058608541f683e91f460c14313864f017e07e453c8fb503ba13ec54241f98c4e141c1f491a103fd02fe556807b058608541f683e91f460c14313864f0eda267c28981dd14f202fc4b681f903ff451c54241f987d215a42ba8f87139a2b3452041dd8c9e0fb43b385f1039607c44ab8a30830f02ec03d83b3042a0fa456340bb804602ec7c6875b13e247e42f68651255502ee011808700f62a6c05d81dd155204ec53c875307de299c95584d10c3619144f8907b15460ccc15a8207146216f40eb822b21e61c7c448413b802a0fac00f87330eba2efc1608343099902ee0118a9b010e04ec32c865713e2299c1f780bb14f104ee0118ab102762a8c4ac818714ce13440c8ca311536008400a89f103fa14ea0c3c9591536021c0108015081e0fbc53c875d1f8a07f431a413b8c7e12fa081c6570f1502ee399823a815f1d7409d8958804701ec40d80fb0206008c05d85dd03ba30c43938fc5015d04ee1a180bd03fe0bf205dc02301f6040c043829d0176061c061864d027607dc1d786c31862454c3fb87270f2a1eac2ac91f91f8a064412183910532277c539899314da28dc199820701a213f40fc429987de279454a899914fe28ec199820701a213d40fcc3fd05ba2bca0c8c9dd14ae297c4c88a59146a298419982070e9e03443b9849f05ba0e340fc4187817601ec40c808707da0fa414b8a75152e0b240fb86c70e9e298c5408a9f09a21dcc24f84050b7a27ac83d8a2d05b6075c1de88a7115a215c49187b50bbd02ee03d881907660fb41f583e91f1a1d6c31e91f901ca0a5c53a89eb13362a7c0fb8f810e9e0ccc3b88207150228f424f80d109ea0b741c688b30612229c4878fb309ba28b41fe85f512b1008e07d810300f62064043802301760a740c38191052e030c072813a832301ec40c808708b6114c1f481f70d3a454c18587270f2a47e414c81910c7a0394366429988a64aac061864523d10646355819114c6277452b8a5f14b228d435f874f093e0b745eb8a60832306441f789e500ae26620c8c9df00ae264a0c3c0871f1a134409d830b0e4e3f147dd82e114c504ee5358a9d07de29ea05dc07b103602ea011c0fb020601ec40d8023017717740ee8aef015f278c05d80af15120396072813a817701ec0ee865714ba0c043998057132d02be2e489e3004200544ac84bf03fa289c29d8a8a804703ec08180bb15de03ec081829d0176008c12a813b0186021c0c3861b0c7e064450a89e5066602bc83d8a2883231d34346819107de0a6214ec3eb0eba0b042ab84c683232774506819114c10a6650789df14e6064614c8333040a074c2de90f2830f03ec05d802304aa040c09d80c3010e0fa47b189590f16061c9248a6b13ba283451184bf066602bc3118a60830f29c44e38a5f133227945148191019e14240e8872c82773e3432583688177040c03d881907da0fac4da82971432272416081f7071e29d4540877301a604ec54b8f8d0eb627ac8fc8f810666081414e899b147a064416e80bb10e504ee03d8819010e0fbc53184d113d641ec1998205145a075c3df402381f6040c0438021002a0fac00d801f018604ec2ab89a71356039401183ef0e3626ba09dc0fb0206030c09d818681cb1a6407242c187d6152c38d418787d245240c34243938e0fbc4e241878036114c03983b3141a090c4e1413b81f6040c06181b5030e04ec4c4805313f1061e0618a0d00a6262a09dc0fb0206030c0da813b1386014c4c2413b81f6040c06181b5027626840298a6a8277030c0da808703ee0dac09d82dd030e26540298a58830f062406183e9030e2644924865900aa261a0c3c0d30ee60a8c1c7833507722334464884b15c20814029816587da0fa45308fa313b904ee51a80531319040e03d88150766006c22989b7042a043408189cb02ca28fc3d58c3100e60ecc1bd810d07561eac1ae813b04850596081807b021a0ecc10a881502ca13040c3833306560de45178377140a16dc123837a830f01ec1be82dd0766272c10a831f030e2814160801b08a60a9e036828c830f01ec0868503236e15a454180d307660fa41f686c7060a061c1c882150b6e0de410382a7109623340ca83b8863f140c0da89cb0766006c229831e86fb140c0da89cb021a0ecc10a801b08a61b0c18fc37b00e6090a0b2c2dd076601ec40a8503021a061c08189cb0722085419a80cf02ca212c18dc31b0d7e1b0c182820906f50c6e101807b042a0fb41f48619060a0824103837b06f20ebc615418780f608541f683e90ee21dcc1828a830d7e18642b4831b0fed059603d88150206272c0678191066a0e4408683b3042a221446683b9052a061c36191b7051a15640b2418787660a8c1bd410380f6043428183b3042a20541f483b1035a160434e856f0aea443c3618a3f15060c145d1837b16de0b741048187133a0cd4068884b118246e408181818e2a06020c3c07b07660854281810d0ade0ec406b8715030d0c2e1d891e68603021c03d81dd14de192c1f78a8885c3021c7c6865905932a5c1f78a74857b1dac267425f8bba29545298801149107760ee8aa910462a420eec81910362a320e7c3e9086e4524161410f88b2007c091869d023d) (q (ReplayFast.packedGroup 6 0x288403d8817149e005400f898f0172291406385350a0a027c69940b98eba040c05c40c3804607bc04d807b0096292440b8a4f08b211342a887330eba040c4c780b99f8a290c05bc05713b5012e031802303de295404d81f7148e1acc09d8a45036a263c3a7818920f6288419787210095026e04d83cf039e01ea04dc07b0136073a04ec023138228cc3cd89a906ae041446088c31156220c09985310a72291404e898f021a28842648331012e470a04ec39705ba018c0118a5500f6085418d914e813701ec04e88130036114c07d809b0c561a5c15689b1035601b47ca8a391426091c1b989fe8137018c22c801f016e06cc0db811f013626ea05bc3631361027601181ef14a1026e1d28f9a80c7008c03d844d002a1f740618697019a1b2c04e87fd14a202dc310809b089a00541b0836300c5026e03d87fd145e1e5c3b7845907da006c229801f07d228fc1cc80b9019e0dcc4db8123013627bc1a28fa30262434c1ee8aa114360e8c35a89cb00e604146b9827318dd026e0dd875105b60fa419680d51436081404d83dd0746272c1ab810511820294455884b03161154069899d14ee3ed4541409b85b60c341a3899d0136470c45390e901a222ca06ac32d05b60e8432690d315420d1c103899d0136470c45388bf11660d5c068c0d113962a0c2b58182819f01ec3fe8a3f017206ec51783990ea20b6c3cb876f07d60fa450280d514360e8432690d315420c3c1948345068e033c14589ef133a229c355820712fe1f9c459855901a213b454140d580f61ff45028247147d033e194834505da07444f740b985960b1c18c8a04816f030c011807b013a1ff452887dd019a1b2c34b833d016e434c1af807b0ffa28fc50d836f048e281205bc07b0ffa06240d981b9036e272c4ce89b7019e02dc1af8a3e816f1e5c1f583e902c615642af84e51505027603d80c30fba1a5c0118a53155a039c05c8a79016e267c19d850b01aa06240d981b7139a26e4067809d01e20d7c4368a41117e1e741ab40d58046294c073837100f6030c3ee869701721164226817e816f116422981b9016e03542dc40b98fba01ec06180e701724aac1c4810d00a6267a05cc3e9086e01ec3ee80c301ce04343b5802314a60334365819b08b6116405c8aa30ef23fcc1af87b0821b0fac49740b980f61f740618389155a267c19d80b90bda27c205cc61b0046294c073833d01862ab403d87dd019a1b2c34b801b059a193c54d818712c224cc4438a1d0742144405c40e781862ab40118a5300f61f7406686cb0d2e0fb41f48a3106621d2c0738a79021a0d141668fa31546064430d864f0cb62a6c1c4818712c2258c49988a9110e28741d080b9214a06dc4cf82ef013626e20c8c07b01861f741f480872556064211dc3e924910436061807b0fba0fa421b810d13e1039e0618aad00f61f7406686cb010e0fa4073823b158e18ec0c8423b87da0fa47d189f11462008400a8a9b03fa0fbc31981d714ce19043bf40e780f6030c3ee80cd0d96021c1f480e704762a6c1f7843b14cd08ee061807b0fba0334365808707d22b1c3278191a4920e22073c07b01861f7406686cb07d227c40738ac7021b01541c440e795460fa43338190819b20143ff8aac8187021c03d8021002a043406180cd027608ec83d825f14621d5c7b3883b15360fbc0738a6684bf01ec06180cd027608ec3a787ff021a021c01080151ece20ec1648a6301cf134432281fd01cd08ee53c87ff14e9039e3ee845308b61b24043807b01ce2a6c5548a3113e22a8c19681d70d62250c7228935096e22a417840e78fba114c22d86c90ede1ffc3cb8a2d152e27ac54f82db065a075c2de820701ce4684540849f10ae229c17640e7945a0cb416d84ab0ede005400f80c71336027c5ee8d0519fa229c3f080e71165033606687ff10022a32066caa910162a42061c10d1f3a03940618a9b021a0d240438a6707de2efc53c40c381ca04341a487dd00f6116c22983e910020334544813b018629c452f823b03723d8c86991a10c7e28543698a7f152a1ad427883fd1dc908ee07280c314be26647b3865900ae2792066c10d1f3a01ec400810d0692033411d825f177e29ba12fc10d06921f74010801507d204ec83d8a2504be06e47b190d315de46846b6863f2132283c4ef8a6d14e61ad40eb83fd1c65097e09d899315de015c4ef423b94ba04ec52b40cd80f62004086876f010e0fac1f483ef14ba3d9c31f865914c22774103907b14460b6c19681d70476296427491a11fc203344c889c317ba0e7c79e423b83ae0cb404383ef0e9a1e5c24f85cb0b7a1dbc39182db05ba288c1af8a34821b1f74011808700f6294c12f87ff0276293c52280bf81ca030c52580bb87de290a011c08700f60ecc01187dd1006097c0868297018604ec0728a6714f20fbc54d402380462ac403d80bb0a060ecc5568337017e2a6c11d82c305330fa421b424380f608541f683e90406077430c8379060a196c1048717058a0dea11dcaad010e01ec1f583e90c620fbc53c818712c225b4499828f03f2454c4e690b5148208ec2518a8484771db427d80d3117a07fe03d83ed07d2080c30c830504120ff41bd84df0ab246da0fcc2150d561b0c35f837b060a082449541878c621d1c1f487110f0a267c27d8fb5150902fe03d83b30176008c5588503155a) (ReplayFast.packedGroup 6 0x3fa033c9d303b20ff401187fb0c9e196430d81bb071e077403381cf13960814104c337078223344b287810e8a1d1c54d4205832a067c8d0898483bb0e3c3fd8a83150a29fc3a283370f0225844b689331f1e221c1e08a87034a20a453e41bb80461c0c3fd86590c36274c0dd8a83150a28443a28337041a0a443c0838b21d906ee4c180230e061fec32c861b13a6073c7418ffb143628744df8745066e0e440ca87811f320f020d5c98300461c0c384864f0cb60fb41f48fa313a6292c5268a43035606ec0fc81dd141607fe1068e83052107e61f48e550bb239c20eec3fd148e073c4e0806703b332642088c9c839f0fac1f4900083770fa40008e550832395a0d5c65b14860fb41f48fa3149a008c38489d307d6006c22981ab000201b40da83fd2002291a0dac3e9010a3a820d5c64f14960fb41f48fa3149a16f432d8a430cb2294401187030ff6186c4e981ab148e13ec1fe86a912c224cc14786030c0e09dc10183071416137c1498291075a29542af89c08357196c52191a100a6263a0c8c98300461c2432d89d30356064452181b50d1e109403b8c8c8357000471080851c1906460d5898300461c0c38487fb0cb2196c4e9819114ca06d415181b7851a286a0dac3e91c22383c2088e0c832319640b1861b066e1e044b68f8f12d2248c5ef864f0cb60fb41f48fa3089a06441468a09142e2854506833f0b7a17841f78a0f0ed6304c17e41ab9306008c38187090ff6193c32c861b07da0fa47d189d315462ab454d85bd066e1d1c3c0896912da248c7c785e1000206441468a1c83230a8c15f8e1100fa32220c6ca9b14962a645ef8a288047008c0258a5280c7012c0318ab08317116c22683ed020a1d6c0f686a50bd5061e03c8cb68303060450386c51405060634d86890d0e2a6a0bfc0ff1419058e1f687430e9a1d142f98a9881230ccc1c68090827701545314133886e04c68a489dc821f0fa437d843713ca2774342915c821b0fa48648364820b0fb41b341038c3608ac10380551546191453340fb87a20b5a07bc3e900aa03c621b8a6681cf072c2a340e5875e411a06cc46d06a9035613291a681a711b47f840d1825a370a059c0eb0165033e252857280971ecc02540c788d22b72061c4671f2502fe2348d62817b009c90240bb8852385205cc46d088502de235917c816700bc6db40af87c6404a04fc05514cd02761f683e91d79026e1f49148810f014402a899080af190c4f289d503b2273a025c1ef0046021c03d804b00ae292440b8a4f01ca02e4525898f01360fbc522875d1f8a02da04dc023009601ec02b8a49102e293c05c809b08b2113452181030aa2027a02bc04b0046026c510875100f60274527805714864aac26886510c3619144ed8a4b149a0cb40eb82070d0a16f487986e30c09015e011813b148a021c1f78a4b1f1a1d6c4ed91f900ae263a04ec13b148a02fc043404b80f6008c0258a51102629242dc802300f629444098a4901362884198875105b6018c52a804b0ab215a42b78a471382034c0598a330f360274057898f09fe02ec16180bd221629142a585ba817b01ec10a802314a20cc43b6806314aa1ddc043845907d6242c488890f115222f44b591bf1f66090c88f85d5148a036452540bb8046294427f82db066202cc51980d30eda01ec05d8911121e22f44b581dd223e186c31384a88177008c52884ff01a61db403d821500c6295404384df07fa10545268be70d7e07fa059c0d3004629443b6807b042a018c52a83ed07d61eac7c090b518621aac35f837b060a0e6c10488b7061224e448791232216292c3b38a44815f008c0318a5500f629444098a490ad2291c2b789c101a6156404d8a2106621db410a82db013a02d4522910b1162242c488861b0e7e22f425f85fb060902761a880231382294405d89a88137018c0118a550eee012c03d83ed07d60b7c83d8a510e8a204c524809b135202bc7f98f810f2a28cc0598a47017a15642b789c1013a0d5c069818b1182263c486810d2216291205ec02300c62954025907b14a21d1403d88131492026c0878215017a06044e040bd87d60fb4031802314aa02bc7c0804b20f629443a2807b1026292404d89a902b602ee0c6809c81670fac1f68063004629540578f81009641ec528874500f6204c524809b13520fa42b485751e4e270404e818b131d02be011804b20f629443a2807b1026292404d8459089a1dac0bf409b804601ec0318a5507d202bc522809b058607dc52380b30e4e1da41858a4b1382034c21a802314a213cc03d821500c6295430d865b06f20ce43c288b112c2156449981f90fe102ce52882c303ee291c279876d042a0b7c3bb83ed07d63fcc7c0879514660b74955861b0bde196c3208a4b06f20c142de83390e7e42f204dc023015e2914043809b047502be1f580bd0a960af204dc61b0046294403d821500c6295404383ef0a0e292c3b4864f06f2077404d898f01660d041bb82fd13ee072c8298c0f14160a54361919b01ed026e03d82150c9e015c1bc404b804601ec22c844d013607bc0258a49102e293c05c80af0aaa41ec04f40af804607bc04d807b0096292440b8a4f01ca292c04380c312b202bc32b80bb1489030e011809b03de01ec0258a49102e293c05c80c3013d02e60728a4b010e0d3c3998a4507de290c32b8792813f))) (q (q (ReplayFast.packedGroup 6 0x116c009844d0d3e019c10689d3068a042c9038001184a0382085c34508b6004c226869f00ce08344e98453161e3e94070cc3f0036114c03680011fa6398435e8eb4819b07bc1a5845b0026113434f8c3f00ce08344e9801b08a603343ba814b00da1bcc7b740cd88b6004c226869f187e007c0258067041a274c00d883f0eee0ebc0a59068814306343a6804b0ff602845268a5114423cac481813481431d3456780cd1542028451740cd8e9a012c3fd878117be25a451589231e5501f654f8a4f154e2a5c03e8a2c815310cc30e86251531007e0098aa9003e0ae40f78a5280a702046e3401f80a6004c5548067041a274c22d845307d2007c36480a90199007e4e9801315520fa400f80cd94ce125c0c88e66803f0fa41f680670d8e2a8c4e9826d0026114c22d8053161e1aac554844d2556186c32a865d0d3e2a6c5568747003e1fec0668a53105a2a4424c8e7f03ba1f040c08e110662042a066c33720222584499912306062bec0cf8195133e052c4e6401f875e01ec15681f7003d02a61f683e90151007e106801b003e008c1088345037206cc070405380262aa403389d308b611341f683e91e5a2a8c06686b115620ebc7fd80530d3e062c0cdc0010de239820c5caa913a61b9436e80011d69014e03380131552066c229801b13a6019c1f683e91e5a2a8c0098aa9019a1ac455883af1ff601b43bb826d0296267c0298a670caa10d2066c06707da0fa47968aa300262aa44e980cd03162ab431281a11d36195453384971d01068606680131552019c0cdc2b10572281c52981ed015903360098aa900ce08344e980cd057245c4529410b83d628c2066c06707da0fa47968aa300262aa454d861d08b6113434f820d13a639cc7318e9d1d3606042ec926f1c3a29040f58a31082e299c32e8aad019a3fbc55840cd819a0e643ce810b1735062e329818a80cf07bc033407f84f209d464e4067802601fc0f489d300cd064672b84131ced019e0338453003601bc041816580ea3272033c453003601bc03340a98c92185a03fc54905460a945274067815201e46da401380fe019c00983ed07d23e8c4e98a670322059454284fd09f613c44cf8aad0fda29e20b2c3eb003605920c8c06714ce0fb41f48fa31546004c4e983eb003606441fe8a8502cb059486a419194ce0fa477183bb0c4e2bac556416586220c84120416388b20fac22983e909ca13a406f857c816b0fac1f480df09d902c63a88745145d01f630f8bde80cf004c1f4843500ce1f7400989d301620c4c03e40b18026019c05889d3016a058c1f48ea682c70fb41f48fa30fba08740b28a4302c6083411e807d1f9e072c19f8a6517be288a0b1c7dd08b6114c3698a0d054627ea05ac19b0026019c058821d13a6006c22980b502ca290c0b186ab0d6a1c4c506867f041a06440a582a6832326447e7819f066a29943a288d282c7019c05889d3002602d452183930fba012c3fd9119130222a411e807d03960cfc1e140e58352017205ac41f07d249241f484311d4102c64e9801300ce1f741a2807d87da0fa47d1845b08a608f4120820d0da63dac38940678096004c10e83e900ce20e441e882b155e2a4c256843502c629aa033c0b50096004c1f683e91f4608744e980b1031203944138829052601f495580670952294452186272109019e0d28a8b151e019c52e40e5831208741f48a55095a06948428a93106e2abc313843914d502c605a801307d2039421a80b081cb004c1f484350526012c41387fb01c9058e31384950a1a3bc2033c3e90c4e39bc1518a132342019c50840e5802608744e9844d002a0fa4864816514862834532805f05460e3c80a8323041102d600989d30036114c037820d00fe0394058c3e9219229aa03fc013255501f603e819f0342292203ec98f034a265a033c627092a0ff476e401383de113400a805f00461c0c4e9801b08a6004c037856d2005004e00981910356260c01187030ff619644e983eb07d20a8c033807d06560cdc19a8a2f155a286c4ce913b041a0a4c14881d900fe29dc557831d139613b454184f1016101f6009819103560a8c01187030cb2274c0db8013032206ac151898300461c0c4e9807d03fe287203ec9d3130606440d580130546019c01187030e121fec32786590c360fb41f48fa3089a00540b1878112c224cc4bf807d039e076450b8a15142202d42de83fd0fba46d430388410ab2080c11c805d035a14820ecc20d184502d638483e9142e285450f8a1110520ff450981b5092a176476f407d8c36008c3fd89830cb21c240b1878112c225fc4e981910356004c15180670e0601f405a8293105226fc5098391032a3de205ac28d143d01f6009819103560a8c4c180230e06274c1f583e9236a156414689bf0abe284427683112111019e01187030cb60a345064013832206ac4c180230e061c243fd864f0cb2196c30d821d13a6019c0b28a6714ca297c3b88163066e16f43c0896112da3e3c0ec81a5032a06640cf8a5d138626ac4c88829016a07740e7801314ae01f452c8797093e2ea442b41dd9cae176473f41d9866e082415f838b1ff62832033c9d307d2019c72a8e67037710847344067832206ac4c180230e061c243fd86590c360fb41f48fa313a6019c5518aa102c60cdc3c0896d1f1e06ec1468a1683772a8419b80230ff6) (ReplayFast.packedGroup 6 0x27e06380a48137028c12a826104ce36846ef8d151b89021e235866d03863d5446f88d7113e22e4088884880fb397403dc0011945018e23787d90281012e00987a90f4e1fd2011ce171cd634d200fc3f71ed202da009c6f70025006e03a8dc6802b0e8c06b811c8027007c00989d3002a008c00d804b00c627c414f86ad1439006e00a801f00260fa400d861b021a10e486482b3053e290c50688390c9a0e74530401b802601ec00d89e70026005400f864d13a20a8c0f789da8037004c03d8015003e006c08687030026274c0f789db051a0a8c4e8401b88a6006c03689d30026007c00a802300f627c403e8583021a0004381809f010e276c41589f30136028487380a9810a014a050c0851d61026e2ac855b016a2782043c9f10ff60694043809a813f007c00988270cae058c4ee81b507fa278204dc1a513e227bc0e78745066e27843c084f712d6249404285aa810f156405a89e10ab627cc41387f913de275c27b838d220901f63fd83eb07d2278c41b883d105227bc4ed89f30e8a0a8c19b879707261e044e8896112fe46d488c85590d560a348cd84ed13c20004042877107d23a8460d85ff09b2215a03dc3e9086e07bc00a82b300aa290a028c0010139008e00a801f00260fa433f80230ff61c24086843921920acc1548a67148627e441588390d3229ac5328a5f0f2e1d143e291d2804719fc00f80130096008c4f882a9053e281c50e836f0d3219345188a9b15460cb40eb87550c4616f438e85de802b014400f801307d201ec00a804b01e10056009801f00a201f44e9807b07da0fa438486ff0872184c53080151cfa399c2fe8e80802b021c1f483ed0c26298400d8453010601e404d806d013e113400a80e51b79027e1f483ed0c262984311839d14be1d6c054409b994a326c2fe8ca880fb27c40868709009501ee1f490c900aa1c2402589f080a3007c00983e900fa072c028807b13ca4614098407b93a6004c00f8051004227c403e86d507be005400d81f903ba1a0c2ec8475226a020c20d809a80a301f400f86d513a60f7c00a801b00a2008402a807b03f2077434185d908ea44d4041809b9b623f948738e5b105e397203dc9d3016201ec02a8021019a1fec03e81cb003e1b5404d91850df6038431d8a230142298453281d117360754103885d12c216fc33590fc813701541f4843714bd01464e9801f00fa072c04f8a9b089a005400d8453004207742ec913500a2020c036809b133d033603e81cb003e004c025802313e2039c503836f1462075c54d809fa30a027a03ec01300fa012c4f8804b01ed01f600983e9026601f4058c61b13a611341f4802100aa10e405085d10206297a03ec01f13a601ec381829900aa0284000807d1d020a3403f8a0c8143113400a801b08a6395c89a8087010601b404dc0e51b6101f622689d300f24654644407b9cbe39f4000806780f2329202bc0831b71007e00f805713a6116c226862d0043398473f800100f2329a00fc67f0042004c1f48437003e026c53386850d12297c4fc81f301c1015e010801300fa015c4f582b106de273a02bc021002601f415482b706de280a010c013004207bc03e402183de008430d801300ce015c4f789eb13e220444ea833101621e044b68f8f0096274c136818b107e211c4ed8f4905fe03fc49483910332067c4e889d7137a268c4c383a90ade046c39e405780ce0fa402a8057086e299202bc0210c36274c033805500ae03dc05891d112da3e3c19c801303de01ec1f683e9107e0a643328a430d8e05fa048c0011951015e3fd8215055a012c03183a500ae01444cf405783723d12010c44d002a0174066801313a6019c10580a11cbe008400a81fd0efe116c226869f1d3217644f28a9915362a5c728896d1f1e015c0828a4b01220dac51d410580ce004c066820b004200540fe877f06e6015a050c0130141033600980a1089a005402e8013019a274c13683730046062c1ca844d0207465408040cd88b6113435282fa81530fb42f88f6b0bd502861f492ab021a432415b8a62813b021403b8cc480cf260c033407d80fa27ac1598a4e80fb0adc15c89da80cf116c22680670d3e041422d844d0d3e19443ba801313a6007c04d89dd056e09b41ca40678026274c1f486fb00ce10e4864810d0c6a01f453140678df6004c4e983e900ce10dc00f809b021e01f652f8a23056e075c3428e1a80cf004c4f88aa914622a6c15b832d0eaa075c17c8102803f04ec4f540139306019c0568067041a274c009834d0471004e04e8311014201f41c080670026007c025883f075e211c10689d30036114c144806d0ade02a2050c44d002a028402f409d80ce08344e9823880fb01f4009809d019903861f683a6819b116c1f6818103e21da486e409d867e019c10689d306e901f604e801f0096019c106801313a6113400a801b00fa0c44186834d067e20fc42390690ade017c054c0a10706050c0a6818280fb019c10689d300fa08e2050c44d002a0dac02e409d80fa02b4033407d889a01f40f6894a80fb004c00f804b0216062c066845b089a1a7c0e58067041a274c229813512fa07ac03e809d069a2424070828880fb012c1f683e9107e1b1c03e80a90141062e3ba8777107d04d61f683e91e5a072c106897d03d60a3400080e11da63ad409a834d00f904d6372819a8217)) (q (ReplayFast.packedGroup 6 0x1cac2f8404b820a012a083d06b11ba3d6443488d71e7212e40178359024a33040838c668047008c42d418ba12a060e8468e48811b11a40464181897210542348e2920d505fe1148e7d044e3842050c4b90141052e0de814b038105ee26284c282ef1fbc4ad40b98256146c05c415982b21e22072c7050506039483c4163993e12cc650415983a63c920a0c5931cb904ee09c904a826b1c3c8704133879e06fa098c66901fd047608091308223123c088411b8e0e213a00ec15300390446294867b0199007611a801c821f0564192410d8a3e1244066400d8386096c3368899001a23ba085c28301c9040e247810302150386239826701c2355a085c48f161e3d3406640138026084a083c01312cd041600985668207004c3d040ff8026436a078c013210d0336009845e8157004c05540b78b4237fa05ac26b22d900de2598fc9006d028671483f0813f00c4043c25b010d007627181770039026e25c853c813314642c3853e806f11941224019846e344200bc0190136005c03c808518e6412403c8c7500560214639804108ea106c1f18c7d006e31c413180f0806f01e40428c73209619b478e8143013e314200bc03704c602840e5809b003200dc00b80990cfe106c2f380e1087204044a2825b1b9e17645b240a1806e412401b82630032026c23a8037002e0264336897102b63f74007846707c6179c070805b024e028478e8143014a146c00588f911ae21fc7248cef1eba338a050c5e701c2106c23a84671b4e2f846e58df901621f943838dff0b4a37ca04cc04108ea106c1f180991b5e00a40668dd2813319b423a841b07c6228c2388dfd1ba6412c78e8143013e33ca01bc0190cfe02140008db0803302dc03c80850136010420d83e3003231cc6418c811ed621bc6388025006631d41138c5108c641b42ea88df11ae2384446820100b2070c424809903c5006604280192092153c6df4019806e0a1405b809b08ea106c05a82831fba003c022886f1bf6028400c8e071b5a089c0e1802917ca01041f18dd1020210e47db906d011a2dc45aa88d704923dcc11f8e53077e0d34471884923d62b645ba8b8d224a026426d40199fba003c4378be5008a00644b88283092611d420d85e71146098405884511ba21b54383802b1c16167c24d88fd11f6236447183f5240617242fb81fb0da60ec410b40b5816e021404d804108360f8c6df80f71b7a015c23984651b62089c014906d11be235c470888d040201642ea81c311d6078c42482550132017c0198ce0806f00dc82480b7010a026c6e080f71b7a1b7c31c8db0806f026c01b80171c1203fc6fe81c3016900de0428dbf01ee00dc6d840b78026040c0148079010a026c020841b07c602dc6398c8304ce11cc4378061006631d40938c5108c60414642905911da17243d983f50386235c46e88491eb2023c052814512ce31f41268c7e820b01e40428c73209201e40428c7310de00cc628847304ce01840938c75174e00a420d85e718fa433c25c8c870d42041463f85190b0e02fa082c41b08ea01e40428c7318ea21bc0198c5118fa41ac46b88e3224a134c0088527034502de0818029010a026c20d85e7021602dc13180e0816f179c5e98dbf016e04146d840b7802619cc2398f530dfa124c49380b706b6182484187cf0f3e2afa082c01308e63d4c28b8057020a424c13781068217040c04d810b002e38240e180b5209237f205ac01704ce374c231886f006633cc2398061024e003c04d80b50972237482d8f59011e029490890551c05042e0428dbf010a36c42a7803788c611cc0428dc1005211d420d83e300ae04148498dbb0a32041c12a81c30cde3c54813882f11ca00da083c05f00c200cc093882519c104168ff800f0066431c90892a2820701e40818c711ed6320a081c0850bce03dc00b80ff01c209841338dac81ff36bc7b58e0881ef36fc7b58d9c81e331d412d8087070e039e0a180a481cb1de422b40e19fba003c249870505d6017c2288b0e81af098c8a840cd84b6021c052826302860e1a05ac47304ce026c20d80171ba6017c835803319e502c6130828309261f6a050c46508ce37ea04dc0b51bba02c404d80a11b4201e463b8fdd001e25144378dde816f004c339849308de27643e340b580f231dc058809b0bce2f6429940b18136378400b807918ed028601a8dc5084a2f642f380a11bba026c1308f6b1bbe3d7437488db11fe01e44518c7708e2005c6ec8de1050e25c47ee82851bb605f40bd80192146085c92d40a197b2179c04d826100f231dc00b82eb1bc1026e0428db2802f028c04d866f002e377436f80a11b423dac6e28fd11bbd028605180171bba10c404d81c3044e3714231808c802f028c6e2809b014600ac212801704c2099c6d08d151bbd005e2318017014602846ef83c90ac617246d088a3046a112c805806e81433dac437870b1b42003c16981c300de08747a785c90769026e05184791b8a109433780a0802f026c051866f00ca197c141922b04fe09f41388dc507c200ac21280a1016236847b588a31bbe11c436d83c9002e376441785c91bba08946ed83151bc63a5c083895c81633714212909b1a2a226c6ef88db08e621bc030803302b248b2050c3e10162368412d8ddf08e6412460988e9028602846ec40b187c2412c45184711bb24a540a180a199ca) (ReplayFast.packedGroup 6 0x14e0d7860080a3395c0008c9d1cee10a409080391c223d5446b848508d60f8473c851921890016042805100a60214002805102423ae2028c0850002014409241a38bb2075a00fc66b003d01460008051000a04860aa80fc80a301dc6644005800a3fac0028050819300e47124005810a001205fc48b2571001600280bf0072014a05fc121000a3abc0e48e21017e014c110802904ba11b428c80091aee19b40e181a31d42123483a895f009215b4138815b2076226c44e888b10f6077c72482e71a2e00cc0a480c91d6e083c801848313d22fa2064c60b019210320d1c66d08da36a47564121800a44e205fc23d02020742002c0010346000409281c90a3200040e78005199200ac33682591eae330c0908cbb197a39b421484b30b0a237c46b80bf031e227c80781270f66331c13483d323220e142288351201a25da090c66d08d636a465e4005839e00d40e4846b00020f8424285190cda096485f827311762184813889f000a25bc034835102b605848388139136604820e7c001039e3234110825d038612844a941cf8392146424281cf0341076601885d90966075e93b83f683ab104c24041cf8bb200c423583e1039d07467598e210dd607420e9c66d043d072e7a084ea8307060c35740c9894e072c06441d18ba62d6a0e7c66d054222ea0e5cf77018103f62d8815107a61f4c30781c1108e0d3c07e41c98392073c0e580791945073e04281c88397019403e41c99cf63ac40008077198106ee0a090648367050c030409b8256026c43590728363049c47441a984ea06a20c0c48d00921b842c984830fbe240447d86b7129e23d42fb901b081a111c0c041af882206ea0d4c66f17fa254435d409b88d2026a0bbc48f02ed00de2108036802b06bc00a419f88c6067a0a0c3170281069629381e4833f10ac3f240038852000a0ccc6db0a99031e1f080c6831b096c129415788ce1f8a0a0c321215d044600b8dd6820b39642c68e5c8097012c08281111d1a37a200dcf6b0035012e02583c71be104462cb85891bcd04162d485a10b2637da081d0930b2a4a4a070c233243a055c82740b7828232aa050c08d1cbd012e74780b68037028400d804b01c232ec89980a10036012c727810281c3006c02580a1184e0384571925f1ccd040e03a8dd68097153c23990190916028433981030dfa182c55f89091da209bc3389059035215c402585e50332149c20384cb036230b432884f88207028408181051c2202845719268820b0284081810515c60492082cae302e201240e4826f020611cc80c848b014219cc0c68111020a1a8c2b6806f00da041c360831101be2bd2088c17104de11cc80c81110a4e067a0c6c67f04da30cc2808c390856245a081c2950a1e0694081800f23fd02862a780a081ef02140c64067810a019a050c1b90ce209bc33f8bb308e640640508199035102860e581b30efe10c4050867f15c603da050c4732032145c1378ed10cfe2ecc727906111da069408185c90f66003c2bc81270141072e571867f176603840d980f7810a020c07b41bd810a01e464440a1814201e464740a188ca020c6cf80a119bd06e60418ae3002d067e33e819f0c2211743eb8740820711cc339848f019a09bc38088ed0fae040c308903d227d06ce33f8bb3036609bc0cc84730ce6123c06685170ce23b44042808300f22b8c4748127046606f40708cab1b7236c40dc8ce0837b31f46438c7518a206e62cf81b4833311cc339848f019a149c37e8b0f033106ce57181b311d2050c8ff800f04de2b8c33884730ce6122c80c81a50352041435186a70daa1f2429784a5081a17dc3609075226a44f484241a9891619cc37e860b19e906962399019091619c413786730e0241844768cf50fae182c30885f0833f0124245907512be1b04920409988ca02620cac5c111be22342ea8d0c831b01e464d418189a61582083c24f00d9017e234805e811b108c2108e8880bf3c4448c809a80373dac571801b0302041c239854f031a02041fc90c902fe384473e8e791cae00a40e1846900820234828825511c2017c100803300b203a4684408d9c2239f473c808d1cad06366d18deb1bce36d455a8dc6820f041c14284930ce60a5438082831fba143c587807121a201141d8832704ca0f2c16a418195c606e2083cae30372041c092c1a5035a3272083c6730e020654571847304ce23b43d9867300c2049c00d83f910de432401981b9024a32fc63c8c59020e32b2092c1a9024a01d46f58dc70302067c0c641b987f206ca0dbc281078a0b520dac4b9005e02fa0c2c08f0386214200dc3f9036a06cc0c286730dfa489c437803308e60a5428780e1036a006c63c8cad18b232fc20b8106836b393c0c2c01b07f22b8c47491ff1da209bc2a781270286003c0c281b38106005a0c2c6fd0ce611cc35185c90366342473c8d691cae146c0c241b3835a124c036815b010202946738de70212371a0d6c08118f106ae0428c54803701e437e867315c6069414a922704ca143c2398ed111d241844768125024e050c2f285e3020606a490a8185003506a603a8de6834b01dc03a8db4834741f473c41a180ee38420cfc517091e03320ccc1111f5641620cac26f234906462e78352830b12e437e910320b21ecc2e48184831b049403a81810a3237a2092c07519cd04169058fdb0a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x393c66540a180f20b8c01c8c8e801b13246f980bb19d5002e006800b1cb611c40cd801b1cc2119c0c08493014239740e88477010636c40a78fe5001241148c8800f1ace0954706806f0a3a09c43368945038649f472f9027113a227c0e483e31242240405b8e551fae126a050c181001a002c72d8dab0141066e006800b1cb6066c01a8fe50141066e0c0800d0016396c0f78e55037239840cd808308ce005c6d58e5d039a39620f7c00d1c1a0604731800b1cb60124246808320ea257c6d8827102de053c6d5904504aa2b8c730847908e207e20c0d135001b002c006904903de3f74041800f2162372a064c9451901003600581f10302003482481b91d8900368248ec71d4a485c05180c9014600246bc804108360f8c36d84670052003447e849b0b063c7468d808f206605341e7851d21ca3b020c0c1f10a1e002c824818083f31b6c93e88e7112e17dc49e840d0aba033c3d9846083030604762808315c6372a0d2c1a50d41060676386db08ce41d41388ebb085e020c6e591671782075c1ea8ec12172060447e8ec91132409493e8e2483e3002c82481ef80f232c20f6c08300f231f20ebc43d1782102c8ad8311061e41fa0e9cbcd1ca502be190928880a71f542a8400b801611940eb81ed015e006c0298e551cc20f8c23a8083002e00246b3851b03a6483c138866d11f2228401c927d1c19074e00d8e611cba07440e940af83da075c005846500a6395473183e308ea020c00b80091ace146c0dc819b1cc219ac0578199043e23944a485831cba488c907817309a609c4941857a83af002c0f681ef001639642cc842f03ae006c73081ed1cba074414388fb11ea146423b848d0092257c8c1815b087a048c3058cb483df459c05041d7801607b40508e59091a0124287800922ce41d42b68d6701a2341c01981d683db002c89a41d7a3361234024817105160c3c10c81d683d3459c246804902e241d44af856d02de47ec053830f03af1034253801283a31b54376800480a31b5402841a988f606a20ddc27105a1001e335827904b6070c81380071e6d04263d6810883670dfc1a081c0830f100c351412388ee161c55c40e398de006c636406b9906006c642400b830e143c0d981230012393c85882630072053478e800f004a0184225806d02b6439c03583cf08f2119433781d11afa038c6128d1f1d960b640dd812d0b0e08dc0058ecf11f610c491241d18cde01bc138847908ca1b6c0f481d70386096c93e889b113e225c4458901127a1a4c3d985372472126c17381d083d319bc037827121ce11e423281ed0a3607bc0e1825b03d107be67c80d11c4507b66ac8d7b0386096c28c81e9934a409a091c1231e3a01e40f68c6483af35640968cf883a301540ef41238272423c09d83cf2162098c008806102d6113c04a812306a22d4c03c8bad1916070c4a2825b1966449c118889705b224f43878789197106ce0c381b30106029478e8ce301a237220d9c1d1010637441338473036507460eb866b08f211942988263258e050c030904b00b6112c007806f04e207440418dcd0386096c2c38519204e16d44fe41d18106367a0c3c50f03a2061c28781d100362d4c0f781e90a1e074403c81f083ef123c0b6852b1fc607ca0f8c1f103ee319478e81ed83da315a0fbcbad03e704e438283cf04c6018416c81b7089e176a0f8c945196507be28781d103ad07a628781d103d2075a0f6c0d1195d07a60e880790072322a0ebc08300f231d20e8c1d703a2079652d90e683a300240e881e503d207b40f7801b12e235f4765815b0a36161c2008ebe83df393c76941ed9d56006c86f41e983ca00240f481eb94b63f720f4ceab1d9a35fc1f180411eca3c7469041e580120fe4845907512be35fc138815b1c9e437c93e889d10f63c747248d2083a307440ebc08303ad078e8459075045a19f42e38f5f03f5075e6e9908b002d0746232800903a20f8c23a841b00722fbc7168d59003641e486b851b1c561dfc713866d0dd243d20e8c0391c5a422c70f41cf84e2046a0c9d169236641d2084c7af0199022e018808a80bf023c017851b0256017c78881090326086a0e4c7fb0e060012016c2230ba600b481d91f31e2506be23a8b78835311e465441a3881e3ffa0b4c7df03510596222818e81fb03f40b48eec8243176473241178cd6031a021c0431d163862082c031034503f607e84b509723ab207ecd250966345a06dc5870a3210440da40c3a01e235a002c0050042014400280c3000a014406d80f7810601e463940db82ca36d2061c0011cae02860418db0811b251464440518392001465580510186023405081211cb5028602880c3011a00040508079006603f4650408d88ee14642c380db1cb210bc89a800920ea257c6b3827102b60344683814907ae00e4706808d24fa227444f89211202159414387dd07b21bc206dc51908ce11dc1f0800100f2327c7c18e6c81870144233843700a6030c06d8e591caa396c08281cd09ae16c43788b87226a3d0481740db88ce000405080f700f200cc64f8c550b1a135c56b40c380a6119c23b85190186396472a8f0707c619d2061c00101ee01e40208117193d02867f290c2811b023423b858701b6028472f80c31c19028628c846708ee0f843f584b30141036e70980c31d11028633680da811b0234050842d1cb1) (ReplayFast.packedGroup 6 0x1094287806b0106003400e80170012021c04c80231e3a02dc0f585870186366c6c180a119b9030e2128e051c9e34f205bc009016e006c4b88d3902b6064205bce4f1e41008e0418017001200ac212846308f23c7405b900f11ae0fcc0dc8022816f04cc33780c7022d0286847812701b502660418017001200ac212846307c202843368f1d016e11dc2c38519043e067c86288d7122a0fd48358f550d0a0264093904b0efe039468240b79e3a19b400480a1084a07ac46a8d99018e34ea050c42507c211e433586db05c6087c78e80391a02031c6b040878106007400b800d010e02840f580f08143020c006801d002e021c004802b08c60f8401c8f1d0142393c6c940a18cde020c00b80c308f2147447c81b91dce392c69b80410309021e05080b7007211dc004842503d600ac1f08ee91b2a39340208086816f07ac78d40a1814202dc01c82e30db6032205bc2e30072391a050c6db084a118c6b78d7104aa158c7238e31039a390a00ec083001a1094845895f003a028405b80e31c12380c239826710de161c28c80610066049c0da8cf281c7109400680a12116257c05b815b0056118c78e80e3201e235c1f340e39c0233b423982671ffe039c03040b782b6118c1f092311bf637dc6fe847304ce21bc33780610066049c675905701cd028683a827121160034015842508c60f8405080b71c0619b494084770a32087c6d790c52096235c48a812707ea1a1404c40b7805610941f084790cd61b6c01b821f1be90286845800d1bee37f436d8f1d19d608bc6f9401d92be056c24680490ada05c48458083001a1094004816f17820f5400e80e3016e3c7405089ed1b3502de0718bc107aa257c0b7815b20ea09f424680490ada05c4845802b084a118c1f0866f023e403c10f86b911ae1b5448f83f307ea048c2e484d3081a3c74011847304ce02dc0c3411f92be00240ad8f1d023d06467ff8d96823f047c099ce4f1b2d047e7ff81179c9e34e2071d08b01c603c67278f1e81c700ac1f08463211600e49188bc10652257c004815b20ea09c421280e30cde030c7278c4d1b26392c69b851d2152070c047844911f2235c428887b07e60fd401f803d02321d4c25881908187393c78c40a184ce02dc0eb401d801241d4138908b010600342128463003a030c78e8039250202840998d6481870074004907504e200ac21284790cd61b6c01b8f1d00724a04061401da0ea09c48458425003a4a0401c8e4c803b2f041ea800920ea09f4138848d009215b40b884250db6007401c92811c8e032667f822f1c85007621283e101e635bc6b8814904aa07042b185831c8e357c28e8198801b003484590d7002d003600681e5002d003674b8491084a05c4024916712be12f4908856d02b6003400e80f11c12198406440f1884a02947ff851b08c60f8423c8f1d19e2099c7b5866f19be0f2c45c80b711ae1704677401d801a1244024856d02e212f48b38e9708c637ec6fe82671ed6369c1e580b70cfa37e42fb86df127500368b380492422257c0ad8425001a007478e80c8803b10948b38049242202944af815b1ffe146c83a82710056118c1f084790cd61b6c01b88351f2217642fb867d19d200746d2400da0ea09c40248171097a459c21292811b4e00d413081e31e3a03e4748800c81c700245748d6f1e32364c725825507c903260528fff19e502de38591ee81434a04682406b80161094231850f01421aac00d808300f202dc665806b0192334408f8c5d097203c466785871c0a038c09d8c9302020602078c6ab21620f3c00890232402038a064c07901061aac035801b176a10940648ccf0b0e3c7462e8e0503e6038a064c07901061aac035801b084a118c0fb80e31e3a04cc62e40b780f2020c05b80f1022e0324638904b1e3a050c62880a501a231ea08bc0f1016e01e401c801b1e3a1094649810104c6053408b84b9030310f42648b8281e302dc03c808308c60f84078818118fe11dc28c90c511ae343a0c0c0b71e3a00e43828079084a118c131814d079e018408b81bf05aa112c228906b04e22c3c46f81f3113e49f463040f18e0a02dc03c8083084a3c740c08c51002e12e430584c918f603e42cc80ed15ca2b7c37685bb01e21fa463883d91145060601c81f700f23c74212846304c605341e78117037e0e1c63040b780f2020c2128c7d029a412c05b411f9ade35c412a8195192903c664381cf2501030e67e80c71ab900761f080a50a36431446b801c816f323c13182568143002c21280a1010601e405b8c851c9e334c131814d00720e1c64b40b780f2020c21280b71e3a03c462880c318fd03c603c80b71e3a393c01c842501e204e408f8ccf18ba030e061906a823f109436d8263022e41ac46d88ff050e0e1c6484117870e314a078c47901e2333c635811718b503c62c380f118ba381463640f188f219ac36d8287030223f48968c4e816f11e403c8083084a118c78e80b708e6099c03081271c9e314400b90cf097241ac2448c8711ba1c347ac80f10cd2031c07340b7810601e478e8479005602dc64186db006e31ea05bc425016e00e408f40b788c631748678cd502660f6c2d780b718d9047e0cd813902da14ac08f80112161066e21284790cd61b6c0c0802b006e31a20c0c51b018e20d42ec8c52816f04e487140a1801607b403c8ccd0142)) (q (ReplayFast.packedGroup 6 0x682163c07704150946032818900a2001c23483e102b2094414084ef1cd90946032818900a211a41f081590cd605341318251116a244a128cc05070e063a003c007030701dc13a40078482001c0b6c0390321001e78e8065031201442368159047e1464119818303f605348588263002201842278e93000d05665718077058e01940c4805102b200848ae83cf21623c74008827d2402408c0f8415980ca062402882c708d20f84243866b007639b446b88b90a3605640198137216207320acc14d0312014473688e10402237443488df113e15fc01584290cd605640b687a324020d4400890b100fe246c1284159829a07340fc904b04c60f3c07682c100b20874113815905b2081c38781d0858f01dc13a814d00ca06240288531090e42c41208f1d002219ac23682330992480425a81fb0a361abc0968865135a22e2162c531048204040c880e104763c742e98233096a0602161c5d30052089c0ed42c182ae1abc0f64007890e001a0d9c3cd03650af623582bc857f006c0e4409b8a36026a0a0c30f0281060e0b08182857b0f84243866b23460fda154d14d1efa02ca0d6d05d024903f60d680c2810b08746854051810a0144072820320ee3c7412e822300720ae4076802700761aac0b180a108d610a415885d911be23842bf889f0402016410e82a901fa094a15ccae304bd0aa61ed870f21c20b5c12a82710551014602882b3a092049200fc6dd003d01461598050856f09b4214827485670acc078842904690ace159842920920ad603b826c8567412405bc0b704e903f636c827a80a305540288ae308e2053c8c880f7208a095411a8131004e03443358c0b0bb21ecc42e86d11f961b54824800480a32b8c0a784711fca41148c8802504aa01dc07e90490042061c13a866b03ba21743688050856311ac7ef40fda08a0954238814f23223f2c3d990490042061c13a866b1815002e00580fc824b002c09241a1801606820bfc00b02fd06b600581ac83bb002c0ee407f801601fa156c00b24250aa6005923c854f002c5d042a580163c2a151c00b17950a860058c42853f002c6c2429d801637ba14cc00b1a550a5e0058c468527002c617429180162ec2044c00b01110a3e0058f088513002c71e428780163b7a140c00b1e0509fe0058dec84fb002c696427780163bca13ac00b1cad09ce0058e8084db002c73b426b801639e2132c00b1805097e0058efc84bb002c776425780163bea129c00b1e01093e0058ef8849b002c6f4424980163bba122c00b1835090e0058c1e8483002c75a423f80163ac211dc00b1d6508e60058dc6846b002c65642338016345a117c00b1d5908b60058c1c8457002c6104229801634a2112c00b1a5d088e0058d26843f002c698421b8016339a10cc00b1a1108560058d248427002c75b421180163bd2107c00b1e0908360058efe8417002c73d4209801636d2103c00b1b1508160058df08407002c6f341ff801637920fec00b1ded07ee0058d7683f3002c66d41f38016319a0f8c00b1b1907be0058d8e83db002c6ad41eb80162f220f1c00b1b11075e0058d8683a3002c6c841cf801636020e6c00b1ad106fe0058e7c837b002c77841b9801637aa0dac00b1dc106c60058eda835f002c69141ab801638ba0d4c00b1db1067e0058ed68337002c7334199801630a20cac00b1c6906460058e20831f002c71c4187801638420c2c00b1c8105960058da282c7002c71b4157801633ea09ac00b1c7d04ce0058bf48263002c62c41238016331a08fc00b18f1045e0058cc08207002c66140f780163232078c00b197903960058cbe81c7002c5d740db801632ea068c00b198903260058cc88187002c64e40858016030c0aa907d1dda3bec6f38e7915d235c46b78eaf1dfa38dc12a84270109030e00580c3052a41f4092800b052a1aac7f2843d006a08f40bf80b7248a0a3403f8b248187030c0058de715c6002c7578eed1df6109c07e8efd0ba2031e0c080390201030e00580c3209236d2061c54f208a09547f280252092002c73e8e571cee39fc2138c3c816f002c89b40a180163aba04cc00b1d7102460058ea0811b098c6b540879f063c4202fc4b900bd02160188c3c8107223c13d407d80660524291407b8c16122c2038b0709cd01e64ba80bf0879019e12c8b62801702140054017893a139a006c2310269002e005800d002e01f400b815500ce01e4006800b15c60004010807b035607441178c9e80cf005c006800b00ce01f607b854f0001019e00b847100f2003400584251b56053c74a90451f96464425582550f6606f48ba88df0afe2b8c010855d181604c40484057891e13843058678806f10343208408802f00340058425006e020c07b8057002e00044af847302b6019c05281792182040c6dd8ce10a3201ae0d881b480cf3ffc8664037806e003400580791fb2328201bc00d0016109423183e1006e01e4571806b004201f40e88514806f00340058ae30042000403c802b08c60f840b18c9f22ea166446b8037010e32ac8038c630a36034462a8067035e4312043d17511b623fc2cc802b084a055c3dc816480cf01e401584250066052409b8f6d00b6318c28d818f0f7209a4655808d0fd20f640334037800202440d486db006d01ae23d847700f90036824800c80471c2c32482d8803b1474862400d8016) (ReplayFast.packedGroup 6 0x2b8c000805b04ea00240a68039099208cc0c881fb01da12d4110812d15663b5457c405b800209d400082130012000402d8039048211b40c881fb0122146c1f1847f17d1016e019893f03d101560788055209201d202ac0750422097402a819500b607fc051819f2096257c117815b00564a540a1821500160ab40c5829e80ef057426a84c9001603e41568ab280b7015401c819480ab01d4108807704ee096c02d80a3033e41d4138927d1136236c1178f5500aa342a02dc25d00120a7c0a682631e3a08bc10a84c90016016a03bc25d08e621bc133803300c208bc10a8ae303fe028c0cf895f02b6050c17a829e80eb01d4000822e80eb09b4571808103fd019609581f8802701dc003826d1e3a004a02bc01b0481004e00d80310042004c02b401588d600541f940138026001c0de80e100ee1744136807503fe412403240138026016600382b48027016414a82e50026001c02181f7053e01ec0cf8087081e01e2043ca5b11e501ee01c8295082e41ac46f809f00f30f3c8114059800e412412e40138026015e00382148027004c0038248802701dc021803b00ae004c02c85d10856019600580c6802709ac00981be80b3121423583e104ae146402c8207011e04b40b09057207e045202cc46b07c204ec3f5808680af0b94021803b000e09741368059036e015c14f405984ba0a4c207914900f601340dc85b317a207f43dc805880af05847ff4043800e01d40ff403b80ee001c824826c8063001c1174021800e09da00ac9190a85004e336846907c2174478888df11ae15fc2a08f5b0415001e00380cd1c9e0052003c013000e084c00a8013000e0a940098007180e3c7401080cd0026001c10682251cda237443486af03de04e409d83250269008682480158026001c03b82728027006c009803104be033403280151e3a094200ac2411cda2374434827d01da1abc04e81f1004204ec0db80148063004c8248250802b0a24120915d02020a3c21e82270baa2b640e98b54802701dc00a8033019a42c40098137040a143c01d827504ca0adc0e6807908d600ac2598093216e146c46b88dd11c63d6407d8cab0b5e1fa41e987031802010c3e6819b00ae182c2bb4015840a004c0668077029a00ec2648079006206441198275096a098c0c081b7002a07ea018c03b0852024c03c8e6d11ba21a446f888d0afe11b404a809f05821abc2ec80310431027e0e680e703d90256236814d200e06740db8cab06a2061c3dc81dd0319024e0c0843d038d01e60a6826b0142058c1318429070d00ee0a6847120923f2c01d8275056e061c3d986690279016e0968b02807711c407f4025891e1c0c3f4894d01822eda00ac12d04b62c0a002c6d50dde0012009c1e1004a060c00981e1004a0afc00a401383c2009403280b700260784012842923320f8401d80770342082c0e68485013d0056163802b085201dc00a40598992002c5cf401383c200940c181e1004a016415f85b3019a019404a8093027e05ac3fa8012802b09ac65584b300f1004e049816b006604e45dc8f6d00b63f1c2258451002a059c0fa81c101ea03cc009860c812b00ac214800b00ee082c1358cab00f31ee40cb405983c2009403280b703c2009406681390a4a02548cc8471208a3f94008800f21d60db4230807900ee068410581d50335009638282792092033401d8065029a42c413183cf1e3a00e401282d505b209c410e8059047e06440fd82a7090a19b412d8b0c80b310a400590b711c2080402c80ed070e055a13cc0cd036f04e414a850f0e0a098c1e781b705b20184225844f08a20254587823083c310f407081e1040a071a0f0c1e1019a060601c8180840b00e4066418182023c740c082c501410606070800b0fd606020f0c0e1087a03340a78471209246440e3c101047a05fc5aa87eb0476174c0c841b98e562bc209ec25b181503ee3dc8ff681cf1764446857f08d64a0412d8ab704f609c410e86d50d01033603a8007053a01d400d827f0cda04f40668203047210a40158e6d11be2234073816500ee096c60585d925023c4c10487b904e2087438280fb0409039e032812500ea03348258f1d0472080c73688dd10d2086c35780e6827b01d400d827f037204f410481c7047104f603a80cd087a3c7405dc2390992086c07c80ba806300c4940825b04f6078413886d5043a3a7a066c07500ee412410440638a4a03340bd806281831b3c7d84015827a024c1b78361018200548ee41c7884e071a127c5910b3a093a016c259005901a62e9825b1a19001e03b807500d2001c10442538b4e167412940cb84464534050406b896a08ca034c07500d1000e0768003158901a60348473000e01ac451816480d701940288007047211a4259806908e6099c2988661047203e4264821b01da2b1481b800280d3001c16480750cd600ec003848700ca014411c846d07c239b446b885f1172145c28d80a500d63bac0ad827900d101ae11c8e6d11c2080446f857f085200ac29880f90992086c07680bb00b210f410e806b01960592035c15900d60812164c07504fd05662ec8f2480d71c3c046400785960b240038159030610a416380770a321614574806b04310b2e7278006859306240328050800f00e4003425180ee0082003c0650312014400384b302b2094416385190592027401042c9857a))) (q (q (ReplayFast.packedGroup 6 0xe00180b680a300ec03f86ab0066035c02d403b8d5600ec021c53100b500ee0408050805f01e4158401182e20662001c0230006027402a8043005e11ac0a2803b21764124008807f21d604141b684ab028d01560118003013a030405d802f0a9e022c154809e8087153c045402f835a02b2001c003005e008c02182250176006c0008fdd001e050c02e4043805e00c601184b9025e14c407484c901f2050c559402f8046000c00a802f0176021c04f402f805e089400d80011fba003c48e402f802a00bc8398d03091a01244328f391c92056c0398c0700360a0c000402fa292340a00ac531006203040fc81ef03d60a8c01784b9003607c40008043039e105c1ac801503c601540e840438182006c84580008047008c06482388047008c78e82328047025c7f38022807711c487d402381a202a413a8263209201ac11c80d1046602a413a9049014204bc055823f0b161464066815b0186098c0748243048a036c0a181fb0086427404784bb095e21f443c8f3910ce222448a80bd034e0cac1d9802304b611b4069819105da14fc04c895d114e1a343db803b0476215c38381c50bf2084a011c23901a208cc05482752092028409780ab047e162c07480cd02b6427479c8889034e0ecc43b891f04c6030c02b8241042611cc43780a300ce0bdc00780910132134c246840d22b603540a080230805036e82588e90322096c12040ab815603460548f1d04e902ae1198239010209d406180e90156422c065d04900b502ae0618239010209d4066817d01a212440a080cb045608b404880a304260a0c17581770156432421c835d15862b241238ad0819b030c4b8895f019903460618179255225c4066c0910146084a065c2390102098c13a40ab81f208e405580c9810209d2055c0c3092208ac1168141015602440518213050601c4851834b068e0b3a055c0c309220504115822d009219f484592a9097a15b430a85c706820d1c39a80ab23f901ae11c823301d2028411780f900d62b12006c6ef0dc6015c10940058cfe0012003c0070019031e00382908187001c11a40c1800e07ca05dc007026102e60038122816f001c08f40b5800e045a059c007020502b600380f6813f001c078409d800e039204ac00701c5023600380da8117001c0684089800e032203fc007018501ee24186e302d101de23681d880cf1f7c241859702bd000e00385310d56000a032c1ef0146073a02dc00700050166003801b00050156142849105061c1c08d908b1a9a01c46ba85c505ae428c11b8616808708fc119887503f500ee00383d104c60b541418002806301940eb81290445002e23585d924aa0fda003c00b000e00ec12e40219116236c045401388da146c85680b88017010c5718021000e01540ca803100b23c7402d80130a62001c124800b0a320af202dc04300b242c40088f1d006201540098531000e48040ca800b053e146c15e40558072010a00fc5d91e21004e00380130421000e00f800d01ca015411a8f1d0262000c06882631cda10a446e88690d5e07cc0a18387209603da001c4c90262039411a84b308d2098c727811f01f204bc075800300f601dc07b401f801a039402a823500b604c426480fd011207cc25980c3024604e473688df113e0234068801f01ee09a403f828d00cd02368488bfd01ed022673680799efa1aba02dc055001a039411a84b30186048c76880d1003e4a5407b400d80aa016c006820d00f206a41f180a30082002401c81d702c600a40e18f1d0446023c42488d71c9e032c12f407980f245a49548203014216d412780ef1e3a03e4264800b15bd01e64af815b03ae3c7411180790406312c0504079a0ea09c401c80a102c610a494082b8806f0a940518286801b015402d8f1d001a00dc0c482ad01f21324035843722922b5201bc05500b63c740068093052a132403584372292022443188d1079e42c45be800f05fe439c3fd859b0b662e02006c00d03123c7407c82ad0b3a0124246856d02e20a5428784c900d6025403c807b0b6a1c3c74b8231011900364af815b1e3a003407c821b096a03b401b92a9099216d4126858515bd00de10d80a50176068c11c400d92be056c024848d0ada05c404e800921ce05bc264806b013e02b44af815b0012027c0b782950a1e2f0402490e7091a15b40b881270302098c006922f0b6600dc0d984e70e6e064a056c2950a1e0604131814d001a163c2d98b0a813f09040f8915d1ffe09f204ec86f00661324035809d086e452457180f901760ab456a409d90de00cc03584c90022099c23982950a1e05c404e81890b3a0ab407c809500f601e40d285b4813b21bc239826700c2049c0198f6b15c603e410d8165047211a40014095899201ac56f4093853a028c0884075849a083c5ea81b080b7016c03a8203010209aa03cc2530b762b7a03ac05b00aa01e4000827500aa016c03a4065825e019203ac079010201d203cc07904123b4407c821901d604bc25a84c904ea2acc0438143039901e603c8ed100d613242ce80f9055a2b7c03d85bb0fa21c2405a8ae5012609bc5624093855e0aac14d8ad3157602b45654087825e02cc435900480f7038421e8ad480f33b4410d829d047211cc73688df11ba227c43486af014a2fdc5fe816480eb000411c406b801601aa02dc05b15c60004050405b80aa) (ReplayFast.packedGroup 6 0x14b400f80110066052402380dd20c601f2022c04900b500d601980448043007c0108081022100960aa80590002008c05080290476015c01c846d0dea00940c8401f806a00e400f804980663f9200fc3f9009610e4864801f009201340c8823b15d2047402b404d95d20002025c00b07f2016c83784370056012c00d85b3179e0004117823f09ae01345c340578002090201ac023000f01540004003800e00d400140118022000a002c0070009013e0868002809b072c001404b800e0afa024c00702fd011e71d8002808b24fc001403b8ada000a000c003000e0002018c00723f6000a004c009000500be03780028057124c0014029800e09d2010c0070335007e003823c803b05bc0014015891a000a009c0490005001e02a80070daa004c00e801f2092008478e80230006176423583e10052013433681c304b609ec00a885d127a250444b888b20763c4c138804f20ea21240e7808f035d0086026816503da058c78e8157004601ac04d877f0b461c3c0c2401fa0923c7400f825e803b000c82490b1001e3f7402d4015805240aa009c055000e000c36a804d20ba412c093803900460f840158f1d003a004c0d4803104be088c0eb80410e0a25c4336808f04ae056c7ae8fd111ae3ce4424824b0225004e0018039003a3c74011804d003e004c0e780a501460052009c0031146112c2288021003a3c74011905d0076004c049805d013600ba009c00307c21c1c4b8804b02b60314114821b035e087c23e866d0025008600187790eee008414186d28077000c451844b00ce3a5c78e80230282098414a850f042e0c9c90682f30b9240247ee809300be00be11280a3035d007e011804d03e209fc13e915d1a05001e02a80070072015400390b10006001c14a850f009a003c0199049079e053413182d505b20184225806d02b600bc15081f104fa090400f825e805f0874138802f03da342c0fd402f843a09c400c813302ae058c0c8801f8296160c0624019a4fa342c44e80a10e6208ca003d049000600648458006803b000c84580648033000c0238019005e0a54287804520ba412c0588031024e008c46a801f0126018c02e801d0136235c48a8f5d1e3a00ec2208298808b000c00c802f052a143c0268057008a007a02bc0470032015c46a8023000601a4031809307c211ac00e88d71eaa105c0da866d16da3c740d7401d88d60f8400e4069800604d405181aa80af000c00c802f052a143c0268044808f000c00c802f052a143c0268281008e01d4022c49312e23f741428057008a0c9c1319242808f000c026908b00ca000c4af848d0092041c06f915b081e41d4138818f2502008a00cc0030032011a032d05d000d018e001804d00c900660018491028200bc14a850f00ce3a5c19382830162006413191e080af0c4484f405188de018a026c00301963f740a18263231d011e82480068087257c001403b843e08a40698222806f41d400140218042000a018c003041a028c0d4402f80060044051810b052d008600880a3052d007e01b80038006002c0174003803e000c05c401f805e0084044801b011600c403f86ef006201fc00f809d029e11c401d8221232202b201dc01f013a053c2389191015a00a4018807f0036022c061846b024100c600f8050804b174c04180688043008401280b2805f007c159809c804b007c04e801b01164124012807e8043006c05a801f013a0724010905d0159008600d808b003e027404a80c70042023402680c3081e043a010c09f1e0e107447288d91eaa030a00fc01f0112010c00d808b00420f4c0a6802f0e0e098c82582d505b2030c0568271010900be010800b003e0224021801b039202cc03f808b004b3d5c0614021804202ec78e81248043030c01280210181009604b8031016d0086021801b005e022a00fc0c3003e02dc00580b50086006c045803b11ba3d6406c84b3013d007e021801b01161ee4236801f0066054c06183e10056009405685d90cda096c0e181db24c21a54027893d128200844244025a52a007e0c480bb003e00c4060401f8b46026c061400d82120d72005c00d012a002c00f8003011602e423680251e3a011c060900703ee04ec04480b3015a1ee4161404780160034061801f011602ec017c02f013d0096006807f004a0224006801f011619b40058259206a250446d80c3007739b404f4025801a01fc00180b9003e022c01d844f08a200940618f57016500ee006807f0016007c045814d232202b404f80770185002e006809d001a147c2d685530956411412a8471029e15543d9801f011619b48cc80ad0016030a006d167001a016c02b8fd5008e00342488e97204200ea02bc00d0a8a016a023c1e50922003402d851f02ea00340b98491008e0a2c907400da1ce0034227800f03cd00364a3801b1b56435c000809900ae09d4050800d08da1ee49078271257624f444b927d02d900b6336802c80d710ac681406782fa48d201dc7f302fa00ea02ec0750b16024a02ac54f00b100ee1d78070806b0124053840c803f000c00d80b88007000c01d807e8007007c0458e4f003e022c1338473205a007c04584730005007e355805b003e02b401a8fe503590146824809c803f014405d80c30bb211ac01d807f0052412404e801f11be098c2bf888d113e056413d8f1324fa022436a821d0375)) (q (ReplayFast.packedGroup 3 0x74016927d000608ec44d889d112e11c40a8888b10f624f4452800d1e26077c08c82bb0b9a175c17382e907660e0c3d987d32576026421f807b109a084c01e803f0036005c1a9400f83860044011800903f6023c005823f004e001c1f1804108fa21347b2889b01422ff493e8fe5042609c4007802b005d006602b8259000d000e0018018800b0014003401b802602fa008c0030465001e00380288007000c00f801115d2000404840118042000e01a80250086008c000803308de006c00a801f002201440188003015e033c027856b09c205ec0298676806700940118059000100960248025008a002c00980bf094e) (ReplayFast.packedGroup 1 0x550032000402b802300720044011800903f6023c005823f0a3a00140138243000e06440e18221001e02440098015006e010c01d827102b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28038 : (runProg 6 (evenMask 217) (s28038,get4 s28038 0) p28038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h70 h85 h94 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s28038 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3267,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4348,Z935,Z935⟩,⟨Z1787,(R Z6463 u104 104),Z1787,Z1787⟩,⟨Z2613,Z7480,Z2613,Z2613⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3452,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1183,Z4636,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z7078,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2755,(R Z7665 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3694,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u27 Z1364 27),Z5087,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2234,Z7210,Z2234,Z2234⟩,⟨Z2889,(R Z7807 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z772,Z3882,Z772,Z772⟩,⟨(R u94 Z1548 94),Z5754,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2434,(R Z7362 u104 104),Z2434,Z2434⟩,Z3074⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3283,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z1001 4),Z4428,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1829,(R (R Z6540 u98 98) u104 104),Z1829,Z1829⟩,⟨Z2650,(R (R Z7523 u98 98) u104 104),Z2650,Z2650⟩⟩,⟨⟨Z478,Z3525,Z478,Z478⟩,⟨Z1208,Z4700,Z1208,Z1208⟩,⟨Z2086,Z7112,Z2086,Z2086⟩,⟨Z2801,(R (R Z7733 u98 98) u104 104),Z2801,Z2801⟩⟩,⟨⟨(R Z668 u69 69),Z3754,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),Z5325,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R Z7255 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2924 57),Z7846,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4120,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1584 91),Z5820,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2450,Z7402,Z2450,Z2450⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3313,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1040 u68 68),Z4508,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1875 37),(R Z6619 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2679,(R Z7545 u104 104),Z2679,Z2679⟩⟩,⟨⟨Z506,Z3593,Z506,Z506⟩,⟨Z1231,Z4951,Z1231,Z1231⟩,⟨Z2142,(R Z7147 u104 104),Z2142,Z2142⟩,⟨Z2839,(R Z7754 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z704,Z3813,Z704,Z704⟩,⟨(R u91 Z1423 91),Z5360,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2354,Z7295,Z2354,Z2354⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z829 u72 72),Z4212,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1631,Z6224,Z1631,Z1631⟩,⟨Z2511,Z7432,Z2511,Z2511⟩,(R Z3182 u30 30)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3384,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u70 Z1133 70),Z4572,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1905,Z7054,Z1905,Z1905⟩,⟨Z2696,(R Z7649 u98 98),Z2696,Z2696⟩⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5023,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,Z7190,Z2207,Z2207⟩,⟨Z2867,(R Z7774 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,⟨(R u94 Z1528 94),Z5417,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2403,Z7315,Z2403,Z2403⟩,(R u121 Z2977 121)⟩,⟨⟨Z906,Z4284,Z906,Z906⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6328,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2565,Z7459,Z2565,Z2565⟩,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4372,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z6470,Z1813,Z1813⟩,⟨Z2621,Z7486,Z2621,Z2621⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3469,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨(R Z1195 u85 85),Z4652,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1995 101),Z7083,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2768,(R Z7669 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z624,Z3716,Z624,Z624⟩,⟨(R u27 Z1377 27),Z5156,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2238,(R Z7230 u104 104),Z2238,Z2238⟩,⟨Z2896,(R Z7812 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,⟨(R u94 Z1552 94),Z5767,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2438,(R Z7372 u104 104),Z2438,Z2438⟩,Z3096⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3298,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1008 4),Z4448,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u4 Z1833 4),(R Z6572 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2656,(R Z7527 u98 98),Z2656,Z2656⟩⟩,⟨⟨Z485,Z3564,Z485,Z485⟩,⟨(R u8 Z1213 8),Z4716,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2112,Z7116,Z2112,Z2112⟩,⟨Z2805,(R Z7738 u98 98),Z2805,Z2805⟩⟩,⟨⟨Z672,Z3773,Z672,Z672⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z7267 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,⟨(R u91 Z1591 91),Z6121,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2455,Z7406,Z2455,Z2455⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1046 21),Z4528,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z6626 u104 104),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2683,Z7553,Z2683,Z2683⟩⟩,⟨⟨Z510,Z3614,Z510,Z510⟩,⟨Z1240,Z4969,Z1240,Z1240⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7151 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2853,(R Z7758 u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u70 Z708 70),Z3820,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1427 91),Z5364,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,(R Z7300 u108 108),Z2367,Z2367⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z866 65),Z4240,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1642,(R Z6262 u104 104),Z1642,Z1642⟩,⟨Z2541,(R (R Z7446 u98 98) u108 108),Z2541,Z2541⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3417,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u94 (R u70 Z1138 70) 94),Z4587,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R u37 Z1910 37),(R Z7061 u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2700,(R Z7653 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z576 4),Z3647,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1321,Z5028,Z1321,Z1321⟩,⟨(R Z2220 u108 108),(R Z7195 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2871,Z7785,Z2871,Z2871⟩⟩,⟨⟨Z752,Z3862,Z752,Z752⟩,⟨(R u94 Z1533 94),Z5472,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2414,(R Z7335 u104 104),Z2414,Z2414⟩,(R u121 Z2981 121)⟩,⟨⟨Z918,Z4299,Z918,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6346,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2582,(R Z7463 u104 104),Z2582,Z2582⟩,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3275,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),Z4392,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,Z6478,Z1819,Z1819⟩,⟨Z2632,(R Z7504 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z424 1),Z3508,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1199,Z4668,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z7090,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2776,Z7675,Z2776,Z2776⟩⟩,⟨⟨Z637,Z3724,Z637,Z637⟩,⟨(R u91 Z1381 91),Z5276,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z7235,Z2242,Z2242⟩,⟨(R Z2906 u104 104),(R Z7818 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z783,Z4084,Z783,Z783⟩,⟨(R u27 Z1559 27),Z5782,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2442,(R Z7376 u104 104),Z2442,Z2442⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3302,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1022,Z4464,Z1022,Z1022⟩,⟨(R u4 Z1837 4),(R Z6605 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z7533,Z2661,Z2661⟩⟩,⟨⟨Z496,Z3570,Z496,Z496⟩,⟨(R u8 Z1217 8),Z4732,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2126,(R Z7131 u98 98),Z2126,Z2126⟩,⟨Z2811,(R (R Z7743 u98 98) u104 104),Z2811,Z2811⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z3783,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u27 Z1398 27),Z5340,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R Z7271 u104 104),Z2329,Z2329⟩,(R u121 Z2937 121)⟩,⟨⟨Z810,Z4164,Z810,Z810⟩,⟨(R u91 Z1598 91),(R Z6140 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2477,(R Z7424 u98 98),Z2477,Z2477⟩,Z3155⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3327,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4544,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z7038,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2687,Z7561,Z2687,Z2687⟩⟩,⟨⟨(R u27 Z522 27),Z3618,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1249,Z4992,Z1249,Z1249⟩,⟨(R (R Z2169 u98 98) u108 108),Z7167,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2857,(R Z7765 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u94 Z713 94),Z3825,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1447,Z5372,Z1447,Z1447⟩,⟨Z2376,Z7304,Z2376,Z2376⟩,(R u57 Z2953 57)⟩,⟨⟨Z894,Z4260,Z894,Z894⟩,⟨(R u94 Z1647 94),Z6302,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2553,(R Z7450 u98 98),Z2553,Z2553⟩,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3434,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1148,Z4600,Z1148,Z1148⟩,⟨(R u101 (R u70 Z1940 70) 101),Z7068,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7657,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z588,Z3663,Z588,Z588⟩,⟨Z1331,Z5063,Z1331,Z1331⟩,⟨Z2225,Z7199,Z2225,Z2225⟩,⟨Z2875,(R (R Z7799 u104 104) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z758,Z3868,Z758,Z758⟩,⟨(R u94 Z1538 94),Z5545,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2420,Z7340,Z2420,Z2420⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z924,Z4308,Z924,Z924⟩,⟨Z1733,Z6366,Z1733,Z1733⟩,⟨(R Z2591 u98 98),(R Z7467 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3279,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4408,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1823,(R Z6534 u98 98),Z1823,Z1823⟩,⟨Z2646,Z7508,Z2646,Z2646⟩⟩,⟨⟨Z462,Z3519,Z462,Z462⟩,⟨Z1203,Z4684,Z1203,Z1203⟩,⟨(R u8 Z2031 8),(R Z7108 u98 98),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2792,Z7682,Z2792,Z2792⟩⟩,⟨⟨(R Z644 u5 5),Z3746,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1385 91),Z5316,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),(R (R Z7250 u98 98) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2911 u104 104),Z7834,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u8 Z791 8),Z4100,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1566 27),Z5789,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2446,Z7390,Z2446,Z2446⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z88,Z3308,Z88,Z88⟩,⟨(R Z1036 u68 68),Z4488,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z6614 u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2670,(R Z7541 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z500,Z3577,Z500,Z500⟩,⟨(R u8 Z1221 8),Z4942,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2135,(R Z7136 u98 98),Z2135,Z2135⟩,⟨Z2829,(R (R Z7747 u98 98) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u70 Z699 70),Z3789,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1403 27),Z5350,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z7284,Z2348,Z2348⟩,(R u121 Z2941 121)⟩,⟨⟨Z822,Z4184,Z822,Z822⟩,⟨(R Z1627 u30 30),Z6176,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7428,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3172⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3351,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u21 Z1099 21),Z4560,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),(R Z7045 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2691,(R (R Z7645 u98 98) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u91 Z546 91),Z3633,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1253 u72 72),Z5015,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2181,Z7176,Z2181,Z2181⟩,⟨Z2861,(R Z7770 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z3833,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u94 Z1476 94),Z5400,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2382,(R Z7310 u98 98),Z2382,Z2382⟩,(R u121 Z2973 121)⟩,⟨⟨Z901,Z4271,Z901,Z901⟩,⟨Z1651,Z6316,Z1651,Z1651⟩,⟨Z2560,Z7455,Z2560,Z2560⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z3445,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u21 Z1164 21),Z4616,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1961 37),(R Z7074 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),(R Z7661 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3670,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u94 Z1350 94),Z5079,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2230,(R Z7205 u98 98),Z2230,Z2230⟩,⟨Z2884,(R Z7803 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z765,Z3876,Z765,Z765⟩,⟨(R u94 Z1544 94),Z5668,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2430,(R Z7356 u98 98),Z2430,Z2430⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z931,Z4332,Z931,Z931⟩,⟨Z1765,(R Z6454 u98 98),Z1765,Z1765⟩,⟨Z2595,Z7475,Z2595,Z2595⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3268,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z4356,Z936,Z936⟩,⟨Z1788,(R Z6464 u104 104),Z1788,Z1788⟩,⟨Z2615,Z7481,Z2615,Z2615⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3456,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1184,Z4640,Z1184,Z1184⟩,⟨(R u37 Z1972 37),Z7079,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,(R Z7666 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z618,Z3703,Z618,Z618⟩,⟨(R u27 Z1371 27),Z5093,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2235,Z7211,Z2235,Z2235⟩,⟨Z2890,(R Z7809 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z773,Z3885,Z773,Z773⟩,⟨(R u94 Z1549 94),Z5755,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2435,Z7368,Z2435,Z2435⟩,Z3075⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3284,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1002,Z4432,Z1002,Z1002⟩,⟨Z1830,(R Z6558 u98 98),Z1830,Z1830⟩,⟨Z2651,(R (R Z7524 u98 98) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z480,Z3540,Z480,Z480⟩,⟨(R u8 Z1209 8),Z4704,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2093 121),Z7113,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2802,(R (R Z7734 u98 98) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R Z669 u69 69),Z3756,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),Z5326,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R Z7257 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,⟨(R u91 Z1585 91),Z5829,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2451,(R Z7403 u104 104),Z2451,Z2451⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3314,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1041 u68 68),Z4516,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1876 37),(R Z6620 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2680,(R Z7546 u108 108),Z2680,Z2680⟩⟩,⟨⟨Z507,Z3595,Z507,Z507⟩,⟨Z1232,Z4956,Z1232,Z1232⟩,⟨Z2150,(R Z7148 u104 104),Z2150,Z2150⟩,⟨Z2841,(R Z7755 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z3816,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u91 Z1424 91),Z5361,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2355,(R Z7297 u98 98),Z2355,Z2355⟩,Z2946⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4216,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1632 u30 30),Z6234,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u121 Z2516 121),Z7433,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3184 u30 30)⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3397,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u94 (R u70 Z1135 70) 94),Z4576,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨(R u37 Z1906 37),Z7056,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2697,(R Z7650 u98 98),Z2697,Z2697⟩⟩,⟨⟨Z565,Z3642,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5024,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2211,(R Z7192 u98 98),Z2211,Z2211⟩,⟨Z2868,(R Z7778 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z747,Z3859,Z747,Z747⟩,⟨(R u94 Z1529 94),Z5422,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2404,Z7316,Z2404,Z2404⟩,(R u121 Z2978 121)⟩,⟨⟨Z907,Z4288,Z907,Z907⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6338,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2568,Z7460,Z2568,Z2568⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3272,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4380,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,Z6472,Z1814,Z1814⟩,⟨Z2626,Z7487,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3491,Z406,Z406⟩,⟨(R Z1196 u85 85),Z4656,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1996 101),(R Z7085 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2770,(R Z7670 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z628,Z3718,Z628,Z628⟩,⟨(R u91 Z1378 91),Z5158,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,(R Z7231 u108 108),Z2239,Z2239⟩,⟨Z2898,(R Z7815 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z778,Z4068,Z778,Z778⟩,⟨Z1553,Z5773,Z1553,Z1553⟩,⟨Z2439,(R Z7373 u104 104),Z2439,Z2439⟩,(R Z3099 u108 108)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3299,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1011,Z4452,Z1011,Z1011⟩,⟨(R u4 Z1834 4),Z6590,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2657,(R Z7528 u98 98),Z2657,Z2657⟩⟩,⟨⟨Z486,Z3566,Z486,Z486⟩,⟨Z1214,Z4720,Z1214,Z1214⟩,⟨Z2117,Z7117,Z2117,Z2117⟩,⟨Z2806,(R Z7739 u98 98),Z2806,Z2806⟩⟩,⟨⟨Z675,Z3776,Z675,Z675⟩,⟨(R u27 Z1395 27),Z5337,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z7268 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,⟨(R u91 Z1592 91),Z6122,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2460,Z7407,Z2460,Z2460⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3319,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1047 21),Z4532,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1889 101),Z6662,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2684,Z7554,Z2684,Z2684⟩⟩,⟨⟨Z511,Z3615,Z511,Z511⟩,⟨Z1242,Z4970,Z1242,Z1242⟩,⟨(R Z2166 u108 108),Z7160,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2854,(R Z7760 u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u94 Z709 94),Z3822,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1428 91),Z5366,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,Z7301,Z2368,Z2368⟩,(R u57 Z2950 57)⟩,⟨⟨Z883,Z4244,Z883,Z883⟩,⟨(R u94 Z1643 94),(R Z6264 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2542,(R Z7447 u98 98),Z2542,Z2542⟩,Z3195⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3420,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u94 Z1139 94),Z4588,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1911 37),Z7063,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u37 Z2703 37),Z7654,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z578,Z3649,Z578,Z578⟩,⟨Z1327,Z5029,Z1327,Z1327⟩,⟨(R Z2221 u108 108),Z7196,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2872,Z7789,Z2872,Z2872⟩⟩,⟨⟨Z753,Z3863,Z753,Z753⟩,⟨(R u94 Z1534 94),Z5494,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2415,(R Z7336 u108 108),Z2415,Z2415⟩,(R u121 Z2982 121)⟩,⟨⟨Z920,Z4300,Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6348,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2588 u98 98),(R Z7464 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3276,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z4396,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1820,Z6482,Z1820,Z1820⟩,⟨Z2641,(R Z7505 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z437 65),Z3509,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1200 u85 85),Z4672,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),Z7091,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2777,Z7676,Z2777,Z2777⟩⟩,⟨⟨(R Z639 u5 5),Z3726,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1382 91),Z5313,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2243,Z7236,Z2243,Z2243⟩,⟨(R Z2908 u104 104),(R Z7820 u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z784,Z4088,Z784,Z784⟩,⟨(R u27 Z1560 27),Z5785,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2443,Z7385,Z2443,Z2443⟩,(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1026,Z4472,Z1026,Z1026⟩,⟨(R u4 Z1838 4),(R Z6606 u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,Z7537,Z2662,Z2662⟩⟩,⟨⟨Z497,Z3572,Z497,Z497⟩,⟨(R u8 Z1218 8),Z4912,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2128,(R Z7133 u98 98),Z2128,Z2128⟩,⟨Z2813,(R (R Z7744 u98 98) u104 104),Z2813,Z2813⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z3784,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u27 Z1399 27),Z5341,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2332,(R Z7272 u108 108),Z2332,Z2332⟩,(R u121 Z2938 121)⟩,⟨⟨Z813,Z4168,Z813,Z813⟩,⟨Z1606,Z6158,Z1606,Z1606⟩,⟨(R (R Z2482 u104 104) u108 108),Z7425,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3158⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3337,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4548,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z7039,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2688,Z7562,Z2688,Z2688⟩⟩,⟨⟨(R u27 Z531 27),Z3619,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1250 u72 72),Z5003,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2170,Z7170,Z2170,Z2170⟩,⟨Z2858,(R Z7766 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z3828,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u21 Z1461 21),Z5373,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2377,Z7305,Z2377,Z2377⟩,(R u57 Z2954 57)⟩,⟨⟨Z896,Z4263,Z896,Z896⟩,⟨(R u94 Z1648 94),Z6304,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2554,(R Z7451 u98 98),Z2554,Z2554⟩,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3437,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1151 21),Z4604,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z7070,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R u101 Z2729 101),Z7658,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z592,Z3665,Z592,Z592⟩,⟨(R u94 Z1344 94),Z5075,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2226,Z7200,Z2226,Z2226⟩,⟨Z2877,(R (R Z7800 u104 104) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z759,Z3873,Z759,Z759⟩,⟨(R u94 Z1540 94),Z5550,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2421,Z7341,Z2421,Z2421⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z927,Z4312,Z927,Z927⟩,⟨Z1734,(R Z6370 u104 104),Z1734,Z1734⟩,⟨(R Z2592 u98 98),(R Z7468 u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3280,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4412,Z985,Z985⟩,⟨(R u4 Z1825 4),(R (R Z6537 u98 98) u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z7509,Z2647,Z2647⟩⟩,⟨⟨Z471,Z3521,Z471,Z471⟩,⟨Z1205,Z4688,Z1205,Z1205⟩,⟨Z2032,Z7109,Z2032,Z2032⟩,⟨Z2794,Z7683,Z2794,Z2794⟩⟩,⟨⟨Z647,Z3749,Z647,Z647⟩,⟨(R u91 Z1387 91),Z5320,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),(R Z7251 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2915 57),Z7835,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4108,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1570 27),Z5793,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2447,Z7395,Z2447,Z2447⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3309,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1037,Z4492,Z1037,Z1037⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6616 u104 104),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2674,(R Z7542 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z501,Z3578,Z501,Z501⟩,⟨Z1223,Z4943,Z1223,Z1223⟩,⟨Z2136,(R Z7137 u104 104),Z2136,Z2136⟩,⟨Z2830,(R (R Z7748 u98 98) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u94 Z700 94),Z3799,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1404 27),Z5351,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2350,Z7285,Z2350,Z2350⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z824 u72 72),Z4188,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1628 u30 30),(R Z6202 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7429,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3175⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3353,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u21 Z1102 21),Z4563,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1899 101),Z7048,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2692,(R Z7646 u98 98),Z2692,Z2692⟩⟩,⟨⟨(R u91 Z548 91),Z3635,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5020,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2193,(R Z7180 u104 104),Z2193,Z2193⟩,⟨Z2862,(R Z7771 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z724,Z3835,Z724,Z724⟩,⟨(R u94 Z1483 94),Z5404,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2388,(R Z7312 u104 104),Z2388,Z2388⟩,(R u121 Z2974 121)⟩,⟨⟨Z902,Z4272,Z902,Z902⟩,⟨Z1652,(R Z6318 u104 104),Z1652,Z1652⟩,⟨Z2561,Z7456,Z2561,Z2561⟩,Z3205⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3446,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1173,Z4620,Z1173,Z1173⟩,⟨(R u37 Z1962 37),(R Z7075 u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2740 101),(R Z7662 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z614 u108 108),Z3689,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1351 94),Z5081,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2231,(R Z7207 u104 104),Z2231,Z2231⟩,⟨Z2885,(R Z7804 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z768,Z3879,Z768,Z768⟩,⟨(R u94 Z1545 94),Z5671,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2431,(R Z7357 u98 98),Z2431,Z2431⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z932,Z4336,Z932,Z932⟩,⟨Z1771,Z6458,Z1771,Z1771⟩,⟨Z2598,Z7476,Z2598,Z2598⟩,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3269,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4360,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1808,(R Z6466 u108 108),Z1808,Z1808⟩,⟨Z2616,Z7482,Z2616,Z2616⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3463,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1193,Z4644,Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z7080,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2764,(R Z7667 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z621,Z3704,Z621,Z621⟩,⟨(R u27 Z1372 27),Z5096,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2236,Z7213,Z2236,Z2236⟩,⟨Z2892,(R Z7810 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z774,Z4056,Z774,Z774⟩,⟨(R u94 Z1550 94),Z5760,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2436,(R (R Z7370 u104 104) u108 108),Z2436,Z2436⟩,Z3076⟩⟩,⟨⟨⟨Z35,Z3292,Z35,Z35⟩,⟨(R u4 Z1003 4),Z4436,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u4 Z1831 4),(R Z6560 u98 98),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2652,(R Z7525 u98 98),Z2652,Z2652⟩⟩,⟨⟨Z481,Z3545,Z481,Z481⟩,⟨(R u8 Z1211 8),Z4708,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2102 121),Z7114,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2803,(R Z7735 u98 98),Z2803,Z2803⟩⟩,⟨⟨(R Z670 u69 69),Z3762,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),Z5330,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R (R Z7265 u104 104) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u8 Z797 8),Z4131,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1586 91),Z6110,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2452,(R Z7404 u108 108),Z2452,Z2452⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3315,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1043 21),Z4520,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1879 37),(R Z6622 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2681,(R Z7550 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z508,Z3596,Z508,Z508⟩,⟨Z1234,Z4957,Z1234,Z1234⟩,⟨Z2162,(R Z7149 u104 104),Z2162,Z2162⟩,⟨Z2842,(R Z7756 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u70 Z706 70),Z3817,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1425 91),Z5362,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2365,Z7298,Z2365,Z2365⟩,(R u57 Z2947 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4220,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1640,Z6236,Z1640,Z1640⟩,⟨(R u121 Z2525 121),(R Z7444 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3186⟩⟩,⟨⟨⟨Z300,Z3412,Z300,Z300⟩,⟨(R u94 Z1136 94),Z4580,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1907 37),(R Z7058 u98 98),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2698,(R Z7651 u98 98),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z570 4),Z3644,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5025,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z7193,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2869,(R Z7780 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z749,Z3860,Z749,Z749⟩,⟨(R u94 Z1531 94),Z5467,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2406,Z7318,Z2406,Z2406⟩,(R u121 Z2979 121)⟩,⟨⟨Z908,Z4292,Z908,Z908⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6340,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2578,(R (R Z7461 u104 104) u108 108),Z2578,Z2578⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3273,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z967 91),Z4384,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,Z6474,Z1817,Z1817⟩,⟨Z2627,(R Z7502 u98 98),Z2627,Z2627⟩⟩,⟨⟨(R u1 Z408 1),Z3495,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1197 u85 85),Z4660,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1997 101),(R Z7087 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2771,(R Z7671 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z630,Z3719,Z630,Z630⟩,⟨(R u91 Z1379 91),Z5268,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,Z7232,Z2240,Z2240⟩,⟨Z2900,(R Z7816 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u8 Z779 8),Z4076,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1554 27),Z5776,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2440,(R Z7374 u104 104),Z2440,Z2440⟩,Z3100⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3300,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,Z4456,Z1016,Z1016⟩,⟨Z1835,(R (R Z6602 u104 104) u108 108),Z1835,Z1835⟩,⟨Z2658,(R Z7529 u98 98),Z2658,Z2658⟩⟩,⟨⟨Z489,Z3568,Z489,Z489⟩,⟨(R u8 Z1215 8),Z4724,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2118,(R (R Z7129 u98 98) u104 104),Z2118,Z2118⟩,⟨Z2807,(R (R (R Z7741 u98 98) u104 104) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z678,Z3778,Z678,Z678⟩,⟨(R u27 Z1396 27),Z5338,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),(R Z7269 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z807,Z4155,Z807,Z807⟩,⟨(R u91 Z1596 91),(R Z6132 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2465,Z7408,Z2465,Z2465⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4536,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z6663,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2685,Z7555,Z2685,Z2685⟩⟩,⟨⟨Z512,Z3616,Z512,Z512⟩,⟨Z1245,Z4982,Z1245,Z1245⟩,⟨(R (R Z2167 u98 98) u108 108),Z7161,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2855,(R Z7761 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z3823,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u91 Z1429 91),Z5370,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,Z7302,Z2371,Z2371⟩,(R u57 Z2951 57)⟩,⟨⟨Z885,Z4248,Z885,Z885⟩,⟨(R u94 Z1644 94),Z6282,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2548,(R Z7448 u98 98),Z2548,Z2548⟩,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3432,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u70 Z1140 70),Z4592,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u37 Z1913 37),Z7065,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7655,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u4 Z580 4),Z3651,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R Z1329 u30 30),Z5033,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2222,Z7197,Z2222,Z2222⟩,⟨Z2873,(R (R Z7797 u104 104) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z754,Z3864,Z754,Z754⟩,⟨(R u94 Z1535 94),Z5496,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2416,Z7337,Z2416,Z2416⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z922,Z4303,Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6354,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2589,(R Z7465 u104 104),Z2589,Z2589⟩,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3277,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),Z4400,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1821,Z6484,Z1821,Z1821⟩,⟨Z2642,Z7506,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z443 65),Z3512,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨(R u8 Z2029 8),Z7092,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2778,Z7679,Z2778,Z2778⟩⟩,⟨⟨(R Z640 u5 5),Z3742,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1383 91),Z5314,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2245,Z7237,Z2245,Z2245⟩,⟨(R Z2909 u104 104),(R Z7822 u108 108),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u8 Z785 8),Z4092,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1564 27),Z5787,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2444,Z7386,Z2444,Z2444⟩,Z3105⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1028,Z4476,Z1028,Z1028⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6607 u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2663,(R (R Z7539 u104 104) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z498,Z3574,Z498,Z498⟩,⟨Z1219,Z4938,Z1219,Z1219⟩,⟨Z2130,(R Z7134 u98 98),Z2130,Z2130⟩,⟨Z2824,(R (R Z7745 u98 98) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z3786,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u27 Z1400 27),Z5345,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R Z7275 u108 108),Z2341,Z2341⟩,(R u121 Z2939 121)⟩,⟨⟨Z816,Z4176,Z816,Z816⟩,⟨Z1623,Z6160,Z1623,Z1623⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7426 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3160⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3339,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1095,Z4552,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z7041,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2689,(R Z7643 u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z541 91),Z3620,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1251 u72 72),Z5012,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2171,Z7171,Z2171,Z2171⟩,⟨Z2859,(R Z7767 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z715 70),Z3829,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u21 Z1467 21),Z5376,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2379,Z7306,Z2379,Z2379⟩,(R u57 Z2955 57)⟩,⟨⟨Z897,Z4264,Z897,Z897⟩,⟨Z1649,(R Z6310 u98 98),Z1649,Z1649⟩,⟨Z2557,(R Z7452 u98 98),Z2557,Z2557⟩,Z3201⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3441,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u21 Z1152 21),Z4608,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1959 37),(R Z7072 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2732 101),Z7659,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z603,Z3666,Z603,Z603⟩,⟨(R u94 Z1345 94),Z5076,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2227,Z7201,Z2227,Z2227⟩,⟨Z2878,(R (R Z7801 u104 104) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z760,Z3874,Z760,Z760⟩,⟨(R u94 Z1541 94),Z5611,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2427,Z7342,Z2427,Z2427⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z929,Z4320,Z929,Z929⟩,⟨Z1735,(R Z6372 u104 104),Z1735,Z1735⟩,⟨(R Z2593 u98 98),(R Z7469 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3281,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4416,Z989,Z989⟩,⟨(R u4 Z1827 4),(R (R Z6538 u98 98) u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z7510,Z2648,Z2648⟩⟩,⟨⟨Z472,Z3522,Z472,Z472⟩,⟨Z1206,Z4692,Z1206,Z1206⟩,⟨Z2064,(R Z7110 u104 104),Z2064,Z2064⟩,⟨Z2797,Z7685,Z2797,Z2797⟩⟩,⟨⟨(R Z665 u69 69),Z3750,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),Z5321,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z7253 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2917 57),Z7836,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z793,Z4112,Z793,Z793⟩,⟨(R u27 Z1571 27),Z5799,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2448,Z7399,Z2448,Z2448⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3310,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1038 u68 68),Z4500,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z6617 u104 104),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2675,(R Z7543 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z504,Z3579,Z504,Z504⟩,⟨Z1228,Z4947,Z1228,Z1228⟩,⟨Z2137,(R (R Z7145 u104 104) u108 108),Z2137,Z2137⟩,⟨Z2831,(R (R Z7750 u98 98) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u70 Z702 70),Z3810,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u91 Z1421 91),Z5352,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2351,Z7290,Z2351,Z2351⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z827 u72 72),Z4192,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1629 u30 30),(R Z6204 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u57 Z2490 57),Z7430,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3180 u30 30)⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),Z3359,(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,⟨Z1108,Z4564,Z1108,Z1108⟩,⟨(R u101 Z1901 101),Z7050,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,(R Z7647 u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z554 91),Z3637,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5021,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2194,Z7186,Z2194,Z2194⟩,⟨Z2863,(R Z7772 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z725,Z3841,Z725,Z725⟩,⟨(R Z1499 u85 85),Z5415,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,(R Z7313 u108 108),Z2389,Z2389⟩,(R u121 Z2975 121)⟩,⟨⟨Z903,Z4276,Z903,Z903⟩,⟨Z1657,(R Z6320 u104 104),Z1657,Z1657⟩,⟨Z2562,Z7457,Z2562,Z2562⟩,Z3211⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3447,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1180,Z4624,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z7076,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2748 u85 85),(R Z7663 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3690,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1357,Z5085,Z1357,Z1357⟩,⟨Z2232,(R Z7208 u108 108),Z2232,Z2232⟩,⟨Z2886,(R Z7805 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z770,Z3880,Z770,Z770⟩,⟨(R u94 Z1546 94),Z5708,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2432,(R Z7359 u98 98),Z2432,Z2432⟩,Z3052⟩,⟨⟨Z933,Z4343,Z933,Z933⟩,⟨Z1773,(R Z6461 u104 104),Z1773,Z1773⟩,⟨Z2600,Z7477,Z2600,Z2600⟩,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3270,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4364,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,(R Z6468 u108 108),Z1812,Z1812⟩,⟨Z2618,Z7483,Z2618,Z2618⟩⟩,⟨⟨(R u8 Z373 8),Z3465,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1194,Z4648,Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z7081,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2766,(R Z7668 u108 108),Z2766,Z2766⟩⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,⟨(R u27 Z1374 27),Z5153,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2237,(R Z7228 u98 98),Z2237,Z2237⟩,⟨Z2894,(R Z7811 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z775,Z4060,Z775,Z775⟩,⟨(R u94 Z1551 94),Z5761,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2437,(R Z7371 u104 104),Z2437,Z2437⟩,Z3077⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3295,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z1005 4),Z4444,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1832,(R Z6570 u104 104),Z1832,Z1832⟩,⟨Z2655,(R Z7526 u98 98),Z2655,Z2655⟩⟩,⟨⟨Z483,Z3563,Z483,Z483⟩,⟨Z1212,Z4712,Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z7115,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2804,(R Z7737 u98 98),Z2804,Z2804⟩⟩,⟨⟨Z671,Z3763,Z671,Z671⟩,⟨(R u91 Z1393 91),Z5334,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z7266 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z800,Z4132,Z800,Z800⟩,⟨(R u91 Z1590 91),Z6112,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2454,Z7405,Z2454,Z2454⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3316,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1044 21),Z4524,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1885 37),(R Z6624 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2682,Z7552,Z2682,Z2682⟩⟩,⟨⟨Z509,Z3613,Z509,Z509⟩,⟨Z1236,Z4960,Z1236,Z1236⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7150 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2850,(R Z7757 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u94 Z707 94),Z3818,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1426 91),Z5363,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2366,(R Z7299 u104 104),Z2366,Z2366⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z859 65),Z4232,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1641,Z6246,Z1641,Z1641⟩,⟨(R u121 Z2529 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3192⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3415,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u70 Z1137 70),Z4584,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u37 Z1908 37),(R Z7060 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2699,(R Z7652 u104 104),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z574 4),Z3645,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1307,Z5026,Z1307,Z1307⟩,⟨(R Z2219 u108 108),(R Z7194 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2870,Z7784,Z2870,Z2870⟩⟩,⟨⟨Z751,Z3861,Z751,Z751⟩,⟨(R u94 Z1532 94),Z5468,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2411,(R Z7333 u98 98),Z2411,Z2411⟩,(R u121 Z2980 121)⟩,⟨⟨Z911,Z4296,Z911,Z911⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6342,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2580,(R Z7462 u104 104),Z2580,Z2580⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3274,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4388,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1818,Z6476,Z1818,Z1818⟩,⟨Z2630,Z7503,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z411 1),Z3496,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),Z4664,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1998 101),Z7089,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2774,Z7673,Z2774,Z2774⟩⟩,⟨⟨Z634,Z3722,Z634,Z634⟩,⟨(R u91 Z1380 91),Z5273,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2241,Z7233,Z2241,Z2241⟩,⟨Z2903,(R Z7817 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z780,Z4080,Z780,Z780⟩,⟨(R u27 Z1558 27),Z5778,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2441,(R Z7375 u104 104),Z2441,Z2441⟩,(R Z3101 u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3301,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z4460,Z1019,Z1019⟩,⟨(R u4 Z1836 4),(R (R Z6604 u104 104) u108 108),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,(R Z7531 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z495,Z3569,Z495,Z495⟩,⟨Z1216,Z4728,Z1216,Z1216⟩,⟨Z2124,(R (R Z7130 u98 98) u108 108),Z2124,Z2124⟩,⟨Z2808,(R (R Z7742 u98 98) u104 104),Z2808,Z2808⟩⟩,⟨⟨Z684,Z3780,Z684,Z684⟩,⟨(R u27 Z1397 27),Z5339,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,(R Z7270 u104 104),Z2325,Z2325⟩,(R u121 Z2935 121)⟩,⟨⟨Z809,Z4156,Z809,Z809⟩,⟨(R u91 Z1597 91),(R Z6138 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2471,Z7409,Z2471,Z2471⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3326,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4540,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z7037,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2686,Z7557,Z2686,Z2686⟩⟩,⟨⟨(R u27 Z518 27),Z3617,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),Z4988,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2168 u98 98),Z7164,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2856,(R Z7763 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R u70 Z712 70),Z3824,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1430 91),Z5371,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2375,Z7303,Z2375,Z2375⟩,(R u57 Z2952 57)⟩,⟨⟨Z892,Z4256,Z892,Z892⟩,⟨(R u94 Z1646 94),Z6294,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2551,(R Z7449 u98 98),Z2551,Z2551⟩,Z3198⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3433,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u94 (R u70 Z1141 70) 94),Z4596,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨(R u101 Z1939 101),Z7066,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7656,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u4 Z583 4),Z3661,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨(R Z1330 u30 30),Z5039,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2224,Z7198,Z2224,Z2224⟩,⟨Z2874,(R (R Z7798 u104 104) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z755,Z3866,Z755,Z755⟩,⟨(R u94 Z1537 94),Z5529,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2418,Z7338,Z2418,Z2418⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z923,Z4304,Z923,Z923⟩,⟨Z1726,(R Z6364 u98 98),Z1726,Z1726⟩,⟨(R Z2590 u98 98),(R Z7466 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3278,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z4404,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2644,Z7507,Z2644,Z2644⟩⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨Z1202,Z4680,Z1202,Z1202⟩,⟨(R u8 Z2030 8),Z7093,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2790,Z7680,Z2790,Z2790⟩⟩,⟨⟨(R Z643 u5 5),Z3743,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1384 91),Z5315,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,(R (R Z7249 u98 98) u104 104),Z2276,Z2276⟩,⟨(R Z2910 u104 104),(R Z7826 u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z789,Z4096,Z789,Z789⟩,⟨(R u27 Z1565 27),Z5788,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2445,Z7389,Z2445,Z2445⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3307,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1033,Z4480,Z1033,Z1033⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z6608 u104 104),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2665,(R Z7540 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z499,Z3575,Z499,Z499⟩,⟨(R u8 Z1220 8),Z4941,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2132,(R Z7135 u98 98),Z2132,Z2132⟩,⟨Z2827,(R (R Z7746 u98 98) u104 104),Z2827,Z2827⟩⟩,⟨⟨Z698,Z3787,Z698,Z698⟩,⟨(R u27 Z1401 27),Z5349,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,Z7280,Z2345,Z2345⟩,(R u121 Z2940 121)⟩,⟨⟨Z819,Z4180,Z819,Z819⟩,⟨Z1626,Z6174,Z1626,Z1626⟩,⟨(R Z2484 u108 108),(R Z7427 u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3166⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3341,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u21 Z1096 21),Z4556,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1896 101),(R Z7043 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2690,(R (R Z7644 u98 98) u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u91 Z544 91),Z3632,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1252 u72 72),Z5014,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2175,Z7173,Z2175,Z2175⟩,⟨Z2860,(R (R Z7769 u104 104) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u94 Z716 94),Z3830,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1470 u30 30),Z5381,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2380,Z7308,Z2380,Z2380⟩,(R u57 Z2956 57)⟩,⟨⟨Z898,Z4268,Z898,Z898⟩,⟨Z1650,(R Z6312 u98 98),Z1650,Z1650⟩,⟨Z2559,(R Z7453 u104 104),Z2559,Z2559⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z3443,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1155,Z4612,Z1155,Z1155⟩,⟨(R u37 Z1960 37),Z7073,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2734 101),(R (R Z7660 u104 104) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z612 u68 68),Z3668,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1347,Z5077,Z1347,Z1347⟩,⟨Z2229,Z7203,Z2229,Z2229⟩,⟨Z2881,(R (R Z7802 u104 104) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z761,Z3875,Z761,Z761⟩,⟨(R u94 Z1543 94),Z5616,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2429,(R (R Z7354 u98 98) u104 104),Z2429,Z2429⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z930,Z4328,Z930,Z930⟩,⟨Z1737,Z6390,Z1737,Z1737⟩,⟨Z2594,Z7474,Z2594,Z2594⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3282,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z992 4),Z4420,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u4 Z1828 4),(R (R Z6539 u98 98) u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R Z7522 u98 98),Z2649,Z2649⟩⟩,⟨⟨Z475,Z3524,Z475,Z475⟩,⟨(R u8 Z1207 8),Z4696,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u57 Z2067 57),(R Z7111 u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2800,Z7687,Z2800,Z2800⟩⟩,⟨⟨(R Z666 u69 69),Z3752,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),Z5324,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R Z7254 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2918 57),Z7840,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4116,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1572 27),Z5800,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2449,(R Z7401 u98 98),Z2449,Z2449⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3312,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1039 u68 68),Z4504,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1874 37),(R Z6618 u104 104),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2678,(R Z7544 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z505,Z3589,Z505,Z505⟩,⟨Z1229,Z4949,Z1229,Z1229⟩,⟨Z2140,(R Z7146 u104 104),Z2140,Z2140⟩,⟨Z2837,(R (R Z7751 u98 98) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u94 Z703 94),Z3811,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1422 91),Z5356,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2353,Z7293,Z2353,Z2353⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z828 u72 72),Z4200,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1630 u30 30),Z6222,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u57 Z2499 57),Z7431,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3181 u30 30)⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),Z3382,(R (R u70 (R Z296 u69 69) 70) u72 72),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨(R u94 Z1132 94),Z4568,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7053,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2695,(R Z7648 u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z557 91),Z3639,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5022,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2195,Z7188,Z2195,Z2195⟩,⟨Z2865,(R Z7773 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z728,Z3854,Z728,Z728⟩,⟨(R u94 Z1527 94),Z5416,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2401,Z7314,Z2401,Z2401⟩,(R u121 Z2976 121)⟩,⟨⟨Z904,Z4280,Z904,Z904⟩,⟨Z1659,Z6326,Z1659,Z1659⟩,⟨Z2563,Z7458,Z2563,Z2563⟩,Z3219⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3449,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1182,Z4628,Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z7077,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2753,(R Z7664 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3691,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u27 Z1363 27),Z5086,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2233,Z7209,Z2233,Z2233⟩,⟨Z2887,(R Z7806 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z771,Z3881,Z771,Z771⟩,⟨(R u94 Z1547 94),Z5716,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2433,(R Z7360 u98 98),Z2433,Z2433⟩,Z3073⟩,⟨⟨Z934,Z4344,Z934,Z934⟩,⟨Z1775,(R Z6462 u104 104),Z1775,Z1775⟩,⟨Z2606,Z7478,Z2606,Z2606⟩,Z3266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28038 ok28038)
