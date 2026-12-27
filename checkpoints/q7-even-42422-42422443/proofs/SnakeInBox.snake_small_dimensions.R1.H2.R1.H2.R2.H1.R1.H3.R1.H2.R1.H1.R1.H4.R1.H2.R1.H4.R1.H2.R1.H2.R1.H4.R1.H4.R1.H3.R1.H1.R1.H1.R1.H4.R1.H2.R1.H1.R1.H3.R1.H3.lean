import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s25378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 10773348927599102173218) (lf 9298023790048298139676) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7822338331541218279556) (lf 8191048000041778364428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827433) (lf 8781442902787499622436) (lf 827433) (lf 827433))) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906349197) (lf 1153057303420731400) (lf 15906349197) (lf 15906349197)) (node (lf 14966972615) (lf 6936669404126758780942) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 9445804930211334963268) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 1062957276212330564) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 129753110380576) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889361469)) (node (node (lf 52229017165839) (lf 1117019164512288870) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971869) (lf 792708306576998408) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313297) (lf 792718202181648410) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969569))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 7822257249148155150376) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 8191093036038052151308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846282987) (lf 1062939679261327396) (lf 16846282987) (lf 16846282987))) (node (node (lf 147336437276682) (lf 107215269789760) (lf 147336437276682) (lf 147336437276682)) (node (lf 16040452239) (lf 1112518859862933518) (lf 16040452239) (lf 16040452239)) (node (lf 1744981) (lf 9445471634152094990350) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1153042459476590672) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780617) (lf 1116999922052169780) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 135805524607056) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 120958090969136) (lf 1810525) (lf 1810525)) (lf 141304224719037)) (node (node (lf 122608365592719) (lf 1116978479159509020) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 9445624753240890982408) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 8191345245313766752282) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 97318121808009) (lf 9150620987438333214772) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514207752328) (lf 8781532961585907662860) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203773452463) (lf 8117459201921619902512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927837191354318991) (lf 1116999920173121560) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879653521) (lf 17181335680) (lf 11879653521) (lf 11879653521)) (node (lf 12618104422856248672278) (lf 891790796914212878) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1040503)) (node (node (lf 981871590655615122) (lf 1144021520621748288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107355) (lf 639585919246123016) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344076) (lf 130855037943876) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985967)) (node (node (lf 53330676293657) (lf 864790094165835828) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 5903597691702104670220) (lf 106115691323553) (lf 106115691323553)) (node (lf 134706081079461) (lf 8117360113933724549152) (lf 134706081079461) (lf 134706081079461)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941681) (lf 9371981927318366765128) (lf 1941681) (lf 1941681)) (node (lf 14832738501) (lf 8781650055176219508748) (lf 14832738501) (lf 14832738501)) (node (lf 8657936465) (lf 8781541999571487998020) (lf 8657936465) (lf 8657936465))) (node (node (lf 792721505079361672) (lf 1135014318951071772) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9002857885867424759972) (lf 882803945067020336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868617) (lf 9445804900524521013262) (lf 16711868617) (lf 16711868617)) (lf 8523833451)) (node (node (lf 88521223397517) (lf 1135023667417153620) (lf 88521223397517) (lf 88521223397517)) (node (lf 11658900734477227950108) (lf 8191047997842755108872) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123710025195679) (lf 140752253354076) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808577)) (node (node (lf 123708011454617) (lf 1117018061578109028) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 107761535320076) (lf 565315) (lf 565315)) (node (lf 1108016365720846534) (lf 1062937480238071840) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408175)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 10773348927599102173188) (lf 9150611967044938924060) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1630279) (lf 6936696424625011425292) (lf 1630279) (lf 1630279)) (node (lf 991305) (lf 882795692287361060) (lf 991305) (lf 991305))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142328850567662002214) (lf 1112485874379390988) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 7231844330904412749838) (lf 14966972559) (lf 14966972559)) (node (lf 2056419) (lf 1071965570347958342) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 108863664291910) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 107763145932836) (lf 6241869851) (lf 6241869851)) (lf 114852675792889672658288700)) (node (node (lf 88521357615247) (lf 1144050657881211000) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 8781442887394336833544) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976450695200) (lf 8117414153830718210074) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224751809))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 8265042157312772997160) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 7231916387398939181068) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8781641061171104284708) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 123158389719136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450033) (lf 12013928496) (lf 1450033) (lf 1450033)) (node (lf 1531287651155091538) (lf 792711605111881742) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980582645) (lf 1153051255569743952) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1062970465587003443) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 107764756545596) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 8191210140627843104910) (lf 900806796556959774) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 1152996279988125704) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 8781713113267584204826) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227913))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802173604) (lf 8412616123096857378880) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063621130) (lf 8707754992490189996044) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696787118) (lf 999895880608383024) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 97316511015053) (lf 878294296783290396) (lf 97316511015053) (lf 97316511015053)) (node (lf 434227) (lf 792718204798894106) (lf 434227) (lf 434227)) (node (lf 14430134423) (lf 9445624756539425865742) (lf 14430134423) (lf 14430134423)) (lf 2089207)) (node (node (lf 1286173) (lf 1026930679290298440) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 9445372551661757775880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 122059079008326) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358887615)) (node (node (lf 88521357598865) (lf 1116994971833925690) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197728433) (lf 7305550241306580729868) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008066820260004) (lf 8117414157129253093408) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490073))) (node (node (node (lf 9740205143286557491204) (lf 3424627) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1548429) (lf 12013600776) (lf 1548429) (lf 1548429)) (node (lf 14832738445) (lf 9445804899425009385484) (lf 14832738445) (lf 14832738445)) (node (lf 1056817) (lf 1062957271447371844) (lf 1056817) (lf 1056817))) (node (node (lf 10403111059) (lf 900827138461597726) (lf 10403111059) (lf 10403111059)) (node (lf 516153) (lf 135801497845808) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 10335420442) (lf 15101239449) (lf 15101239449)) (lf 16980599019)) (node (node (lf 121506572230797) (lf 1117010368419266646) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 9445453616455050592264) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194702) (lf 130857722298476) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658067577)) (node (node (lf 8265006124671624773784) (lf 9150395792063801491480) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 122055186694156) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 8707854082677108604960) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 15369314469) (lf 8486258965512056012830) (lf 15369314469) (lf 15369314469)) (node (lf 98531217785703672605851654) (lf 8191075021639542636556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196221107966115880) (lf 8781532974780047196196) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7379454317793767399558) (lf 3441023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040468655) (lf 1112510063635562508) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8781370833098833657870) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 9445723866517553774662) (lf 1859763) (lf 1859763))) (node (node (lf 1261038684137005078) (lf 900827139535339566) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 1112518863621029958) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 122056797306916) (lf 16846135515) (lf 16846135515)) (lf 141304224768237)) (node (node (lf 122606352326807) (lf 756690508969213980) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 8117450172732132589576) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 9445615755937240875034) (lf 17248821471) (lf 17248821471)) (lf 1157564759124410560))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 9371846801737359360040) (lf 2751782921) (lf 2751782921)) (node (lf 5436416069) (lf 8191147079233580695564) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 9445795905419894161444) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593105863866925062) (lf 138551552508028) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369129474381430824) (lf 1466448) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14295916741) (lf 8781442890692871716878) (lf 14295916741) (lf 14295916741)) (node (lf 16980549861) (lf 8781713149551467921500) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421711769747) (lf 900827140743299136) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 6493884492663606050824) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 122058407919676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345131196)) (node (node (lf 18144022470681) (lf 864783497096069160) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567457) (lf 9445723832432693313544) (lf 70922862567457) (lf 70922862567457)) (node (lf 7315693637) (lf 7231862355198526914592) (lf 7315693637) (lf 7315693637)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3342687) (lf 10134560903) (lf 10134560903)) (node (lf 828759099802157192) (lf 9298276011418640646208) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1925325) (lf 999876089399083020) (lf 1925325) (lf 1925325)) (node (lf 7449976913) (lf 8781641067768174051376) (lf 7449976913) (lf 7449976913))) (node (node (lf 88520417976457) (lf 878307490923020316) (lf 88520417976457) (lf 88520417976457)) (node (lf 1532083) (lf 1112492472791433248) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 8707854072781503954958) (lf 122609976631495) (lf 122609976631495)) (lf 17249018101)) (node (node (lf 33537051025421) (lf 1144024264971190283) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 120955406614536) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 14764703824) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099733975230)) (node (node (lf 123708011454623) (lf 963880281084444744) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 8707502790911056789516) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820014244) (lf 8191237162221244547104) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277083))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879620749) (lf 1112485874110955528) (lf 11879620749) (lf 11879620749)) (node (lf 6376005711) (lf 96766553096206) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 8707854102468317904964) (lf 958547) (lf 958547))) (node (node (lf 2080579607) (lf 1035935127282958366) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 1112497972765573188) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 130852219371546) (lf 16711950537) (lf 16711950537)) (lf 17114816731)) (node (node (lf 846764701413228684) (lf 1035951072684589152) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100906021021) (lf 738665111048454152) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 720660608143589402) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889394241)) (node (node (lf 1335331) (lf 6420223628153316507676) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 5903651734897633214476) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040425) (lf 9445732852826087604256) (lf 6913040425) (lf 6913040425)) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 8412499016312405999656) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093634) (lf 6936714439023520940044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 8781541981979301953572) (lf 15906726115) (lf 15906726115))) (node (node (lf 221195) (lf 107213659177000) (lf 221195) (lf 221195)) (node (lf 131404458762415) (lf 806241099852414990) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 738668409583337486) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 9445795924111591833670) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929289) (lf 878304193998700596) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543145) (lf 120958292295760) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 103365904662576) (lf 14967070875) (lf 14967070875)) (lf 139105067180221)) (node (node (lf 87421577519247) (lf 954848892573876252) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 9445615746041636225032) (lf 12953575611) (lf 12953575611)) (node (lf 15101304993) (lf 999883785980477466) (lf 15101304993) (lf 15101304993)) (lf 1157563659344150720))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 3288670217) (lf 8412616113201252728878) (lf 3288670217) (lf 3288670217)) (node (lf 13490512069) (lf 8117414146134136815628) (lf 13490512069) (lf 13490512069)) (node (lf 8523735147) (lf 8117450194722365145136) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938927759) (lf 900827138058944536) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783081) (lf 15839158380) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 8191237152325639897102) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 9445804952201567518828) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 1026927930309902400) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 9445363544462503018504) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 121510733455517) (lf 13153992772) (lf 121510733455517) (lf 121510733455517)) (lf 9445872510601273245884)) (node (node (lf 53330676293663) (lf 1035920282936459304) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288176160) (lf 8781713103371979554824) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 130307497681093) (lf 8707601881097975398432) (lf 130307497681093) (lf 130307497681093)) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3391851) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124066) (lf 9371954905720602493000) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794243) (lf 8191345237617185357836) (lf 1794243) (lf 1794243)) (node (lf 7449747505) (lf 8707854098070271393852) (lf 7449747505) (lf 7449747505))) (node (node (lf 720655664502898824) (lf 1008913529384468508) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93091568025198314593337380) (lf 882803944261713956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150809) (lf 8781650056275731136526) (lf 14430150809) (lf 14430150809)) (lf 2056315)) (node (node (lf 51129505521677) (lf 1008922877850550356) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311925) (lf 6493947543058389352456) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 17180917840) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658083965)) (node (node (lf 123705863938193) (lf 1144024266179592264) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 87970325725196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 891800692518862880) (lf 6912794663) (lf 6912794663)) (lf 3178789))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906250893) (lf 999897532694511624) (lf 15906250893) (lf 15906250893)) (node (lf 7449731143) (lf 120955809267726) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 8781650085962545086532) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 878297596123529256) (lf 10671562903) (lf 10671562903)) (node (lf 2023609) (lf 990899676335603763) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 107762877497376) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2072701)) (node (node (lf 990895282853224588) (lf 1035953271707844708) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953559197) (lf 8781388844198808289288) (lf 12953559197) (lf 12953559197)) (node (lf 53332690051105) (lf 7231862351899992031258) (lf 53332690051105) (lf 53332690051105)) (lf 8657838145)) (node (node (lf 1859747) (lf 8412471988117571960860) (lf 1859747) (lf 1859747)) (node (lf 125907840344261) (lf 7231817308207136849932) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016393) (lf 7231916400593078714404) (lf 8121016393) (lf 8121016393)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 8412616103305648078876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 8707556834106585333772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121000009) (lf 7231970443788607258660) (lf 8121000009) (lf 8121000009))) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877964951692) (lf 1112467182681440268) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16040714439) (lf 7231817309306648477710) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 990900775847329862) (lf 2023651) (lf 2023651))) (node (node (lf 10671546503) (lf 963877533915988008) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 1062957272185798724) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 130852622024736) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68726792364093)) (node (node (lf 52228882915343) (lf 1135033563021803622) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091037) (lf 8117360100739585015816) (lf 16980091037) (lf 16980091037)) (node (lf 53332555735073) (lf 8191147086930162090010) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969537))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 8486340035802906968104) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 8707601870102859120652) (lf 1646665) (lf 1646665)) (node (lf 1958123) (lf 1153011673150914596) (lf 1958123) (lf 1958123))) (node (node (lf 1206980094170578948) (lf 109964250185800) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 1153057303823384590) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 6936768483318561112078) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 1062971565098647632) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1135014320561684532) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 130853897093200) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 129754184122416) (lf 53332555817045) (lf 53332555817045)) (lf 141304224653533)) (node (node (lf 7010483411371519295630) (lf 1134992877669023772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 990866690986868744) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8707854079378573721626) (lf 15504023779) (lf 15504023779)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 3195229) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 9371846811632964010042) (lf 101716168319113) (lf 101716168319113)) (node (lf 745551) (lf 9445615748240659480588) (lf 745551) (lf 745551)) (node (lf 1144045712696983758) (lf 8707755012281399296048) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927837191354310790) (lf 1135014318682636312) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12953460881) (lf 17181892736) (lf 12953460881) (lf 12953460881)) (node (lf 12618104419007622332438) (lf 8191246159524894654478) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 974951)) (node (node (lf 981886983952629915) (lf 954873085252239432) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845873339) (lf 8117206978352254140424) (lf 16845873339) (lf 16845873339)) (node (lf 8265136760400524181660) (lf 140750642741316) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985951)) (node (node (lf 10625756967207516225564) (lf 900818891184865332) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744817) (lf 6051171644292049518604) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497435301) (lf 8191147090228696973344) (lf 130307497435301) (lf 130307497435301)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 1548453) (lf 9372081006510169096264) (lf 1548453) (lf 1548453)) (node (lf 15906480325) (lf 9445732841830971326476) (lf 15906480325) (lf 15906480325)) (node (lf 8657936433) (lf 9445624786226239815748) (lf 8657936433) (lf 8657936433))) (node (node (lf 1204243) (lf 1144021518205829148) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925874) (lf 1112496871911751728) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711868569) (lf 87971265249306) (lf 16711868569) (lf 16711868569)) (lf 8523833403)) (node (node (lf 103914654638235) (lf 1144030866671910996) (lf 103914654638235) (lf 103914654638235)) (node (lf 11658900736126696718364) (lf 9445426594857286320136) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202833862815) (lf 129757271130206) (lf 140202833862815) (lf 140202833862815)) (lf 8658083937)) (node (node (lf 123708011454609) (lf 1135032460087623780) (lf 123708011454609) (lf 123708011454609)) (node (lf 581699) (lf 108861046964236) (lf 581699) (lf 581699)) (node (lf 1108016365720846502) (lf 1071944679627030560) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440943)))) (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 9150620974244193681436) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 7231844329804901122060) (lf 56630687899719) (lf 56630687899719)) (node (lf 991273) (lf 8117450188125295378468) (lf 991273) (lf 991273))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91277957943850287122137102) (lf 1112492471449255948) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714383) (lf 8117288046444081840142) (lf 16040714383) (lf 16040714383)) (node (lf 2056403) (lf 1153030364848586822) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 135802974240838) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 108862657576996) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672121417788)) (node (node (lf 105014166282395) (lf 1144052856904466556) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 7231970428395444469768) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 882790194729222170) (lf 15101321437) (lf 15101321437)) (lf 141304224555201))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 8412616109902717845544) (lf 15503581351) (lf 15503581351)) (node (lf 5436416071) (lf 7305703363693911605260) (lf 5436416071) (lf 5436416071)) (node (lf 68726792478821) (lf 8707863092075386617892) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171471) (lf 125357412974692) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 13154803780) (lf 3288719401) (lf 3288719401)) (node (lf 1531287650685304900) (lf 8117360104038119899150) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114405) (lf 1153052355081388112) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 1116999922454822970) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 1062970466325332060) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 108864268189756) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527037)) (node (node (lf 8191210140627843072142) (lf 1116979578671136798) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 8191345235418162102280) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 9445795899922336022554) (lf 1876069) (lf 1876069)) (lf 3326217))) (node (node (node (lf 4764852231) (lf 3211615) (lf 4764852231) (lf 4764852231)) (node (lf 792726454291169416) (lf 9371846814931498893376) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695949) (lf 8781541968785162420236) (lf 1695949) (lf 1695949)) (node (lf 1144045712428351662) (lf 1071953475720052784) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88520417992841) (lf 878297595318222876) (lf 88520417992841) (lf 88520417992841)) (node (lf 483379) (lf 98416626106394) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 990869989521752078) (lf 14967038151) (lf 14967038151)) (lf 2023655)) (node (node (lf 18143888236557) (lf 1035937878545055816) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 87970057289736) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 129755660517446) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140204578824415)) (node (node (lf 106113677910169) (lf 1135009370343440442) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728417) (lf 639588118269378572) (lf 141300197728417) (lf 141300197728417)) (node (lf 1062975421309026468) (lf 8707709967489032486944) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522841))) (node (node (node (lf 9740205152082650513412) (lf 3539315) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1941693) (lf 806229004821676040) (lf 1941693) (lf 1941693)) (node (lf 15906480269) (lf 84671925010446) (lf 15906480269) (lf 15906480269)) (node (lf 663601) (lf 1071964470836330564) (lf 663601) (lf 663601))) (node (node (lf 14161240211) (lf 954870333990141982) (lf 14161240211) (lf 14161240211)) (node (lf 466967) (lf 999897535378866224) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 120956614574106) (lf 16711852233) (lf 16711852233)) (lf 16980599003)) (node (node (lf 121508719730843) (lf 1135024766928781398) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 6493992579054663139336) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 140753327095916) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 8265006124671624773776) (lf 8412616101106624823320) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 129751768203276) (lf 1859779) (lf 1859779)) (node (lf 843877) (lf 8781641058972081029152) (lf 843877) (lf 843877)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 9371846796239801221150) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 8707583855704349605900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 9445615761434799013924) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793767399556) (lf 107212585435160) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524477583) (lf 1112511163147206668) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 6493992582353198022670) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8707863110767084290118) (lf 1728691) (lf 1728691))) (node (node (lf 1261038683667218440) (lf 1035935128356700206) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 1112519963132674118) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 129753378816036) (lf 14832853147) (lf 14832853147)) (lf 141304224768221)) (node (node (lf 105014166282383) (lf 810733704497758236) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 8191237149027105013768) (lf 4228341791) (lf 4228341791)) (node (lf 15101321377) (lf 891797393983979546) (lf 15101321377) (lf 15101321377)) (lf 9482770506747171569856))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 9150611973642008690728) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 8707655913298387664908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 9445804912619148918820) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105864873598986) (lf 139651064135806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702697) (lf 2023504) (lf 11879702697) (lf 11879702697)) (node (lf 14832804037) (lf 8117414147233648443406) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 9445795936206219739228) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008792731) (lf 954870336271843392) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 7231754255613330292744) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 129754989428796) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345000124)) (node (node (lf 53328528793629) (lf 900812294115098664) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862469153) (lf 8707863076682223829000) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315693605) (lf 738678305187987488) (lf 7315693605) (lf 7315693605)) (lf 3260685))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 1433763) (lf 9371900862525073948744) (lf 1433763) (lf 1433763)) (node (lf 1695939) (lf 1062926485121794060) (lf 1695939) (lf 1695939)) (node (lf 1056879) (lf 8781650074967428808752) (lf 1056879) (lf 1056879))) (node (node (lf 97316510998665) (lf 900827138327379996) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466531) (lf 98417028759584) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 8781641049076476379150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114361)) (node (node (lf 51129237069837) (lf 1144024264971190339) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 129751499767816) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 14898937936) (lf 69825498701855) (lf 69825498701855)) (lf 9408965512754617893054)) (node (node (lf 88521223381137) (lf 1008916277358231624) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197630113) (lf 8781289767206029213708) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 8707745996286051516448) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906250917) (lf 882803942382665736) (lf 15906250917) (lf 15906250917)) (node (lf 7449747535) (lf 103363622961166) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 8781641078763290329156) (lf 1007699) (lf 1007699))) (node (node (lf 5838675991) (lf 1116999920575774750) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 107757508788275) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 140747824168986) (lf 15101141145) (lf 15101141145)) (lf 17114816699)) (node (node (lf 990879889489084556) (lf 1117015865977405536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953559221) (lf 8117306057544056471560) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8117288053041151606810) (lf 1843297) (lf 1843297)) (lf 8658034785)) (node (node (lf 11208532131) (lf 7084306414808068325404) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 6051225687487578062860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 991335) (lf 8781713116566119088160) (lf 991335) (lf 991335)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 7084360464600666636328) (lf 15369281669) (lf 15369281669)) (node (lf 7896134315035445444742) (lf 7231862344203410636812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 9445624768634053771300) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 107214061830190) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 882803942785318926) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 8117306060842591354894) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 9445804931310846591046) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 878307492533633076) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 135804450734160) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 107763951239216) (lf 14698569883) (lf 14698569883)) (lf 139105067049149)) (node (node (lf 105014032031887) (lf 1008892088102420508) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 891787498379329544) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 1062934181703188506) (lf 141302345474209) (lf 141302345474209)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 9371846805035894243374) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 882782498147827724) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735143) (lf 8191237171017337569328) (lf 8523735143) (lf 8523735143))) (node (node (lf 783713206245908614) (lf 954870333587488792) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524493969) (lf 16577822828) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098999269653364932) (lf 8707745986390446866446) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443416757)) (node (node (lf 120407194820755) (lf 1035935129564659776) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 6051171642093026263048) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 120959433146436) (lf 139103053766813) (lf 139103053766813)) (lf 2089087)) (node (node (lf 35736342732825) (lf 1116985076229275688) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268019740704) (lf 9445795890026731372552) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307497681061) (lf 7231916398394055458848) (lf 130307497681061) (lf 130307497681061)) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3441003) (lf 13355835527) (lf 13355835527)) (node (lf 1450149) (lf 8486529204579442917448) (lf 1450149) (lf 1450149)) (node (lf 1925315) (lf 8707854071681992327180) (lf 1925315) (lf 1925315)) (node (lf 1056877) (lf 891820483728162884) (lf 1056877) (lf 1056877))) (node (node (lf 792713258540826760) (lf 1026927927893983260) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11363716799950966136882) (lf 98417297195044) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101255881) (lf 9445732842930482954254) (lf 15101255881) (lf 15101255881)) (lf 8523849851)) (node (node (lf 51131384602653) (lf 1026937276360065108) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810909) (lf 7231817306008113594376) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186910) (lf 122060555403356) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70927023841377)) (node (node (lf 123708011454621) (lf 1008922874427998292) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 90169349013516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 9445624766435030515744) (lf 131407143526599) (lf 131407143526599)) (lf 3227941))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684927117) (lf 1062947927477813256) (lf 12684927117) (lf 12684927117)) (node (lf 5302181903) (lf 129751902421006) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 9445732872617296904260) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 878300894658461736) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 990899682174271556) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 108862389141536) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 68727731888189)) (node (node (lf 1302559) (lf 1117018065000661092) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 9445471630853560107016) (lf 16980123837) (lf 16980123837)) (node (lf 70925010329681) (lf 738675006653104154) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002361)) (node (node (lf 1351717) (lf 8486258964412544385052) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 7305604284502109274124) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912811049) (lf 7305703376888051138596) (lf 6912811049) (lf 6912811049)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 9150485866255372320796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 6051252709085342334988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120999977) (lf 8117414159328276348964) (lf 8120999977) (lf 8120999977))) (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 12013633548) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 6051252710184853962766) (lf 13893165199) (lf 13893165199)) (node (lf 2023635) (lf 999907975236288582) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 1026927928699289640) (lf 14429708439) (lf 14429708439)) (node (lf 2023615) (lf 1071964475467087940) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 96768029491236) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804)) (node (node (lf 52228882882575) (lf 1144040762276560998) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697948) (lf 8191147077034557440008) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 8781442897289941483546) (lf 70925010313249) (lf 70925010313249)) (lf 141304358772929))) (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 7379562412976084877352) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 8781388846397831544844) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925347) (lf 8191345250811324891172) (lf 1925347) (lf 1925347))) (node (node (lf 9731940485) (lf 116561319952468) (lf 9731940485) (lf 9731940485)) (node (lf 131404458745999) (lf 12013797408) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 7231916388498450808846) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564565) (lf 1153043558988234832) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393353) (lf 1144021519816441908) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 135805658841168) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 130853695766576) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653501)) (node (node (lf 8191075032088930599054) (lf 1144000076923781148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 999873890375827464) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 9445723842328297963546) (lf 15772475619) (lf 15772475619)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3277149) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222793) (lf 8412670162993851039802) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 891789697402585100) (lf 876623) (lf 876623)) (node (lf 1144045712696983726) (lf 8781541988576371720240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751733905) (lf 792718200235491354) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 8707754993589701623822) (lf 14967038163) (lf 14967038163)) (lf 974935)) (node (node (lf 981886983818403986) (lf 963880284506996808) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325083) (lf 8707502788712033533960) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344028) (lf 13288210502) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358985919)) (node (node (lf 88521357631633) (lf 1135006071808557108) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197744801) (lf 6493893502061884063756) (lf 141300197744801) (lf 141300197744801)) (node (lf 134705543946405) (lf 8707655924293503942688) (lf 134705543946405) (lf 134705543946405)) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351821) (lf 9298276029010826690656) (lf 1351821) (lf 1351821)) (node (lf 13758931085) (lf 8781713105571002810380) (lf 13758931085) (lf 13758931085)) (node (lf 7315529777) (lf 990899676335702084) (lf 7315529777) (lf 7315529777))) (node (node (lf 1812127763) (lf 878300893987373086) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 1112497971423395888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101239497) (lf 103364428267546) (lf 15101239497) (lf 15101239497)) (lf 8255266875)) (node (node (lf 121506840682651) (lf 1008923977362178134) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187765) (lf 720650712538939400) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612319) (lf 130856782774366) (lf 140202699612319) (lf 140202699612319)) (lf 8658083905)) (node (node (lf 7084274890716363292816) (lf 1135043455203901560) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1614019) (lf 9395896332) (lf 1614019) (lf 1614019)) (node (lf 1108012517094375590) (lf 1153009474127659040) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457327)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 7822176178857304195102) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768226848834) (lf 720652911562194956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 598057) (lf 8191237164420267802660) (lf 598057) (lf 598057))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243183) (lf 98415686582284) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 8191075022739054264334) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 8707854103567829532742) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768329) (lf 1144021519011135528) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361316282518) (lf 1112510067527876678) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 11006509092) (lf 14967087323) (lf 14967087323)) (lf 114852565098911132447113276)) (node (node (lf 122606352326811) (lf 900803498022076440) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 7305793433487435923464) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 8191237158922709663770) (lf 141302345490653) (lf 141302345490653)) (lf 141303956119745))) (node (node (node (lf 4630585349) (lf 3260753) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 9150485872852442087464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 792710505600253964) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501029) (lf 9445732855025110859812) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448981879698046982) (lf 126456924602470) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362477615) (lf 13289021510) (lf 4362477615) (lf 4362477615)) (node (lf 1531287651155091524) (lf 8191147080333092323342) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16712114389) (lf 8707863122861712195676) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590831888008332066826) (lf 1135014320964337722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 1112519964743286878) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 12617121852) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664395965)) (node (node (lf 8191210140077751713934) (lf 810740301567524904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221944865) (lf 8707854069482969071624) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806341) (lf 6493992592248802672672) (lf 6778806341) (lf 6778806341)) (lf 3178765))) (node (node (node (lf 4764917767) (lf 3277151) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 9150593972437638709312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679555) (lf 9445624755439914237964) (lf 1679555) (lf 1679555)) (node (lf 9372022478413690945710) (lf 8191345257408394657840) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 97316511015049) (lf 878300893853155356) (lf 97316511015049) (lf 97316511015049)) (node (lf 417827) (lf 135800021450778) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 1152999578523009038) (lf 14967038103) (lf 14967038103)) (lf 2023639)) (node (node (lf 33537319477275) (lf 1117002671837872200) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026805) (lf 96766150443016) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 130855172161606) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 106113677910161) (lf 1144016569598197818) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115288670369) (lf 8117206980551277395980) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099004218327990436) (lf 882793493264105504) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162395))) (node (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1941645) (lf 1112479277041090568) (lf 1941645) (lf 1941645)) (node (lf 1062970472097415308) (lf 87970459942926) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8657707057) (lf 1153029265336959044) (lf 8657707057) (lf 8657707057))) (node (node (lf 945853788618670227) (lf 963877533244899358) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516119) (lf 1112510066856788028) (lf 516119) (lf 516119)) (node (lf 14295834777) (lf 122056126218266) (lf 14295834777) (lf 14295834777)) (lf 16980598971)) (node (node (lf 121506840682637) (lf 1144031966183538774) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 6936714436824497684488) (lf 12685107357) (lf 12685107357)) (node (lf 9371954918371161194654) (lf 140753461313646) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8658067553)) (node (node (lf 8265006124671624741008) (lf 9371846792941266337816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1613893) (lf 130851279847436) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 9445723845626832846880) (lf 8121016421) (lf 8121016421)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 9150539910550412492830) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 9445453618654073847820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000642732130) (lf 891802891542118436) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 106507) (lf 107212853870620) (lf 106507) (lf 106507)) (node (lf 131403519221927) (lf 1112518859728715788) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 6936714440123032567822) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 8781650087062056714310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598984) (lf 1116999921649516590) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 1153030368271532102) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 130852890460196) (lf 14967070931) (lf 14967070931)) (lf 141304224768189)) (node (node (lf 122606352326799) (lf 864776900026302492) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228243487) (lf 8707745983091911983112) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 8707755000186771390490) (lf 141302345490593) (lf 141302345490593)) (lf 1157564759124213952))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 9150620980841263448104) (lf 3288670245) (lf 3288670245)) (node (lf 4899512329) (lf 8781442889593360089100) (lf 4899512329) (lf 4899512329)) (node (lf 1135037413930598604) (lf 7305793455477668479024) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81605370723245044522893318) (lf 878287699444989976) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953460911) (lf 14899634270) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 882783597659455502) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 8781713150650979549278) (lf 16980549813) (lf 16980549813))) (node (node (lf 120407194837147) (lf 963877535526600768) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 8190984947447971807240) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 140750105870396) (lf 123709890977949) (lf 123709890977949)) (lf 9445872513899808129212)) (node (node (lf 35736342749209) (lf 1008898685172187176) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241712) (lf 8781650052977196253192) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 8117306070738196004896) (lf 6778560549) (lf 6778560549)) (lf 3293453))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 1532079) (lf 8412679177889687191624) (lf 1532079) (lf 1532079)) (node (lf 1794255) (lf 1071933684510752780) (lf 1794255) (lf 1794255)) (node (lf 909393) (lf 8781713125362212110384) (lf 909393) (lf 909393))) (node (node (lf 97317584773261) (lf 954870333855924252) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466515) (lf 1112510064977739808) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 9445723835731228196878) (lf 15101255893) (lf 15101255893)) (lf 17249018041)) (node (node (lf 51131384569883) (lf 1144024269602144328) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 130851011411976) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 15838576720) (lf 69825364418591) (lf 69825364418591)) (lf 2105473)) (node (node (lf 106113677893785) (lf 1026930675867746376) (lf 106113677893785) (lf 106113677893785)) (node (lf 7121298999747529801888) (lf 9445372553860781031436) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913024071) (lf 8781532972581023940640) (lf 6913024071) (lf 6913024071)) (lf 3178785))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685025421) (lf 98415418146824) (lf 12685025421) (lf 12685025421)) (node (lf 5436465167) (lf 107761669537806) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 9445723865418042146884) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 1135014319085289502) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 107764152664132) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 96767761055776) (lf 16711950489) (lf 16711950489)) (lf 16846119099)) (node (node (lf 8117414157133615939724) (lf 1135030264486920288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138589) (lf 8191093033839028895752) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690051153) (lf 8707583863400931000346) (lf 53332690051153) (lf 53332690051153)) (lf 8658034753)) (node (node (lf 1351843) (lf 7379454319987958022172) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 6493947545257412608012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843849) (lf 9445795903220870905888) (lf 843849) (lf 843849)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 7379508369780556333096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 738667310071709708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941739) (lf 990882084149657636) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094170578948) (lf 107214464483380) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040452263) (lf 98415820800014) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 8191093037137563779086) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 999920069864292432) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 900827139937992756) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 122057803939920) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 108863462883376) (lf 16846119067) (lf 16846119067)) (lf 141304224719085)) (node (node (lf 122606218076303) (lf 1026906486611935260) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 8117459179931387346952) (lf 12953575583) (lf 12953575583)) (node (lf 17248821409) (lf 1071941381092147226) (lf 17248821409) (lf 17248821409)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 8412616116499787612212) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 8191237151226128269324) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 8707746005082144538672) (lf 7449927727) (lf 7449927727))) (node (node (lf 927828394321764486) (lf 1008913529116033048) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751783057) (lf 15972810803) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761367) (lf 8781532962685419290638) (lf 1761367) (lf 1761367)) (lf 9298276040562678857908)) (node (node (lf 120409073901723) (lf 1116999922857476160) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 6493893499862860808200) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 122058944790596) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634747966)) (node (node (lf 53328528777241) (lf 1134999474738790440) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228420168508112928) (lf 9445804897225986129928) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 125909316706469) (lf 7305703374689027883040) (lf 125909316706469) (lf 125909316706469)) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 1548465) (lf 9150611991234194735176) (lf 1548465) (lf 1548465)) (node (lf 1925339) (lf 8781641047976964751372) (lf 1925339) (lf 1925339)) (node (lf 893009) (lf 8117459212916736180292) (lf 893009) (lf 893009))) (node (node (lf 792721505079378060) (lf 1035935127148740636) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11363716797751741530148) (lf 90167940087844) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950551) (lf 8781713106670514438158) (lf 16711950551) (lf 16711950551)) (lf 8389615723)) (node (node (lf 51131384569869) (lf 1035944475614822484) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658630518499585720348) (lf 7305604282303086018568) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105785658228184424664121374) (lf 129757136912476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8658083961)) (node (node (lf 106113677861009) (lf 1135023663994601556) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 96766418878476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526567) (lf 990879885126402080) (lf 131407143526567) (lf 131407143526567)) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906349221) (lf 1112519958971924488) (lf 15906349221) (lf 15906349221)) (node (lf 7449862223) (lf 130851414065166) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 8781713136357328388164) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 878307491728326696) (lf 14429659287) (lf 14429659287)) (node (lf 1466535) (lf 1112511166905303108) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 10738073632) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889492573)) (node (node (lf 18144022454287) (lf 1135032463510175844) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 7231916385199915925512) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332689952801) (lf 8191093043734633545754) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002337)) (node (node (lf 55528894308389) (lf 9150341751067296202780) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 693631313797922828) (lf 125908377182341) (lf 125908377182341)) (node (lf 991333) (lf 792723699739787300) (lf 991333) (lf 991333)) (lf 3522875))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 9371846795140289593372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 6493974566855176880140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778593321) (lf 7305793448880598712356) (lf 6778593321) (lf 6778593321))) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 1112477078286237708) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040845519) (lf 6936696425724523053070) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1062958370958999622) (lf 2023603) (lf 2023603))) (node (node (lf 14429642887) (lf 1035935127954047016) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 1112519962998456388) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 103365099356196) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658419772)) (node (node (lf 88521357615255) (lf 1135043458626453624) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 8707655911099364409352) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 7231970438291049119770) (lf 70925010214945) (lf 70925010214945)) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 8265006128515753967656) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 9445471633052583362572) (lf 4899528773) (lf 4899528773)) (node (lf 2056427) (lf 8707854084876131860516) (lf 2056427) (lf 2056427))) (node (node (lf 10537279629) (lf 117660831580246) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959783715618958) (lf 11006271524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509879364) (lf 7305703364793423233038) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852433461) (lf 1071986461069115472) (lf 7852433461) (lf 7852433461))) (node (node (lf 828750302635278472) (lf 878307492936286266) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1112511168515915868) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 140749300564016) (lf 53332555767837) (lf 53332555767837)) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 756691608480841758) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 1062924286098538504) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 8707863086577828479002) (lf 15504007331) (lf 15504007331)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 9150539925943575281722) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 8191246158425383026700) (lf 876635) (lf 876635)) (node (lf 1076488969238724782) (lf 990888681219424304) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520417992845) (lf 878288799225069596) (lf 88520417992845) (lf 88520417992845)) (node (lf 864788446912512144) (lf 806241100657721370) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134471) (lf 8781541969884674048014) (lf 14430134471) (lf 14430134471)) (lf 2040055)) (node (node (lf 981886983952621714) (lf 1008916280780783688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 8781289765007005958152) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811278492) (lf 120959567364166) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358887647)) (node (node (lf 106113677910173) (lf 864793392700719162) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557105825) (lf 7231763265011608305676) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260036) (lf 8781442900588476366880) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424537))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1941669) (lf 9298276032309361573990) (lf 1941669) (lf 1941669)) (node (lf 15906611405) (lf 9445795892225754628108) (lf 15906611405) (lf 15906611405)) (node (lf 1056849) (lf 999906875724660804) (lf 1056849) (lf 1056849))) (node (node (lf 5570256915) (lf 878307491057238046) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675319574692) (lf 98418102501424) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950549) (lf 107762474844186) (lf 16711950549) (lf 16711950549)) (lf 17114833147)) (node (node (lf 103914386186381) (lf 1035945575126450262) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 8191075019440519381000) (lf 12953559227) (lf 12953559227)) (node (lf 140202699579551) (lf 140752387571806) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 8264866511433774596240) (lf 7379454317788934766616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630403) (lf 120955675049996) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 8191345248612301635616) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 12148088997) (lf 8412471989217083588638) (lf 12148088997) (lf 12148088997)) (node (lf 98530627489893313900199942) (lf 8117288045344570212364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120770601) (lf 8707745998485074772004) (lf 8120770601) (lf 8120770601))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702671) (lf 135799081926668) (lf 11879702671) (lf 11879702671)) (node (lf 1513262256791076936) (lf 8707583856803861233678) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 8781641079862801956934) (lf 1859795) (lf 1859795))) (node (node (lf 1261025489527685128) (lf 878307492130979886) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515577) (lf 1062958375723958342) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 120957285662756) (lf 14832853203) (lf 14832853203)) (lf 114852675792886373586534460)) (node (node (lf 88521357582479) (lf 711654512695427100) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 882780299124572168) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 8707745992987516633114) (lf 123710025212065) (lf 123710025212065)) (lf 1157564759124410592))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 9298059825442386935848) (lf 1384489) (lf 1384489)) (node (lf 4899528713) (lf 8117360102938608271372) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441399517284) (lf 8781713118765142343716) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9961593097067773902854) (lf 136352529252472) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362477609) (lf 655411) (lf 4362477609) (lf 4362477609)) (node (lf 14832804051) (lf 8707655914397899292686) (lf 14832804051) (lf 14832804051)) (node (lf 16712114357) (lf 9445732885811436437596) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 1144021520219095098) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 1112519965682810988) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 120958896275516) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104127525053)) (node (node (lf 1318945) (lf 837761899331797032) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 8781641045777941495816) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852630117) (lf 6936714450018637217824) (lf 7852630117) (lf 7852630117)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173576) (lf 9298167925027583557696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794253) (lf 990868890010124300) (lf 1794253) (lf 1794253)) (node (lf 909421) (lf 8707854091473201627184) (lf 909421) (lf 909421))) (node (node (lf 97317584773263) (lf 878304192388087836) (lf 97317584773263) (lf 97317584773263)) (node (lf 1482931) (lf 1112479278651703328) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 8191345238716696985614) (lf 14430036119) (lf 14430036119)) (lf 13872528070710259515448)) (node (node (lf 51129505521691) (lf 1135017070347386952) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 9127460872) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 140750776959046) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106302)) (node (node (lf 123705863954577) (lf 1135012668878323776) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695665) (lf 8190993956846249820172) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074083391570215076) (lf 8117450185926272122912) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195163))) (node (node (node (lf 9740205152083657170948) (lf 3375481) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685025445) (lf 806241099449761800) (lf 12685025445) (lf 12685025445)) (node (lf 5436465223) (lf 90169483231246) (lf 5436465223) (lf 5436465223)) (node (lf 1007733) (lf 8191345268403510935620) (lf 1007733) (lf 1007733))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 891820490371940420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 129752707727386) (lf 16711852185) (lf 16711852185)) (lf 17114816747)) (node (node (lf 121508719763613) (lf 1026943873429831776) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091067) (lf 7231862342004387381256) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918371161129118) (lf 6936696432321592819738) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8658067521)) (node (node (lf 8265006124671490523280) (lf 8264852999531353325596) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 55531042054213) (lf 140746884644876) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040457) (lf 8707863089876363362336) (lf 6913040457) (lf 6913040457)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 8264925063722461151272) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 6493992581253686394892) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 8707755005684329529380) (lf 16040960235) (lf 16040960235))) (node (node (lf 122891) (lf 107212988088350) (lf 122891) (lf 122891)) (node (lf 105015240155279) (lf 1112519959240359948) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 7231862345302922264590) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 8781713137456840015942) (lf 2007157) (lf 2007157))) (node (node (lf 1261038684137005064) (lf 1144021519413788718) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 8120639541) (lf 1153057307581481030) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 140748495257636) (lf 16846151899) (lf 16846151899)) (lf 139105067180253)) (node (node (lf 122608365609119) (lf 900805697045331996) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 8781532959386884407304) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 990876586591518746) (lf 17248821469) (lf 17248821469)) (lf 1157564758855778496))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 9298275998224501112872) (lf 2751766537) (lf 2751766537)) (node (lf 5436416009) (lf 7231970430594467725324) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 882802289357127728) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 15838576691) (lf 11879702673) (lf 11879702673)) (node (lf 16443416773) (lf 8117450176030667472910) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 9445795937305731367006) (lf 16443547861) (lf 16443547861))) (node (node (lf 120409073885339) (lf 1008913531800387648) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 8707493781512778776584) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 108864805060676) (lf 139103053766869) (lf 139103053766869)) (lf 9335178535360133824700)) (node (node (lf 53328528793625) (lf 1026913083681701928) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241696) (lf 9445732839631948070920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930162274341) (lf 8191093047033168429088) (lf 59930162274341) (lf 59930162274341)) (lf 3326221))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 1532067) (lf 9371909869724328706120) (lf 1532067) (lf 1532067)) (node (lf 1925327) (lf 1152998479011381260) (lf 1925327) (lf 1925327)) (node (lf 909361) (lf 8117450201319434911804) (lf 909361) (lf 909361))) (node (node (lf 97317584773257) (lf 963877533110681628) (lf 97317584773257) (lf 97317584773257)) (node (lf 1482805) (lf 1112511164489383968) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8707863079980758712334) (lf 16711868629) (lf 16711868629)) (lf 1153058410315284664)) (node (node (lf 33537319477261) (lf 963886881576763476) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977629) (lf 140746616209416) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 15972810832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841401)) (node (node (lf 106113677893777) (lf 1035937875122503752) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 84671790792716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927751) (lf 9445615759235775758368) (lf 7449927751) (lf 7449927751)) (lf 3277089))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906349233) (lf 135798813491208) (lf 15906349233) (lf 15906349233)) (node (lf 6375989319) (lf 9530114062) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 8707863109667572662340) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 1144021518340046878) (lf 10268893331) (lf 10268893331)) (node (lf 1515671) (lf 135802840023108) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 103364830920736) (lf 16711753881) (lf 16711753881)) (lf 9372081034554964132026)) (node (node (lf 990895282651873420) (lf 1144037463741677664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 8707601867903835865096) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329693) (lf 6936714446720102334490) (lf 70925010329693) (lf 70925010329693)) (lf 70926620958785)) (node (node (lf 1368227) (lf 8264898035527627112476) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 6936669403027247153164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843817) (lf 9445804910420125663264) (lf 843817) (lf 843817)) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 9150395800859894513704) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8117306059743079727116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943843) (lf 999889283538616356) (lf 16040943843) (lf 16040943843))) (node (node (lf 147335430619140) (lf 107214867136570) (lf 147335430619140) (lf 147335430619140)) (node (lf 16040583343) (lf 1062947927880466446) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 8707601871202370748430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 1062970465587003472) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349897) (lf 954870335466537012) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 129754385449040) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 11811815472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719069)) (node (node (lf 122606218043535) (lf 1035913685866692636) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 8191246156226359771144) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 1153006175592775706) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3514795))) (node (node (node (lf 882795696314450053) (lf 3539287) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716705222821) (lf 9371846808334429126708) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490495625) (lf 8707745985290935238668) (lf 13490495625) (lf 13490495625)) (node (lf 8523735087) (lf 8781532981377116962864) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190414786694) (lf 1035935126880305176) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12953460905) (lf 16577839214) (lf 12953460905) (lf 12953460905)) (node (lf 52232641470535) (lf 9445615749340171108366) (lf 52232641470535) (lf 52232641470535)) (lf 991351)) (node (node (lf 837756402579759250) (lf 1135014321366990912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124558541550665754) (lf 7231763262812585050120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 129755526299716) (lf 139103053717661) (lf 139103053717661)) (lf 115457138711704186634616894)) (node (node (lf 53330676293661) (lf 837768496401563700) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 78074720927756) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079493) (lf 792721500716531744) (lf 134706081079493) (lf 134706081079493)) (lf 3260687))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 1450125) (lf 9371972920119112007752) (lf 1450125) (lf 1450125)) (node (lf 1053962173398220994) (lf 8707863078881247084556) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 892977) (lf 8707755023276515573828) (lf 892977) (lf 892977))) (node (node (lf 792721505079378056) (lf 1116999920441557020) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 846777897163571364) (lf 1062947929356861476) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101255833) (lf 9445795893325266255886) (lf 15101255833) (lf 15101255833)) (lf 8389615675)) (node (node (lf 10478164998020239958042) (lf 1117009268907638868) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11658900736126696767516) (lf 693629114774667272) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105785658223678075989245982) (lf 130856648556636) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70927023808609)) (node (node (lf 123705863905425) (lf 1135030261064368224) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602263833815416992) (lf 103363488743436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143297191) (lf 999887084515360800) (lf 131407143297191) (lf 131407143297191)) (lf 3359023))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906152589) (lf 1153019920025387016) (lf 15906152589) (lf 15906152589)) (node (lf 6375989263) (lf 6051225688587089690638) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 9445795923012080205892) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 1466519) (lf 1062957271447273523) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 120957017227296) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889492541)) (node (node (lf 52229017165851) (lf 1144039662764933220) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685058205) (lf 7305703361494888349704) (lf 12685058205) (lf 12685058205)) (node (lf 70925010329633) (lf 7231916395095520575514) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002305)) (node (node (lf 10773132748219717271556) (lf 8265006121918684200988) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670172896167502018) (lf 8117261023746805940236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827465) (lf 8707655926492527198244) (lf 827465) (lf 827465)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p25378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24e0b28738812302440088092a0030f9423084b3007a10027ffc7030a5d3ff60248f8e9ff7016415180be9ff31ac439b419983320c327eec50f0d2935c66b881571fb935c660681511ae11fe6177880f0ff13f2632f8ea89b933b247eb47cf90fa1f3a6c4cd8902aa056c6b84d899bba05346cb4d6f8c4a3f225fbcd6f18122fdc0a78c389adf35bc0a581591b1135be6e481531add3fde3d387af90fa1eba7fac21104953fce1f4845e9fe30f9401e84029fbf00a47ef4ec985a23b223afc93712821d7c49e4fef9fde31640aa8c009fdf05440ae8da09fdb1bc43a8409d805202725ffc749054a19221a4c2d107460d225f8cbf102ae05340ad8bfe9ae70a8410a4bf19ae605740aa8bf09ae7303c0a88d729fd71a2431085e50c993fa616883489fcf189c34a4fe5824207b27f1cbe502ba35427f0c4950d293f7e11c8ee89f9f0a843118fce9fbb05345fe4faf85423eba037c0310b621e6a036c06f000201b27edc3a90ea120f643a883c9fb307d410e40c5809e031405f4fd785423ec27d5c7471f553f5622f8fd38c42187c34a4fd1875a070a7e7c2590036030a7e6c3e5007210fc2014865818606740b8483390ca20ca7e5c51902853f260fc82589f0b16547c24fc78cf61a2439b4fc58e8e19227e1c8c7039a23427e0c3eb0d293efe19783d49f7b15dc2974fbb865a0f5a7dcc01b1f453ede22e82589f6b128429847ff90c21ffa3dbc8030f6d3ece25985428faf21843eb4f8b8c463e2c12c484390fa210a7d8c6230c913ebe31182590046117a7d6c62308bd3eae2c8856e9f53013c0704fa78a1a1d1c2c6856e9f4b013c06580bc9f47188c12c4fa18a320502063c469018e05b40544f9f8052027a7cec6cd0d9215a27cdc1f500493e662d885b51c5d1f3617e86910bc5027604e87ad0f5e21ec43e87cd0f4e04b4003806a9f2f033c7cac29b017d3e4e25a86d309f93e460ca8f789f1f00a40354f8d8682050a3e8c8610fa13e2e0fa82829f1307d412c4f87899615a27c2c7470add3e0e01c808e8e2b1c5439086949f03015421d841c9eff1b542804f7d878a0f441864f7b85aa0b4c0124f798542030a7bbc6d50f313dd615080be8fd3213c3f44f5180623d4277ac4671de9217e0c78193061915c6427885e8adb15c422a856c9e431b241d28f208ea31b243a84f7386de1bb43984335866a093a7b8c2cf06520b8a7b7c0690f731ee443d87a49edb301c0a98dc09ed70bdc17981ac9ed3204c4144f6780623d9604f848f1ec71edc401882e9ec30e7c1eb47a990da1ea242ec87d10b93d7e79182da867f0b2c095833e9ebb0b2c19f41a385ee0bcc0d14f5b900a222e446888a8daf1b1c19a86d69eb3142c0c1812c9eaf0c0c1ee4f559e9e027a409c87d10253d4e76987ac9ea302741f88f4f8f6e200c40c4f4d903e21b43de480d901a203c44447ef90ea1fba3fdc88d0ff53d2e11385e49e9303d424884c29e573cac16d4f478d8e1b5a7a2c12101153c7e3638f1e9e87132c2b54f41895e1a5279dc6c7066a3c7a41ccf3b10711fce35a82e48f431e843f942db85920b6a79fc88310653cf679a811286ef0b3c1bb83250d6a0b8a792c6cb1e493cee446886e9e73149c0958cea9e6f2024439c87510e53cd63cf887685cf0b3c1734f33859e0c9417141a98fda21c20d2c1a5060606a2672cce502a634ba798c7a110191f1e3e381149e5f1b1c3558f2505ea1b5a796c6c70d5e0cac36b4f2b9e4e0442432c8830f891e8e3d188650ce93ca678b87c29e4f1fb43e24f258b461792791c8070fdb220c3f64f218de61d423fac7a30fea0bba76fc11105de3b7c3e147c78f8e21d44044f1f8d521b5a78ec15919c53c6e37386949e33042418647c982a6052c67f479f8f3e1f221c8c2d10d921bcc34a42e1859e0b82172c2cf05c90cf61c886df05960cf278bc88d10713c56373874e8e73144c0a042df859e0b7a39ac7390cf21cd250dc31d062e286a789c6b10e6e3c4634485c89e1f1acc39b45d187160eec1778edf1009172e36582290b4e178a1efc5cb0cf617421edc3df05e60f6a786c2f306020932785c03b01513c2635b85c69e0f1e141cf87509e0b0ccc1274ec7879e0f0c18648578996106a3cec79d10ad2056436881490c700ec76347e585160bbc3f188750fed10761f3841c8bcf218c3f24251844e179a125c24b05ea0942781c22b0b46178a780c0bd017e02340458105074e0ccc7654ee9885e3ba277fc2910c8d3bf61f085b1005a0fca3cdc09f0f621e6c40a83f29df71ecc422c86110893be62d9823704053bde015823700d53bd630e845e9de7185c22f47dd909e1f72778c5150d293bbe28c845e9ddb08bc3edc02f0fb6027e04a809e9dd700cc11984291dd3012403540b1812e02c2773c033046a16d41014ee5851e02fa771c32f07b9219e26086751076220c433481b90f6206a770c2ef0fd63b7e44687f49dbb09040464edb809602c2766c3a90dce3b3276cc7ad1daf21ec3dc4ed582320c32769c87b0f993b463e7887d0f751f6e10187b110da1f6a176c2eb05da0eda767c49109813b3636485630efa1d42765c6cb044e0c32764c3a50de60d2210ac48b01850836106821500493b1e23284029d8b0e340dc83ba9d8708ac2f44ec1844e178a75fc4d301fa140a75ec05d08413aee188834d076927a6188831b13d1) (q (ReplayFast.packedGroup 6 0x1bb47f450f38e7201aa878c5a30d29189e28b8626a1df145c28a90d8a1db012c23d80aea1d7133c20d50e984320b82873c559097a106a7eac4831fa921f62428055083a21f420d50e580aa0f9c21e873ea1c711a40b480a8850f0a1c76d87bd103e11e2870ced30259437e37983a50e9d437628e851b21b1436e30f9058a1b316e42df8694a1af1e9440d8478a1ab3b5485b87c1108d189e313845ea1a712cc21c8400a1a3162c2a050cf8b561f6a863c0a30f6a1f747734ee5809e3b92092c03907ca118c80e84010b7242348639058823b049408e830ca19b1ac42e450cb8a1a3bd2151c2a3054a0c32864c19f03420c3276ac5791da9431e28e845e9dcb033477250c58f4e1ebc7d344d189a2127a036c23700d9430e17981a6a18305fc85fc50b025942f62cb8540a177015c02c830c8333066c0cc483b892213042548f3f10751f46284817d0fa204b2840c3e721011efe3eb87bea173017c18650b788fe060405750b5898a127a859c427215142c6025847b02fa052c76cc0af1db2028a857c6171ddd42b611b8ee8a157010c03450a9806216c4849d0930145429e3118eeea14b00d406880a88b5307e42d450a388fe060c05950a1832a12247d2509f8196122c3e6885f1f494276065909b809e3dd62458f749f2f122c7cb50998062425e2da9095813e424e7a783f2a1231ebc04f46198c36186434a508f88220a142e98646a11b186c30c9058a1173f7434a861b08bd422630189fc88931124425508787ca118c22f50858a3a0d1c0a25083886a407a7f8c4631fe1418e23f9062a103185c80c4ff18b863fc27a6c4111e9a3b6a83fc5110a263fa283ecf9f1fee3e3a83dc0090fb5407e014823720a6407c7c750798312030a83bc51b0d2941d623386351fe71ca438b8fdd1fe61a527efd0751fbd3bae77590759fee3e7a831c183015d405601e85c32029200e201840120c6117a30ac8030c2941ce2139068a09b00e482650719d760222837c71d0d2941b6233906b8e4618d2834c5b507e5419e01c81212099419614c8648a0c7145c2dc9058a0c31be431a5009817e07140614753874a1bcc3a9447988f2402282fc5a30bc5417605e80570619416e0908088a0b312c425b86949dab141c296411f823e3b5282bc7b7014541562118f44a0a716d421a83f2a0a300e421d8055209a100c200808d0b723b0426c841ea09f1ebc051504d88760154045504b8e8e15a2824c6f50691411e76b80ae8fa31f443df80ae9ddf121c7775045850a02c2821c40120831adc2e4503f80aa009281ec4d9083540ee2658418a07316ac1015037a03e0fca81ac121012140ce80180889e171194785503187a607aa817c2910c9140b61e980d703d940ae2ff860100d540a6326856d082b174c25e8414a04f14240974447888e14ba2dec5bd0b8a1a5242dc51910b5409635585a30b91408e3a38794a043046475d500b894214b2804c5d708213fae01b824101113f9606b8fe49faf0f048054fa78052028a7c2c043015d3d66241841a9ea3033c14d848b01813d2602180b09e87121402d8f749e03121402d80c29d9f060c42b8ebf800e02ba75dc23d048a0c325ffc48500b602f2446c0430f5a3b5c058488189022202441c05507ce3e6a440c50d1e8521f60278f0090f71a047f54875812a3d423cdc0310f3521b63668ebe80df0f84037486b87c24022434c48b17fd216e2438f8490b31b147a4485781323d6239fc48110ad0fc61f083f087eb0f841fa43f787c20fda1f9c3e107e5130636284c08d9f1b1476746bf8d7e1b3a261c6c509851b06360873e8e7b1b0439e441587c61052097c099025d10361f1840c88270f8c209441187c61042096c099025902ce04b80b285b30b2416c42dd85920b72056c097015902d604b80b4815f025c057440f87c6103a42ac3891d75028604a80a081470254051482589163f5a407c4871f4d1ff640787fc8f97203c3e5480390ea2092177c87505dd1f0640187c0889321f4224483590aa20d23e9c8550fa5208e4418822909f220c44047df911a1f7a400c84f1001207e436881e8fef21ec3fb484990f6212233ac86b0ce9209643486748c2b216c30a482390b21852224c82508911fde411844885df1fdc1774edb88f6025c76d501d8072100a7a5c6cb1e953c563648f149e0f1b247834a1b8642286a781c6cb1e05094636582509dfb10d477e442187ce108220cc3e708313af61f38ebc93d30c744f447538d921d4a3a7c6c90e9d127e1f4849e88030f9420040ed85aa03b2171c2cf05c5179636585e49d871b2c76145e98d9617a22f0c6cb0bc13b063658ec08bc71b2c2f1441f87ce107a20dc3e7083516a61f585a887ff0f941ff440787ca101a202c3e50809100e1f2840289a71b342694ffb87ca40723e6c48b1ff51a1e34387cc90c70f944314861819e016c2428ee4909b2184426501f90261e9a80ec03d08c212e42e28406a03716647d950198906117a7eec5111fb93e6e01b8f9a830f091411e818b030e0c327d9c4611f65405e2408f42a02b1184809c3e50966101a808c48b201f0a6c3234f9589163e52806c03908c20f94259843f0801402e1e69002a01300c42db879aa00f05ec0f3500380a2400a802c3c105320b1a3d5c0d10f55400e029830c8b1f121c286858f0ad51eae234816d006a02a239cc8030f55) (ReplayFast.packedGroup 6 0x117422a86cb0d921932129c0ff0049040e289850d08b20f140d6830b020603fc8b582530049279e7ee871f096a1512447c3cb0e4e0b941c248538e3e1adc2a240ad808602b22e8c3a707463e8a1fec6db22761c24427888e820f12d47ee40b58a1a144c0838459016a151439187270e3e412489383c5035a0bfc185810301fe3f748b581f90522009427e8789014a07ba1fac88b10a502960528283006e036a1e2c305074e45aa05ac1070a26143425a80b5035a0c141d383a322d502d608384b5078a12cc0f7853709421434289845908aa1d5429080ef05fe0c2c082810301fe3f740fc8a35004a1e6427580a5016a00dc12d80da816b3dac0528027035e00fc17280d700f202d4135838507be09541fe83f513f6180451289f513ce28bc18d862d14210fd61fa8a49145627ac51e8a5506360aac11082c90d8a17421feca1d07f90fd651c860d143102d60bd845d089e41241418fa30c6a0a142d583f507fa02d21faca1d07ea28dc4088a671dae288e23a80b2943b10c42138d4487fb34e42158d36878b12d429b81070a22144c286845907960f141e99141224e06b417f830b020603fc7ee916b03f2009450e803b007a0ff450f8282943b11542868513078a06b418582ff1fba28d40138285060e113c0e683d307a20f2c29b84a102f6117450e90a5006e0a0c1248635012216ac21180b594ce02d45114a67977e3d5463a4a418cd62f1205ac0b50f761ebc40983f5013e2f8251bcd45146e20441fa8d38946f3b5c63b80b5809611ec05a4a1d87a60f441278a1c946b176c75e4a1d888214048bd85a3143a28ce5198a35171e109c5cd4a35886a10bc72d4a33886210ac21b8b8c943b26cc30089d493f7180450e4107820e151425a89fa8fcf28cc3f34a239a6e3d545f14a1f88ba113c31a49fb820e07a42898511079645041e983d103ce45e41368267231a45ac14e828513f52846351835b05b61c3c3d0888894171fec43f49fb8a8a12cc06d82e1089e117431a85450942144c28891410756115412485cd231e168c8bd9191146a3d544fd860b0bee282c5208d2914cd27ee50f85f3142227ec511812b19cd287e4fe8a37143e34a61ad8d28946b17d4304860d146946468c891938cd62f728c8cc45185a307411a8416a31f01542e685a3087a10727aac0311eaa0fc28c6c45d08aa462e36586c90c854626021806aa30f0544050518580ba107253ccb1d086e29e2555caab0b62197c8c051838cbe45c28c0cbdd1a3645fe1f0879aa2fb116417f80611ef545de8bb8ab8a2f7117422a87830c8545e60f483d322e545de32f865d15cd45d62d885b315b145ce8b691719a4645be3358d54a2db197432f8d1e9da3428c7688856a2d73e8c6b782d31fb92f2e320878e820f07a41e583d303ce117422a87230a6e1c7c3c4877f0c861924142810709f92ab676d8aac961f2a7c76d8b0e9467182430685ff146528b6801808e8fcf1f9c300860b14b91f9e51685fd1455105e15887e71dae3b6c3358bca8827004c0088108820f1b2c2e9850f0a26143422c84bd082e0bfc08381011fba07e42ed802510da009c052807b08460a0c01e841322d630ac32f8c48a2d745a476d847b0f7a207c2065169978a197c5e84413a2d23b5c40d841300de45ac2068edb08ee335a8b5ce931b2a428c66244139a6e206c76b84131db6012459f51698f5a027a20bc4d3082e140a893c6cd0a26143408281ad20920bec1d38d6f1fb9031e2888513089e116422a82a1224e3f3c8248f8b1f4600540634fcf83d245047e750478086411c3d6456b82f615aa8b3c05b0e7d45960a985090259458e0bd81eca2c33bec296515f89ae106a8aec7b10f5e205441483f1091e12842b985448a97012c20845458a8a113c2a551538f5e3b5c8a980a2a2b700c4889424d86660932207c04b081d456628c818d0ad5455e01c843b10f941c608f9070a00f15cc8034fa589163e928aac425221541c606b9070a2a7000405751518092103a8a7c03101454536045808d01f23aea8a5c3410289031624580c4a29308ac2f1467181e60c5408887c30f8a3c5c3f684c10ce20b6a375c0f1036e0452374c6e90dd6117a0e4c1c9017206aa8a3c2a5032603028a2c425091d450e1f084330f3545061cc8fe8a27f069c0d681c5227b016c24280bea2771b6c39e51398d420c6c89bc35905b5137e02a841b09be022a79ac69b02223cd435f5135871a0eda1c0c3811ee144ce09983489e6f3cdc1db462b8c561fda898c6e70ea13ef62838fbca25f1434243845e8e2f3f7438b8540a25b00bc04f512b8002028a894c5b30fb5449e147862309163e5c7a8845f003606248248fa2a2070564881910aa20b165c8825125845a217a891c049005a0f843d3881d105201a4207848f021a15f40de80a310ea1ec441d88150d4a0fca890c0cf032a07b288fc165223b144c2a1511b80ae3b1a88cc58d2095445e88a8f6322154456014911382b2028a888c12302360c32825c4872095443e82387a4a21b12240ca80bc901f05ec407482f8f8220ba885c583091d442639c882ea20f1d1c2b651058e461502880c46f0052424488051039ec6028a880c0490f4e207420885f71ff93f561f38fd4a1ff3b5c87650fd8032023a87dc6170c9143a635c90e8a1f30fcc40b88190fba1ce4101800900d543de2248558a1eb))) (q (ReplayFast.packedGroup 6 0x1a0c0fc85a301ee07d4119c51308ba11548b58ec90c9903de22c80fb01ee00920fac12309f9038e013871f0e46090c287851108ba113c22a80e3080e08cc8c685bc81c71c7c391851308ba115401e81f50d96038c315916a846717242d181f581c6191a030c16d00e615140ea8798804f01cc09080270cfe0b4412b829102da113c22a8061087212cc86990010486004401d8283083a1c8c5e54061804e19fc168825705420a4416982fd05fe05b4287850d09a601848be803d00761ee414189fb04360fec27c40278cfe1a441b18026816710cc0168068814b00c404f40278cfe0b4412b829105fa01cc01381211e09009e10d82d10cfe095c1508291050a0b3c039810b0a261434052826504c607d47ec8027016612e453a843515e902ce53482331a5a2a7458e8acb151a0544059423384662a643328a9e846711d40218f6f0161029610d850d05fe144c17d867f05a2095c15081ad052201cc0908233014a12e6218843714e50296039816d05a219fc12b829104360a8409084590f3601047bd87b9014a12e44f0860b136d1ee633f82f105a205bc447479b80e60b4433f82570522086c286851305420a14085885314de2a645758ac70f3601a43dc90a290a7214c436879b00d21e9c40984b907e521b632f8a7a90a72b8432f8b008f3700b40158ad884672c7c53a8af5153a2c745658adb15ce08cc0c185b7141d05b636386d100e60cdc289845d08aa046c277816d1fba090c27e8d6f0c573b2432444fd853a0a7c186424382de1c9c2a2416d859e0b440b6816f07961c9c1c2416d8da21a441688073024213dc27184ef04860d8c12b82a105fa0a44782828502da15143919176897345d456f85b51a7d05b616785130a1a11540a4853b02da2a1450f82831fb2028400887ad08363b5c5878853155a42a454d43638b8e099c2e6424385a2095c1508291050a1a44227845520020ffc20085c90022009c01d8723083615140a48a8501461eb476b8aad04862a6210dc723143d085e14e829f023d038e148828280e701cc32f80e322de01ca05ac4591f3501ce03986d1016902de7698ed708fe3b3a05ac21b01c601cc33f867708aa144c28880b502de05b405b853b0a72052428685050d7a071c19a82d71f160a1414f879917ba0eac0eb83d1012a0b7c7fd8d1b041e085c1f0914f20661ed43d688011dae12e427e8ca3195a32bc59e836308e218ac8a144fd88ea3d245c280b316b1086e071807308aa144c28880b502de05b405b853b0292143435581c7066a3e2c1428bdd043612e66548e490166360210dc0b502de05b429d80730d56071c071821a866b3b248a0879284372f742d582831ff6346c1f084310f35071e1e9879881c701cc33f867708aa144c28880b502de05b405b853b0292143c50f90d90b561aac130879903ae071c0718d1f066a2f72071c16d0292144c286821b048619ac69c8d5319d2040c0c186091355031e1918f3480e7115428980b502de02dc29c80c704ae0a4403b80730a7614e40b6814900ee038c5ee821b8cd62f92071ca1f0436347c287851101c6346c55490d881c716ac071433581c6346a10dc21b048719ac63b421b8a26086c3358ce88437287c14280b30b56143c288850d156a354c86c8d3d01c710c408140b3a1463b443dd8003209d01de36686c709f901ce0638257052202d40b6816f050601dc108821b0b560a7c22a84590a26144405b853b0a72143c28680b303ae036c3cc80e300e616f436a8a2d0846460c8c041038062424a039c2ff1ef6134c03984fa816711542898511016a05bc0b680b7018e105c12b8291050601dc10d810303da084414f829d0a72143c28680b30b7a403422790d322f902ce1e8845908aa171c34885a31efa45ec81980b300ba1084080802481671104436850080ef031c12b8291016a05b40b7845d082e0a0c29d8243050a115428980b7029201dc19a821d004e00f425c85a90bb602cc8c18bdc8167144c28680a30f5a3b5c4418edb1a8a11d47a480b316ba060c5cf4883a30632bc68d90b3194d12e6142816d02923f742868513150a028c3d68ed70972214e53c885308fe428c7a48a6a90a72a742188a9a89732aac8b8433585220a7422e83351fba0bc4127433585220a742d48335179501de0638257052202d40b6816f050614ec12180e300ee07d220bc2d303f23f720fac1f5006e0872121cf3305c60cac3cc40e3806e143c289845908aa01544418f7b01da040451a8fdc80ef090c117845508b2113c22e8513016a05bc0b680b7006e031c0fa8539080e095c14f8291053a0a1429d81490a1a01dc34885a9061a400c32080250f2a038c08083ab09f6108c25c916910a63b445ee841717f5214e6288c5f0cca30c225cc50d097234f48548d628973144c25c88531da231d2429c03101461eb43d88ed3102a215c1f985b118f512e667390a919dd01de287850d08b23f7417f8f7b09a601dc27d425793d645aa063c5130a2202d40b7853b1d9245043ca40b78542402400d8dc91f4502d6288851308aa02d415089eb016e031c7e78723143e4124429916a816f02d4287851308b20f2c393826304d207bc0f48545019602dc0c78a190d7612e41c280ed007e095c0124a198e4e15141348263054227ac8b5825713f528462ed842093f7143c2898459096603b401f802493d7) (q (ReplayFast.packedGroup 6 0x2fa810c0d7204129be0658a6e8fa3053c3e84d6b8d4e35aa3e3c1b50f8d29560a98a5481d303a40d250a388de455226fc43d09bd27ee01489fa804f166c0135093885e44020e4c3a7039141ce01990729f5f122c7d7464b873a192a2a5c47b0a9528462418a108487166c12150918916451a847c5152169216e0c6885a8b7b00ec2de45a98c4a16a21c0c6b5070134a621383f2956f3da41f94aaf89020f9c8654aa78b32150a103caaf040e099c5534aaf956e19745574207806234a410342cd8a0e1562103c031059a0b242da82069d83406484888288e7f0f9c39f48758b463b021f0c3e110e9415e21d901ca0a700f47a9436185960b240ae870306c1413e28890d881670124059504988de10b444750478a1a4342810d04701164084046504780a6014408f8ebb012140ee0c6851902c60502143c04b050d3b7601b8edca06704740474f45809e032c7a2501f8902117a80dc2851e9140662388575091d3cd62388f349ff7010c85b4fd98a0e14ba7e0c3e91f813b3e21a8ece9f9f17c44474ecf84723b3c77e4fbb8c020fca064c0c91f293eae3328d2c9f3728943d24f8d80b61eaa7c5c3e30a0e11dc3fb4f6f8ac61d427b5c51302ca406a19ac52d08e2211419a4f6188fe15aa7adc039087610027a9c46121a514e62348538827b04f48244f358afa123a53cc18108fe15e42838a789e13132c27d4edf88ea442a768c47f015d3b3e879881888f310bc23c4ebd809e03347ca487b90f63fa2325c1cb04ad191632584570c892fde36f87088e0f1a7c36f862d0e0d2fc65f88bf69b9315441754d6b8a4e0f1269bc6bb1ee11f1e078831b0f8e44d2694c7dd0f6a027a68dc6a305b506ae34e81aa99cf11d4651d0471f4d222e445873c98eb3d6c89a4a558a1229547a980a097f71c9c2a34be38052010c862806a973f10bc207412d973e04b25e5c32b05c52efe19586af05c1289623d8a248fff1ffc3d94b9f888602ba5c6c8a900492d7619887831ec12d6635586d694f329e42ac4b1f86f20f6a587c1590141031615080c495d7144c8a54adb8e3e2b6a570c72d0d292b7e289816b1f190cce26785df0619038e23f80e2848f0ccc1234adb8e261a5256cc32905bd2b1e240903a89fb132c27e441781ae40d2034cf490442010c057802900d203c41ca8416956b0a6c89e4aad87ce459a555c6af1ee12a7e88780689537006c2e5841c953300ac8564a8580aa107253dc5a30bc129e642887c1015d1f961c587e494e7012421790d71dd129be0278245047a217c05d4a6b82b63f42534c51914cf121c7d54a5582a604b251bcefb014128d62379122945f00e420247f985960e4c3fc4a2d8916016c2ed841c881f11ec2074a2580963b5c40d908f01612866284814f0259283e0ad85790a0e3ffa4fdc157014527ae016843307e1278601883f08ad7141c4248ed70af242dc0c0804121cd103e40d8ed70096103c05784bd0ad5267621a8043203d223e02484108bbb17746ab4883a22207b2436cf0307fd214e297880ba0ae211a3dcc0eb093d1eae1f384390e7d18ae7a980a28bbb18ac2ee8bec8c5719743358d6904f234922eec5dd0c562d523cdd161014117762378d4d08ea31f402d83e708e21774014809f0f62205439f84391a82179c8298d6904ce3452394c50d0d23119c882464d8cd63492315c46f1a9a11c487285dc8bcf19743278d568bbb354c2398d64895b0c5408842eb81ea1b3a08bc5250d4212b2087c11705d6043a0d5c3170d7d03a600f80e90ba206aa02ec05d217116f623284008a7305a488e4537816e1eb227ec50d090215a225cc2c51f75105e18f8ede87f7054405b42839fb20a0a1e2c49109510cd6416848e853f0f9c80c40b58e5202d43338d54853b016c242841a84af0cbc1ec4233934226743028990843710e41ff42178866123a0fac1a905b907ae2308406838f05ec10a416d85860f6a08dc03320a503ee23d840e81ef11d424740e383063e1205ac7290e3e35aa039c69b0d7d01862de803d080d00fe021910f00d5009e01f87270e3e071c071802702da01cc22e845500c21dfc8c686430c923f742ee85a30bb6085c78284410fcd0186039803f0e4e1c7c03081f5038e03dc29d853701c6009c0b6850f0a26143422a81eb016a036c15089eb0466030c7ee85db01f6046a08cc55110750186289850d20920f1412b82a100c102d608c807101da02d20fac03f0e4e1c7c0e380f70e460a0a0e3c51308ba1154148862b04ad048e2f3880a81ef1eac01f871f0e4e14dc071802702da143c28885130a1a117422a80f71fd23b241818305053e19347ee85db0237134c22084f881ef00fc38f802702da01cc12b829d01ee1b2c32083fb0f2d03de01f871f04ca1c8c071802708ba46347ee83df0b51018607c81ac807f038c013816d00e61444289844f038e018429c8123007e1eac1328269066a09b407b81dd015200547d1829d048e07d408d84ed1efa1a0c2e787e683eb12d403040f782da1e6201fc16d007e0f2c3cc403f824601840b680e3004e01cc2888513066a07d4133821b231a1adc8b58417042e13f401f80f687f7046c7be41f582da144c2888335038e3e2c14e80730f32018407180270242046c2768f051efa1a0c78487e68247048c03940e389660184121802700e6113c391871f01c6099401d84070b92) (ReplayFast.packedGroup 6 0x3572121c26f1cb2475c121806f1c2f00c484b80311c4236e404f87ad0f621ebc40d88151052473c1f94243a3ae39640378031013e3d543d687b10f5e128440d881510520fcc8c08e210cce17ac718854b0486389c80c8e16a3af01bc0189097193d4756257849ea3a701bc63d51d184b6396275fc667177508fe32a8d68847708fc11d830c9cb301bc63d8b53133a344a50cc17d1d7e28626e5cdcb02ae05746f44dcb9b96056472c51cf9e6a17ac2a58e16a39b195466e514588de451280dced72035472e699815d1ab92ede5db8bab0af62ec2643c15902ba321a405c03102ba202c8e4c7011f793c262c98f08a38f161c7b351c588e6336270bce2b21ca385a8ddc14b1b452a7e6f481531ae906f60d981bd153d469680c8c9ca31f05ec87f5161873e192278ecf1d1a590a5614a91609dff188c77f516185320c32890cedf15d73d8c8ad416b82d62baa85acedb0c7a152a5a8c15916a142ae0ac8d0ea14b0b3c8d24fb185223e8a6b6c591209529763a38a4894b7027c3d788290f5a3b5c23a90951f0a06dc07b4a4985223ec251ec81b0f5928e61478f00945711d4414882710561ebc76b87a91f4e3e140d890aa87ef03e4093412387da0fdc0678123084642d489e8a2b009e447405d818f10d6048420b8ebb0d9a19dc34286c709fe14042cc84ba94570fdc06790b5227a048c218914690d710c48b04681886a109c5d0412387ee033c091804f216a02ec0c790a508ae4474314886b07a60b1c1e9910d04ba3aec36391b70b361a02435c3f702463af432d864f1ad91a0633b86810d92463a091c3f702461f7e7cb801b1ea206241ddc29b1f46209412e86f306910a2e32e91ba8247096c1f683f7019e42d489e84410c9e196c05581af055218a41ef85b110d628e41e98a490716048c515825114b6088c14587df100a0eec1dc8311063a0d2c51e8bbf14b9048e1c5822106320a2c09183baa21b0b441698258a16b0a3c1fb485f819e42d414b8593032a465488680590912444442f83cd2241470e4308e8ea383033c14790b487ef0fdc8e091ba8b53176c2d451c1886201ba8dfc01b002a022a8dec055083d46ee32d8d58953f010c54f51b98d9219128d3c599234d46b60ae8d6090d721ac71950959f3e3fdc8554edd8b56425242bc0551db90fde03791ad2372108c06b83d30062096c2d88431084e167409091b7012207bc816822f047a09140a480a30f6a1eb43d887dd1da620541fb84a10a0613ec36891bb1c2a458410190a9001a065c0c58e8510ae364a8ddc12100620fdc25084fb01ae0244122823d00aa131c0458015156242a414683a31fcd46e6037843118ed40d606b8241206946de36386c90f2d46b632e825b235a10d45a751b5a222140a8d6d1ad006216c48d9c3f310321edc7cf433389061e643ca86d50e92017420d8333083946c602e873ea35f0a643a486449fb70f9c14f8649225e14447ed4f41896a3d021f8c0310a82151c250814907e12c367a78b0c9fcf09646b78fe6a35b21ac5b84fd98af23f62694c0310b6234a28d5c3cb02c607a20ccc1991e0146a600686c08c57052c31586c0a20f16c4213917ea18316448834e89884e3a22360c14b2181104e26684128b131ac42e743f58d820fd42c451a782de15128d2c3250619468e40a9180a34319ac8cfc65d1a45467616882d31f45466e2be8f66a333205408d5197891206540614f7983123de2166c4bd02f60b3243dcec910f5465636686c90ad93e462448f909e2b1dfc78a48679a6e0b8c35a8544894b1b1c28043af875e3792251c4a50946219a41fcf351c991fe63fc883ea18b122c1508825218a030a8c8d1910f4d1316262904a838f01040e3442180b6132c21051919026046a8c7c7370f21463616782d30439460e2c18e4ca2fb1d1c8be5181806641a272ac6551ca945f62c88796a2f7013c6b951798cd630ca8bbcf35186145d639d8790a2e303e41864139817e114c22b8489004a096405d80ff81fe04e20d4c1a9035545be32e8c32a2d7159c3c95169829a3f427a7c4851e9d459e3a38824a2c3109c584416988d205a42898548a2ab05fc2858558a1ef141c2bc90f6a297165c08350f3813243ca09cc3a30272069a8a3c427086a2e6a396c1070a861cb47ee41078a8e041c2a2514382ae070a89dc585224f0ec40e14f1d82ae33f23e4c7c91e3a33aa852c04f2149448e1f3844111453d3e36586cd00b6108267fc1571a5d33de67f815d19ed01fe21e807e87e3028c7a783f080ff033c090807ea23b033c14b8193017501fe03f8090976f15d42c08bb690fb15d42c08df084a71b2c210407f819a44f414b8bff090a3af4027824504a601fc20e841b0d0e04147654253848a033489e829705262ffc24283e71d7a013c7bd887d2152108436585cb04a5422e233908a9dab056476a510f88ce18d422e8540a20b122414d86171f892ade55b8f34a20311c4879c50b0fed3f3e3d887a90f5a206c23b8fcf1ff9366628485071b31439e285817f025d435e297853308860fbc24750d385aa0b440a24eaf8afa161c75750d18b5641d2863c5ab0c6943160bd873b0ab942e601890c69ee31ae47b850778a3a41da85ac489032a0302859c4890185417633c86890b99217e42f905ca15b20ac80c50a98d9a04141864253809e3aec03f82529ed33da480c50a5819a)))) (q (q (ReplayFast.packedGroup 6 0x83c3f951efa3c2028a70bce1703ed47b600f8146a323024404680530239282e1528214901b46448c4470f8ede0d441da880d0e0d1c2e5058f5c8c831c2c337870e877b190478143b9877a0ba41dc4fe7868e3f9a8f5c055087600e4826808d09b221d48de50b79e6a20bc85b519780b644f48cb80e0a33b00e421d8055011d34be0ac8d2e9e8b0d4c7a25135863644d2895c1af08f121f62c1887ca0531a9c8ce48678a1e219a51ec51b1479072607c81c895a7039c569409d890e40a204cc09901391bbe377845e8ad715ac53c87ad225547a621b9116a3cf00ec7a951e58a32067453351e38aa234c27a6c04b0e8e121c3248643050a174c7a650b38542067485951e18f5a1ec440d88150a9617ac1f9503da0ae28bc225903c8f9f20a43e78826a3bf05f44f751dd88723fc251ad1990f61127624e8a3494b700a452d51d98916476288dcf950f9a446a8edc3b31a6947667ba86230542006c00e845f018204f47d151d7807210fc04550d5874e0a9a423ced502b2435442380010f6e444a80fc4c70a3d189601c901d08021adc312480387ca00444014fcb82f23f2a50cc51907ce407a3e7c7cf1dae286285ac7bb103a42d2312c6250b91024e0c68092a3ab1eac0088f52a3a706742b74a5d890e2972811c5952045474682b90411eb546ee0a98fa6a167013c85942298452169c2f251a382fa43b23e9c0a10f6a1ecc2b88845088f111c317415f85b6057c3e987f0a26b06d489a519d862a0b72635c15118d5457e275915ea31b0f94230912ea2bb02fc1d380bca2af054c051515382a2028a24ec42d08de445a080c49d020203b2768c0431da145360738af4a28f0e7c1cc86f690af10ec42b512580b6121420e4f4988ea3d227e2c4871f89447630b8467225d0b5603f917282c70b4416a8162a21f010c880c4371ded43fe142919ca1e70b4416a818902c7058c09f4fa9891608547d480c0939f00c4081809f029245724e3c6310b9d27061d688d0912327044e38353139d039e335889101cd439e2188036a07f20a48a988269f63109401b4abb805210dc52d4ab99f6e051a17fc2fd05f60bc417f8aba955300d481f42d385a60b447d8489184c22aa2285d0ff0f5908b604f87b1102a10c48c040e78cba2ae2072c4672101003e285817f0afa11c4014822d0c56052c00780e701ca3e9c3d687b30f5e3b4c42490f30fae20a487391550aba1b940e18f3507121d9439e842d112220f426150978536122c30b8646a07f0b4c16a83e7207d413e027847c9ef70c441a68f5f10a93d163518bf69dcb029c0bc4ebd886601ba09cc15b027116962d285e295c31ae434a4a73886a01ba51ec4c710cd1cce3768732946b00b4214809f0f5e28d21e7c3cf0f3111e612f865508f22f92433c0eb23a914ce194886688f31954299847900fe099c3278ba688f31954299840900fe11e48a3806f04e6355223cc6550a6611e469c90150c9e355223cc65519fa354423c8a3d222929be2d5910e8a6714cc32a8d0c8d2312cc2cb87230d22443c287904e88f3012423c4533879a14ca4cfc61d210d14ce32a85328c73411c847871a8a6701fc5a744578676051a0fcc02b03f10f36015823714e50b9e37f909683f3027c3d887a9153104e63818532819b1ad4173407f84b601fc0668ebd157d047e01c843f1e890336066807f1dca112c13086830cee17247e640cd80fe2b8432a8af680ff2b840278ebd00fe033423e8b04819b115c08f8457019a013c01c828f027207e421f83cc88af01fc5708ebd1a8101fe03f804f08ae11f61f280391ef5115e5708af515c219441308b00879b3b94225840308020984820422d8a1605fc0a5809508fa18ac051800f0f5a212488086390ab907de01780a280ff267c03f804f223a033475e8ee5051e115c05d8a6f0312416c00a825904ba3fa41638689079a1784892418f807210fc810411f819a455c01c83e5009e447475e828f017629bc0c781890112047c0fb8025045a03b434785e0933f097c32a8be5019a46348ab8d4519fa46342eb828f019a013c05f844b0176455c01c8ebd087e4034201914d132e29ec0cd8173133d458e01c843f22c5463632a8ae11a71458e08e808a95c3097c5704abb95762ae418650358b0615d46084ae195c23af45f6865517c93abe0ac91ba95c30984570806f1d7a3aba816c1210b3a40b2672cce502a205746754feb829633ba575caeb214533fe0ac8cfe9d5f08fc6aa4e898caa38ba719c6551a29385e8d187b099f719543338e3295c30a3c2138431019a3af489e8e890c9e0984743471b8e362b82659c5831d5d321e2c28e9c932f05646a847bd990e322c0ab8cb284871eec3de88130f5240ac1f94037a3a2474c121806f0062026c04f87ad0f62206c40a83f3230200dc6898d550bd6152c70b8dcb02f2265c21e91d719f5385e06b8121206a3fac21e80410062027c3d7882901ee15cc8ed4037a3a647440378e170062027c3d8881507e616ac3d68ed700de035c090859923b200dc12090351fd6463421e804123b62c847438fd722c643b28edc031013e1ec440a83f30f5a206c76b806f08ea199c05785eb02f6152c8168e98a3b300c404f87b1102a46040378d12a3af00c43d8881507e61eb440d91210bd6152c7464e1784b6385a4cbc9970582473e30089f4a12f0ec41af4e5982b2) (q (ReplayFast.packedGroup 6 0x24f238cc7190e563f02417c02d21f101b621b806c8dbb11bc216910a849f0c04179824e8ceb00c43978edd0c69168634f86dd0b4219d2057c475015e20bc76f4da3887e06462c98190866b15d428383349aeb122c7e9900e97ef121c40891f1081d08ee11d82c697af0a848cb4ab9868a0a3455c42138dbe084a5e5c37907b1103e2128811102a103c415857322892c8e7819124961302dc42047298cd633f2171c6b505c516362c6872895cf45740d34ad9805a40dc8c44ad580be177c20e4a9f8b5641b241cc4871dfd090e219802d048501ae0248f9b00d51d6e7d1825d1d91021e29281b70eb6021a34dc35b0e110dae1cc878b06d60f62175c69b05d620e435f40738eee01ca543c3311e8d291e1cf8fec80e301c40704073863a06fc79b8072874f0e9c8b84a45892212aa510d0291e4e12b228bc5170ad119be3378673095104560798114942b1abc5e54a0d826602e40d24a0586ea2aaa4fec0f1036e12b2089c0f3022527d6079849109863ca4089437186e243d2384c6a105b61fc43d08835111212a4339870893cb0f4c81149e38c6a09cc2e649dd8852223a4edca8d15522c224e5c1891ea1272637c8fb4938b0b4c43f49ab8b223e1a4d0c14b02fa263a169c2d301ce2c8c130864f05fd266627584e50f31265e0738ab0911b22347cf487f81ce2b9a2fcc5f912f51ff64e2834d13951f262b383a9020a1d4434584d28e170e5407887f480d3010c23a809f14b601a483e405380a6023236dcdc31b46370233bc3e907ca11342a384ba8c0b1bdc7e0453387360af41ee43f5873e1e0c1ee435d8f920d745f34397829e477a03ac37300e90d765ec814f17ad0cfe7578a9e8653038416a80dc8643197472742e98cba2e1a038c0dd00e2030a119c99719f9082e5988237182d050e543899880fb35840a98bee80eb01d41078ad880eb0ddc194920900fa0ca4502807506020f540ee835d13920ca4502807506020f540ee835d0c1626ba043c6db0aa60e5c1fa407d810e0ca4502807506020f5403e83d70eaa072c0ee81430a561a841aa86df027e221443f88730ff6084c1058a05065201d418083d5039607744d5421387260cfa105cd7500e60ba47ae812b134d050e1948a0500ea0c041ea81dd137a2814194807506020f540ee82e30d72278c30289e4810f0ca4502807506020f540ee8d3713ba0ca4502807506020f540f08d3703ba276c03e8329140a01d418083d70eaa0f540e5835d1a6e14a40438a15148e0e4c09583550dbe3d743fe888905c61a5c09f408780fa14a41948a0500ea0c041eb875507aa072c1ae8d370d32021c1908605028604fc44288730d7d050e69b832921d2291209fc35517ed021e5068a21072604ac1aa86df0e162fda03ec32924123dc41948a0500ea0c041ea81d503ba08ca03ac329241204fc0a18ad50a6627f4502867706520924782807d00ea021c109820b11a6268430188df0049268646d802491a7234c0124677828614cc4fe813f140a3dc433b89f50466020c0ee80e08eaf268c4d28757134127f60ea817093f327e42fe89fc941318045044d75864201ca501c9f90c1a280a33bc6770c0e422233bca090c1e27e20a1c677073a28141ae8d371aea114422e814303aa0e041ed8ad9217a09940bc4da38af215d46df49f593ea280a6bad0a506ba3e2456c413f95b20ca48748a05027e07841ed878d041e13cc3f341559b4634cc0ad81551ae9368e6998de9029a368a299c26515b104fe0a48677073a42941ae8533027e050c00f8fb68a6705242998ad904ca2bb2543c149150e46527f7cfef1a6119de1948676a14b0ca41cd8677a14a19dc1714ad586522b52672c44d08b2150a576cce515da2f7a6b8cd711a590bae2aa82ea8b9746f420d84830b95482e36386c90f1d482635782e2a40b0f942e351cb8bee28a28d9c3e70bc942561948126952316ac2fe8a9095db33945eb815517cd281612d8ad893eb27d43028a0495ab0b8c33e80ec95a3008c12c4a91921218044bd435d86ba2b624acc52b0a522562545c02921292a1e295852913b50d76194839906ba096c1ea47d38e061f4a3ffc7ff150e2a440ad8a8a8fff1ffc576815715a91ffe0ac815d15a10a4e21891208177016414980ba86bb07540ee81e1067634dc1d582d70a660ddc132826704b646cc902835d2396057469086651aa10d761ae87ff014146ce8d99204933346544cd85251331481e6278665185d481668c8fab1a6546ce5f38beb0e0646564d189dd0a4e277a86ac22501724352034c7b10f521eb476b80688123048421f8090945700a4515501389aa1e3a7dec6fd1f793c460ce8f0088d300ec23490128ad711fc2b54ef3805a46ca401c4751022205476b881b105643b407d8551091d1ca6233850d0e461ca42a384a102920f822d2c4810f5610e4401805f0b4a2b1a209c225054d08262458ef28323048420b8245047a08240cb81912152129475d4209882e048406b919503da3f5c1e0808b08263aea100c6551c7d001610480050401217633c8f108d1f1a3c344851e888f210c42e8446a407158c0d34f0d9e1a0b1a900d2011b7216d46e952018b6216cc6d8403f830600fa767c043005a3b3a8ffd0ed105e45128fec617090e421a8fdc623231947e62318f5aa3ef12f48fac47f02b215aa8f9c40f23e3117451247f3864e) (ReplayFast.packedGroup 6 0x349c73686551d02114c22d83eb002e00741f3905b1e960aca207c3e7189a11642298803081e318a159c2b30c8d18961f283e70c4a1a04731842d1731189600b801d20a917c61f283e71466448a2e1c3e50b4216ee3358e6c8b430fac00b801d07ce168482d8f4b115a17ac2f988ab16b222ba2d0c3e507ce1a04891412d801a00247698ed7025910d611b84351019151607983231e7a1afa27cc2f71ead130e228862484371184259821a896f144c07244ad852221ea255c02102820db40a343638b7617042e18362825b05f4096449f9ac215ec6ad44498cd60f163338d2683f7199c621411983f604640ab815b17cd0e9e79b8f250c850dde3338e7486eb195474743738caa2eba1b4c0110026131c24f845508350d1e7a0908e867b1b1c27c43379dba118c20142ed8b9a09cc2e342dd86021d242f142c989160a847da423d81a60b24122823d2006458a16cc43f00723c9c2318125096e12c480e845521b20d1c8f68fe6859300e421f9190849f1b9c354877b0e61045e3b6811684630e6c15e81fc83530c8c34e81a883fb07747df41fb99ee2f620e5c6ed0e6d06ce35585c6827f0bcc17a82f105f20bdc8384119823234bc5ef8c38823333dc60441138a3212248e9411186ae0b6c3f887ed0f3e201c176811081fb3d7c1dc40ef8922044c41984aa80eb03bc54381b3147e01d408c813f13b21e24531875501fa0cc416181cb07aa28c418083991486092435181fb04220b6452f87a111121c1a0d9c119027e276407e8bbf0586083c0e58a3080eb04fc03a89ed062a0c7c51f8a31041e2efa09fc13f06e628fa09fc07513da0c5409f4119869603f4198824f0f12298c08c8a3f06a6290c1cc906d07a904661a58a1481fb03bc543807513da27640e68a1301e2075c50381af0f120f2c53180fd147e2efc10c820f14be180451840fd862a1a8c1ad8f2a81f30dd47994075823213d452c81fd147e281403a8a0701f203f4509856d14ae15440d984ef14a60ddc29385451bcd07f627a8a59046228c418982c9066e1e2409f8a631f7e1a8c3aa831309c613bc52b8a530922149425487090d3620c441b8353140e3c5c3d08a431b920b7450981fb03fa44cc52f826110b90cde164823114620c4c27a8a59066213bc1ec84e314a60d2c52b86a705b61fc441a8d6b078a281c292837d14c50b261188a31062613d452c839b073a0e6451d8a131486088427784e32176294c52b8dc90d8a1fe2118c231049f03bc5434231866208c44ec8081058a093c1ea42318f12298c351875509ea296427184ef14ae294c2488525095220d44438f4506ce290a115c789150d072e8448d18823307744ec41178a4a1902077c6ab14be1abc51f86ad14a61aa453186790da21b4c08b89ed0232292c077834b06a60d6c5218a07073244cc1ec90a5142606bc51890bb03fa288208cc6af147e045c4f683150d5a294c36882c90d56297c3548a6304620d6489c87eb0fe21e8478b88350892137452c85250ee21c2208bc6ad14a6045c50986a914c613d452c852509c6295c34b90bb0231045e36886d30d5e28fc3568a530d2e045c1158a4b073a072c32583dd06960b6c189902884571ab452981170d52298c3578a3f0d2e0c4489b411781f2138c52b84910d52298c27a8a590a4a1b4c3558a5f0d5e28fc34b867f0d8e1fac3f887a10ff620d44448d6b094e281c19b8117147608ac1d38a610be228c219bc6d10d5e28fc3548a63073a0e8c5258a43066e3d1208bc6d10d56297c3578a3f0d52298c08b8a4b06b20cdc2d88640822f192c1a58369067903be0778a3b0d5e28fc16486ab14be298c35089ed062a0b6c3f587f10f423c5c3cf8835111212b422484dd14b2149408b866f0b621c32224c9ed0d4212844a8895314ae13ec362849101e61b3c26183c50ae6168423b850708921572256cf170d5e28fc18a82c90cf63dc44fe8a6114b2137452b86c510b21c2c204821f0bc908c67968a3f062a0b2485d838d036a12b452986ad09ce135c36b8a5914ae28c436285510ce2298c1ac8771226a1f1c404823105dd19c6338834b06ae0d345038a430a7e1cca256cf2d147e0c543538a21095a1f143f682db22720d345318a430d523cec7b98a310c6207f452f50bb81e203d44f684e314ad03be7968a3f0d8e0e6c1988a870cfe1ab43558a53217628c415c822507ba0c341249111035e03bc0fd8a2113d942ee3008a5e866f0cdc27a8f1f14b21dc4531487390e63d127fcc52b0d350dc63188ff8826704cc1d18370867b0cf452150a5865a0afc1eb508986620f541cd82ab147541b616189d89a370cb415f83d4827f1d543c6878914b2298c351834b06f20d9c5038a430a5204fc44287ef1a3540de1c583b4864b0c941b983d4a05328c416289d8a04712cc2a241a983520b6a7dbc6ad150d3ed685d80c29f370c5468d4f898a5633aa7b8c6c31ee13e1e33c8a869ee3088c3854ee383ba3b8a439c88510e606aa7aec69d1e5508ae365822b06193cde321822b0c912f7e0ad8bde9e531d1c82584e10f2d3c9e23184009e0b08a42f283eb0049129636684a497f7096c133917290f73e8c12e887a874f08941d3459b8b362fea396c43d0bb62a12257c1070e5a12bc38d44198d9a1b2c20c4d7f8cd635fa0afc52702bd3b7687791fc9d5f109c84c4e4f8e221c747e0472b8ed2))) (q (q (ReplayFast.packedGroup 6 0x238446f876b11b11cbe2b18f208bf301ac2fc83e50e55127e548849e8e57196c3338e688e3724fc03583e706fe3cbc3b6893b126e102c26e89348e1b116c22683eb07ca18d413e86a28c1f0dec1eb46078c0e183c4bd470b87d60f9c4bc8f4b12091c1e4c085fd12f117e6035826107ca19a43338e368bdf1b243738fc08bdb17b42fc89488bdb17bc2f646d78a4a2362367c3e507ce021422045d787ca0f9c71f85d71c691a8e35585cc8d3b13dc04445ed8bda253234dc45b089a0fac1f28fc10dce278a340c45b089a3c7c7a386ab0c6919ee178867f1e8d19c64a6866f8c1623fa32cd18b160d17ee4c185fb1215189622d84590662451c1ec44ab893a25cc3b48974893b1db43b98986881f251c3b6894e86ff0dbc395893e86df1dd43b78986821b1dd44b9407d83023b62035c40f17de01f4035838302190b6e7a588ac80d701f40358459004205141b7810d8cf6189408684251ab10436312810d0cde0b5405287b1102a00c422d844d0d3904365ab807d0cde01ac255867b0c4a02943d88815006210a41f98fcf1acd01ae035867b0cde196431280a50f5e20a403e845b089a367c24e90a3084a2d8c6d2867505a901ae035866f00fa19c431280a50f62205425089e107ce1a02035c659029619ec337862500fa103c035869b1ac21a8c16d80e1021a356216dc34b112a22941c1837f06f20db4458889d1142227c35083111e8a22143f782da8d4719ec3378625014a1ebc414807d08b2113435183830a8215cc8a28d588d47116422685490e5e0b5234ed0c707e51a6e5758d5889570674255467b87ce353a338c07f04d645ca337c62500fa116422683eb07d20f9c3378b15162e332474584750ce23a4438d867b1ece15cc1f8467b87ce19bc74584310c4919c61f3866f19923a2c32c82930c4919be3378625014a1ec440a807d04d634a466f466f8cb2189405287b1102a1eb476b803100fa42c4876817b095609ac6948daa89571164255465980d60f9c6ed8625014a1ec440a86591a5237d232cc26b00f918961f28d428b8717cc2fb89088b7717ac49d45a193f610b67fb8ffc85573d2c32340b3844e17a203ecd35081e0f941f38d5901ce02cc03e82ab189a398c6648157085a4484081806f0b56170a216c3e707ca10c473142ab9ab202cc207807d0b76349c69a83e50556310c65f815701421eb43d7842b07ca116c229842c8557103c03e82ab04c2197463342ab884a039c22d83eb08a6055c5758fb10c96040c66a8aa321a101f6207806b07ca0f9c60a8ddb1bae01f4636803123c20292059c06b1ab20f9405982ab1bae02943d6881b0b4201ac1f38ddb08b6114c03f847916d237dc312904885573564059806b081e34d41f3815701421ecc3d787d71052043469383db075a2284070866f0cb20aac05c88e70ce245141508e9a8ce312340db8931010622da155c3ad1142007422982aa8cdf0f946ac80b300d6103c69a81570142043469383db075a228407087b30fae007422986591d020a84155c0c3121e05ec1558fd111fa12340428930821b02843d6881b08b60f9422983e700fe04347318b992256412474086258ba6403a086c0a10f6220541f380310d020fcc03785ab01421ebc41487b3108a116c22683e7021a160c57590d720c23a62086c0e70b861274540810c8b87116c1f5845307ce2c5c74c90751d21043622d83eb08a62eec83a8bb0816701ac2078d5908b60f9400e845307ce310c60a8c4d08de10942e1807f22562ce4634802d1f2a0a6c0b680c3201e19242e987c920922074410881f10261ce441589eb07e602cc8a2910b1e6a1a9408681c1107624d22e1c5a11ab116ee69a840f00d60aa41d683db01ba2282207c40f1ab112be48d8353124d127e482860b12f5103e335825f1a4d0ace226801706f202a203ec06b07ca0f9c6ed84251bad01ae1f382b300d601f4207868101a2315c2128c4c881f103c69382b307ca0f9c24f80d1088212bc13f824b0c4a08d447f44af881e349c3358fc8893f103c693807d0cd6315a207c07d00d60acc1f380d501ae033c62b868116722f54207802d07e600b42d8843518ce09cc613407d80d60acc1f385bb00fa035c24f8ba1133a096c70d449f893e0f9c159807d01ae16ec03586810062116c2298655095e424c5de8a2510223eea257c3e507ce0acc03e80d70b7601ac340844108b60fac22988ff1e960aec4a586470bd62b645de449f87ce0acc03e80d70b7602ac0358681006e2ea44ce82731c4501f66ac85c30b7601ac22c844d0c9619bc0a484a100fa34d455391ac80fb01ac2dd85c30c96052433784a101362b04561844d07d6127c679807d0b3212ba24fc06b056611642268021028240ec0bd81cf1ace47fc88f8575093d19be2128f548c97109401891ee8b870f9c2d08e8a8b770f9c6a785bb1a4e2fec2e186258cd6388a2e1c3e700d60acc2e180cb0d0216ec8b98d270062116c1f5801d08a63bac5d48a8114fe45fc23785ab0cb23d9483a8bbd1f222eda2e1c5bb1a4e19ac66645bb97f601ac15983e701ae033c5a48cc91942012484145a18cd6349a035c3e500d616ec693406b87ca39b415980d501ae033c6218b99197e096c0358e12885b289485a8e8080d70f9c1f28e63085a00a422d84530caa08dc0358e8085670f942d08e6d0c4a448c1f285a10b86) (ReplayFast.packedGroup 6 0x2fc3c188af030a116c1f5845307ce0aaa0c2c31701670fac1f380b2817f22c4032862508b6008c00b801d08a60084450889b055a02fc0c2838b01861e0432388ad171a18f4725857d1ca50e2e44d82ad0716116c1f5845307ce22bc155831d0ea6227c38788ab10ea0c5e2f988ac830b228415689c500ca1b241f583e9030902fe44d88a1055a271445880650d920fac1f480bf030b1d1c3a186950b22228415680650c4a11642268023002e00740108799171a030c35688ad0a82229431e85251ca102fe44d88a1055a0194229801d017e189422d8459089a008c00b8021030a0c5c5c680c30c8e22b43a9863d113e392c72983510aea34640b78e50862f1674032418598da18946e183e51b760f9c6de8459089a008c00b801d004236fc21288a3030a1e645c684eb0a821b6a0c2c3e71b7a0f946dd842511461d542b9878109ca13cc8ff88af114a224c0c280c683eb0c5c0fa81aa820b0fa41f3810509a50c8e19186be8e5b39842158e6a8e3717b4385894b0c06260237ec023002e007401088a1171a070444946af86de0fa41f3810509a616448b5436f86de019449f469d80ca1d644c5468d84220fd2340c6790e9d18962f883e707d618947a588ad048217cc2f588af07ea22aa316c3890e1d189630288af011b17c400b801d011918163058898811b1a7404645cb8aa225b22cdc63d1309152631d891289530d641a88918893b24ac7bd892088530e241a883b4881f23ec1ac88fc881717dc4bc43f587d60f9435141d98c1607621f9c60b11bd0f661cf8604877f15cc3b3412d829604b20b7c16f0b350e760e28a0c872701542e5436580620fca1aac4830e59084e1aa821286670cc41fa43138b16220215fc2bb21a908ae354822a856b120c56a42b3873e3c52032c6f900c9087e2418fda83c346dc19941df88f63d320edc42723c1049621f81248363056c89d410f80ca0dbc49f810f057a22c2087c06b00ca25d424e845b08a60f9c3238f2f12fa030c300890a81870fac1f38f4a812705141ae406580d61da40324075836204ac671406580ca01ac3ac807501860e7c049810f07ba0bd419681d987d60f9c2e185e51301043e03a88af05860192061c769131101d608484e700ca0cc436380930eb217e403a862507b20bec1cf8fc10d5613c441a4075821213c408484e700ca1d642fc83e701860d9403a883512c624945ac8f2f09ba13d4486898512da2314189840a81870194198809307ea030c3b580a70565030e049806502120cc41fa85f904ee07640ed84e701861fac08740c3812601941988109003a114c29980d901863e1c41041db802e007440f41d989ce17e45ac82c5021f22ac45183ef114904260328fb701260194198806b0eb220ec1fa839f07b209dc22c844d0a821db4084895917962362084c65b1ab901961b7806b021e1fbc1b7810912360194278893080cb0dbc26e893509ce24cc2fc83ef12722d6438d88fd09ea0c4c45b806513e907460c18ce282133cb43f7409386de024c0358109021f1db449b410986de024c0ec809306de1d8427389330d42137449a81af0bf2116422688d10a9214ac0ef893309220f9c45b8d47095220dc27887cb126210a408740938ec21164226809309ce076c0f18549056a0744084868d0b263c1a0e8c759116504261df834b03b6008427381e103c6074419886c7003a1374084830d043e0d9c44f8f2d004211640a082bf11ca233448f812b1f110afe165802108b205041c9839d0a5622ec47582bf12ad0e76675812b112d0e4e16588c7116a235c15fc393062a03c47cd86c51dc10ad60ed8021002e11340f180a908b207440a0857315da1e82049c7610eb211641f4845307ce024c18182fb073e0e741cc8605077e25dc49788f70ade1abc269892512da0d4c8f141d587ca0fa43e3409381261d8419883d708b211341bc85470ee20cc40358a870d021aac3b688d912de25643168d5c8127116c15a8ad100d61d6441d83c70bf211641f28017003a00841f38ec91e42024c0c6826102820b0c15f81d501121bf4220840e90771db44bb46fd8dfa1c0437f8bad08523a3237ecd331a5a1bf421284331739203622c844d0a8205da0ecc1d911411d863b0876900d51e863d081db03c622523d0c023002e007401088d903ae2e323b0c06b06de24f43d084aa8eb301ac3b087588f43078c457460588b6116418283990c091d663ae8759130d1d8639d806b0ec21e84273880d06ca20ec49185f907ce137427884f512d6253c46183ef062a25f45ac8f2f1216102c4c14365859e0d9241dc75900d5102e032840b13e920363ac89608f431d643b1897486cb1b1c22d84590d5e3f0437b836514291d861b7880d00d50dbe1b787a107ce1d845ac8f2f121617dc4c147618f4217e4035897d0ec213c44a783ef09ce258241ac95512fe0fbc4b1483387ca0f9c519482187523dba40fc4f5011d20363ac893e8ecf1d9c3b189408ff31d9c49b47f18d5219ee33d85ee8ec31dbc3bc89748ebf1d843af472f88b200840a2872f0281077e0ef88a08fdf0dfc03547eb87d60f940d947678ef21d944bb410d8ef204323b0c76712ee1d844b947678eee1d9c4c4436f86de01aa3e4c6b90b9d1f1e35684ba8f8b0fac90247a18ede01aa3b8c4590d5a19da1cdc45b08a60e6c8b0476b889a005c16180a88e67)) (q (ReplayFast.packedGroup 6 0x1ac0d582d105e2271449483dd07ae19b40e681d702c62b2c474812b11a5084e12788fe837f06a44aa8185128e1d8c0358789037e19c20fec3eb07ce18dc31d8ec3129506fe3b1806b0f120b3a0d5c77f0bde01ac3548773129906a617582e1129e01940d58783129a1a641cf875500e606a40fe88b9064621bc3fd821307aa0bd419681bf03b1084e03984590046005c00e8021039a075c47488d30282084c7648928837f0fac1f483e705ee0bd426987470bd106a64a7806503561e0c4a6839f0eaa0f2c0df81a9117106fe4a7806503561e0c1cf81be85c3253c03281ab0f0606141cf82e1037f06fc33842eb858601ca170c94f00ca1e0c28041a986960c940d4891c837f01cc162808103ba3efc070828122e506ae0df81ab11fd06fe4a78065030a06fc3c741cb869a1fcc48e4185830a072c167c94d049f0fac1f385f31e96252a0e5c185037f030c4a5868d0bd625220c2c8ff0cde25340c2894f00ca1e040d5c2ab0bee252a0c2c66f129a01cc22d80230f0e01ac3f889550eca24c40f183310a660dac12c40b3938a0aa41ee40a98046005c00e802109d222e40dd839b11a502364af894d07de25ea044c3eb07ce19fc358863d057101ce044806b00e602cc04688a101521dd476688af112e1aa427a85ef11260bec0da91310b262a92099c2110b9d02fe10889c68153022403580b311421d944594089815217cc04440a980e602343c388ae811301cc046877d055622b2039c0b3114201cc0468023002e00740108b8d0ec201ac3918073011a02fc29f88a507d60fa4035871f0e26022444e831101520d3444f82d102660e4434a889711661b3436388a705d622ba054c08d00e61c4c38f8727015102fe039808d08b2113444a85430d66061403587270e261c8c044889d06ae02a63b88d331f562712044c08d00e61c4c38f872707d60fa4167869505f20b8a039c073017e008c0108017003a2e3405988a1089a02a4046877900d646dc0d5889d07021fcc04441ab816622843bc806b011a005c22680a90706072c0d586a9037d072e0468017089a02a41c1860f069a0efa0dfc0b3114202341f583e9138a346434a834d0dda227a05fc0b31142023400b844d00e602a41c182a904e209e40df8bbf0e6a093c354889d0eaa22cc0e58737071e227c36c85b680e702cc04683eb07d201cc15488a1037e1b1c354818500d61dec45989c5071e1a5472787150db21bb444f85b7113a0cac17080bf048217c20dfc0230042005c00e8b8d01662284154808d115e1ddc03581ab113a0b3c35a85ef0f2d06ae05988a1115e0c743bb808d035621e47988ec510aa225c44f8133112a06fc1ab83b886e334b41b883b88b6f0d3442a8d2d06e334cc4028651111501ce05988a10166061403591b700e602341c183711a320efe69686651a66039c7274371811a01cc059818500d646dc1df85b71c9e02341c1889f0dda072c1b886a9115617f4457460f913e0954156889a8b6f0b4444f43bf8166061403591b7011a0d341df8e4f059e22721dfc08d069a22743f980bf817e226430088aa83eb0e3c1c4892e821b043449b8773127906163b088a882530efc3fc4073816602341f280730dfa07bc0948755030a1a5c39086b10d521ad438e811911b6237c4668cf91a0216dc0fa4185825202cc03986fd03de2b4c046845908a617bc45488951166183c0c28f9d15ad183e1f583e90e2a183c34a412991521d840354073825202340118017003a00845c6876100d61c940398759938a0bfc0afc665156101ce0118021002e00745c6815f0ec201ac05988a1112a0d2c04683eb07d21c542f786c7116622bc1c780730eb222923b0c0b30ef222820afc0b31142023439086a900d61ddc45741298166023422c8023002e007401087610252434c84288a1112a2e340df8767113a0c441ab87710d2e1acc0af88a48ee3008c0108017003a2e34046845907d60fa422985ef0d2a22cc7ce81851a611d9e0118021002e00745c6808d08b20fac1f484531a6e1ad445285ef0d2a149c4598f9d030a2c9a3b0caed11291d7657688d48eb30f941f484ba8e1f0be418283d48c1f116401086ed0e2605145f846058ec61d744b94089811217c22a2c6b30bdd0e6e1f283e90a7e12ea15cc3eb07d21d4c24f86cb05561ac478d42b38eba1dcc4bb42ab87d60f9c38385e081670234159839f05561b9c36480b3045e0fac1f482b90d2a1ac4354849e8573023417889c50552183a159c2ab00d60234459875d045622ba155c0b3011a1e2430588ae830b151438740b3811a226415582b3016622cc45682b90f12061215cc08d00d61d7479d88ae85572264383839b05560cb4046877f0c1d0aae22d83eb08a60f9c15c82aa8b3718fc2cd430986120bf472745458a9a153c08288a6817f08642a2408d817e023445740bf817e18121f9c3f31191103e207890a8ea7170c483860b130107660ec85c3120d1c3e2a988968e0f116c00b801d08a600841f38f371e0a190a046c0bf011918f67a586248a8b0fac1f287c8895f0fac1f482cf15c112a645b893d0a8a24d216dc4a9095d02fe1f583e7017e1a3445785f305b50c5e36386c90f2102fe05f822511560c5c2f588ac8c4b1c1c1c5c5eb0be625ea18bc3eb236502fe229845b017e192405988ad0bd622ac34681858be622ba05fc8b100ca) (ReplayFast.packedGroup 6 0x2fc12d8328817f116422985690e0e108c03983e7038a0d4c05f8c61179e30c41438c4682db0ae408b8155021a05bc1278073065602140b680b3177e0c44039845b00460acc182416f85a21bb418c416d870602ca0aac0b306fa01cc0eb815505520f6c387816d036a0a0c727416d80e602cc0eb81550552029c194415581660df403981d7138a0bac1ed870f1c9e45ca059c2b9022e01cc0aa810d058602cc8b9415581661d640b686c7016605bc22c83eb07d2008418c87150dda1c4c0a281f502aa197410941f584aa05b418c86ed0db20fa436383eb0e2a1e243aa80b3022e238c46888cf03ea45cc15482710b6e2efc466425586321b1c0b6816f056d05b60b782b9022e01cc035816d0251058e46c88bd037624da059c16f0572045c0b182e300d602cc12a812885c71b1c0b784590e461c943c48e4f138a434c56980e704262704696416382de0ae408b807308b61164229810d02c601ac3918725036a0a0c72786cd1f3a462c387876b057a1ffc46588e311b2235c31f854f16590a0e17889c505520f520b7c3e507ce093c039816f04570344220416f8572093c1158ce509d601cc11582b9069e035c127811708b211341ab816300d605bc12781170572058c035872300e6021467286b3002e0d6c17c832505c60a0a1adcfc10e26058c035435780e6021417f434f8656093a115c2b9022e093c039834f00d608ac0ee84f70ebd08ae15c8117069e0d5c0f4806b0456058a1abc06b00e60734094434f8572045c127807308b61164229834f06a645cc388872506ae04340e6856f132e393c36686cb231602fc7f78b2d11c618ec46e4357932e0c621a9c07307ca0f9c06b8440869f01cc22c802121a605140a086ed039a0c64086434b8d9e01ca15cc3e5049e0f9c220824f00e6021427882ff05710cae1f283e70881057e0af89c4864b1ac41f583e50c62171a18cc6c70d523f020b6c37b02d90c461f583e50b110c1603980170706029c14142e185c223341a7891885c30d5c1a688ce822f093c03986cf05c20bfc08b849e85ff005c00e802107ce0bf417dcf0503b10b86354877b0cf50b3e22c84530e8615a215bc07308b6008c72786ed06520ace15b8258816701ac22c89c50166039c56990d315960ecc468814d029634b41408a8c84ab1b1c38c826107b5093e044824787ce2872109cd891a5907f6490895f130e3fe446f41cb9212242c47d89011192286c7fc41bf91920abc46841b5860a0bec72741b385f60f62038c07101120aac30485f5130102ce17882fb016506a61d1825882c718141598988821b04343cb806a81fb0fac1f386070bda1c6c3858f4b0c06242205fc08d12ee172c47b408d811a23bc2a788ec811b154c2aa896480e30224038808d01fa01c422d844d017e18d48b980bf095601ac175879881fb03f40398017003a13a40b182c1011d058e419808881fb01c405f845b089a058a05fc071011202fc2a2808d8c120232038c0890c1201c205fc08907ce21aa038c071022e271415482fb05e2022407e806b017e24f41eb834b035102fe35883eb07ca0abc05f890883532714336866305fe04ce1358d2c81fb045c168892b0d921b9c25789210d620fac1f2877d0efe25cc49e848d055e0d3469689090e4a04ca038c08907d60f941f481a905ae01c40df81cb01fa06ac4af86b707220e1429e84ba81fb022403881bf01fa182449e40fd8352022403881bf039606cc1bf81fd0c120c44353834b01fa23047af807303aa0ed448a838d11e6158c0e440fd86221a9c16b807322721fb438480fd093a201c29581b503aa237c47989150ac60e720fec089035201c40df81cb03660dfc03982a9055a0abc3048915121208941088213118207f479191388427020412341fd89420d2c460913511e61abc27f41d5855a40da0e5c089035201c40d981bf0c1224f41ac8d2d084a0f9c69541bf8f0a01940d940758f0a019403981e3073e0b0c58f83671dc613e4470872f125a230c03a920311e901c60448071036718244c34071811201c4304897280e312ac0358799073e114c0d4808900e6005c00e848d035606cc696835b06a6237c49581d7014e1bcc12a82c31a3603848998071011d06ce24684ab00d61e6422c844d06f2151c46f85291aa1061622c8184835306a449081ab8c1202220d4c3eb07ca1ae410c85cc830b1adc33b412b8a4212ea08bc6b10bdd02260958931030a251c039845b08a61de403580890f2a25541c78117055e0ab447f8911018607f412a87f30c8624a448e82bf0dc6072c18888e90e7a06e463a4117830a251c09589310ef201ac04487950f2e1aa44aa838f236e0fac1f489c51c9e1c5434a86d90dda24a42db891d022e25240d48371039606fa0d4c1c1155622e208bc6a90f8902260958185128e24c43bc806b08b611341f583e90112253c3cc81a9035618a431a868d0d5623fc1c8831912520d442148807109e045c32089430a4207520d5c12b030a251c498877900d602243cc83eb07ca06cc4a481ab037f180447f41ab818617ac4a541a9811204ac0c2894712621de40358799089a116c15482af11fe1a340b1c63522e502260b1812b126206144a3877900d61dec04485ee82c706144a3812b12621de4035877b129a27141578212825706144a380730046005c00e802103520bac0df839f0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x19403983e505b6045c1c280931cad045e0538172821f113404480650bf202a422c80bf01fa02cc85e860900ca0f940a28973022e399207ec08900ca0f941f38aef08562bd205fc6cd067902ce04480b31f820c6435880fc81670fa403285f907d61c547278453011202a4039845907ca005c00e802107ce19e437686e70e2606ac05986d50f1228cc2e387070556020427d808f021a03e411282bf057615bc0a3824909a60c0c153826501962fc40ba80bf19f1043603283e507ce1cb207cc59b0a92245a040c3e707ca28cc039808100e102ce229808901520194039845b07ca140c0868145131208c432489150c7e39aa054c0650bf2043c05486d10d6e25342fe8948815302cc0358fc107ca0fa4095810f00ca17e43aa83e50db203e4273859d0b2e13a44a68dcf1cca22e4054894f0d320c8c438884f0cba1c12054c0650bf21e2c054893081f301941f280f91cca01941f280d10caa39ca07cc10f128e04a403285f90eaa0fac1f483e70e26253c06880f909de135c2f088b9128a0b3c4a586c501e605bc4aa8783072224c4494831b03820b2c1c48351076e20242ec82ee82df01941f2854f0c7639e207cc10f129e116433b80650bf21d541f583e9129a1e643c780f9072224744398928825302cc03283e507ce2bbc7e08e5b01a21954730410f821e04a20a0c66b1c6904a61f3806507ca05043048aef0166005c00e8e5b1466051435684ef1f82023c094816d8cba397a0a2c48d12e505062158110825301942fc845b089a0fac1f287110c6a08442e640d180ca03442fc411187ca019469c410f80ca17e41f283e909ce165c25d86b701f903463a08706816701941f283e715e202cc2158af68167019422d83e508a61b2c364918b1296255431d8b0680d701941f2914c80cb01cc032834f010a093a032c06b048e022403284f1093d0196059806506de0c5c03583eb07ce1e643ca86d100e217942f082fd0e823f02038c16f025101ae059806506de1d540398459089a0fac1f283e700d60fd42e683df00e21a5c35b86b90f3213cc26d86cf088242f42ce8063095227a4088814104ee0344087414180e63b940a04111816601941b7879900e201cc2ce8459089a42f436781111dca09b408c83f2822301c4059806506de1e64279875509b60f941f380730882018c25489e90d9e0db40e5860b07e6248446081bb0221034603280b306de1d54038879909b613cc1f283e700e6110403184a90b3a116422686cf01a23ebc06e40d1816601941b7875501a201ca087c06b07ea01c41f380730d9e29ec3a940d1814e0a0417081cb055e3462035c10f049e108c059806506de01ac22c844d217a16ac03983eb07ca0fa41f383170f321e442ce84f309b61b3c22082ff00c605142e383910d3609f413f8ee501a1051610c80b300ca0dbc3aa80730d2e170425489e90282029c772826f06510506059806506de1d540e5860b03f9045e4af8525130d043e039824f0d9e13c4059806506de1b443e2842300d6116422690bd0b560fac1f283e900421e54386839105da09fc0688109901a05e40e2814681a300840328459028a2bb40df810317b901ae059806506de26641274065849e043c08b80d1049e01cc03581d701660424032810f0f1e0e7c1f382c306f2346c1ea82f51e4a0762035c06b01a202cc0c2824f022e043e275806a821301ac0598109130e13ac12741098166043c05980c30211034603584e709ca01c2063c39104b101d61bc8ee480d701cc161806b018e03441cf8017003a00841f38b5d07aa0bd419682fa80d70344059807500d5043e305890a80d70de4059806b0127043c4b088e10a4e25d2035c0d10126031c035878300e2108c1e480b308b211342a08141022e0f942d583df020609ec9038c5a8283024c06380b308b211342a083e5004205041ef827b06ba0d9c0a2414181a2031c0358783022d043e4ac86d711a904262f9898280d70e7c059806b09560ccc543810f0d01031e04980b300e6116422681e303ae150406383cb078e01ac032896111c225d42938d5d0cc63482063c07303ae116401081cd02820774059844d03c615040d780d107560424038816d15da1ccc063410980e6075c22c8021039a050476481e30f0604240b1409381a202cc17580930e1a2d72049c44d0166116403982eb0126075c01081cd028207740f18541035e0eac03884ab00d60f2c0b68aed018f3f0c45a80f1018d05b603983e507ce08aa0b1c45900420504226854112c2238449689751e7223d2049c0d1066601c41a5826d01a20ccc1cf80b308b211340b1854108b20fac01083e70ea6179417a83d506f20d9c04983f282c71e1403a83da81a302cc039869d01a21e3403886cf02ab0aac3a940d1849e01cc1f283e701a2020c22040c791be22d406388d481a302cc22c844d0a8203443c7869c81a302cc34e832b010e1b4405982eb06621b1c22d845903660f5438683670dee1d647e040878d3a0eac0398459004203441e581d7039a0504576875d0f423f0c04388b48253102c482408791c6021c470411787d60f9c3128f4b093d02fe4638163036e22d2059c11705720554059812900d502ce0aa82b9236e02cc4cb8e4e81670ae408b8155021a093c039832b010a02cc0a4842302da0aac27080bf020605be30085eb120d02fe03980a705aa) (q (ReplayFast.packedGroup 6 0x9d40b380df1e15045e14d811684fb1b0c362840c84f7004c87e425582f645ea127c3ad23b5091e3df81b08463121c8c58ef1039508ae2189068844f121c0ee40fd81fa3f12059c0b30cba3402059c261016502760bd8285013908960fa851e841315842b28796802f005c1044219802e42ba109c0172115083e00b90ca841b005c7d641fd802e429a0fac0170dd1078e00b912e83bb005c31341d9802e3bba0ebc0171de9075600b820c8397005c22f4025802e00920e4c0170c2e013c2458209054235cc09e8fa30452191a0e0c87d1bd906fe2378f551ece273c250857314dd06ee03f8fb0836f005c88e41b590321edc89641b38cd6301a0d5c66b1b7506168068dba82df19746e94163816e209a0aac61703bd051e32a8dc6828b0d64002412b8a0e15d429741298ba6404208bc6cb2371044681a8c0e821f15448a8410d805610d2084c747074d04168648fb481fb117453340ef8a1a4462068cd270b2e0212063c6911a4d030e32e8dc4816719ac67a40a9a2124062053c15d1ffd024e388906e811f140c0398500811b187412c40898d760c9c1724087844e3c92042c72308ce0fc44e7845d153d020e821901c8103060c23f81531db101d628e8fd480e71adc7f04071894228ba001c04b08f61f4400190b080d7005c86f90a71e41019600b8fed0dde1d42011cf6d19c5008602a8483087a106a00ec43b0539005e00b869700ca01cc00e86290f8a00841558707004625e4038865f0582175a011c01d0b5e005a010c0170d2e008c035801d0c521f1403285f90f061dec4cc8017004225f435289608043005c350869f12b5007603580650bf2008400e877b0e0d007601080170d2e01ac363806508b611341f2801d0c6a2c040688fc0803b01ac03285f908b6114c1f383a70f020072010c06b0d8e01942fc845b089a0f940108e7d160a393c31a80170d2e01ac1fa83630f8900760358325002e1a5c01187c50e1a13ac00e4021804601ac00b8697010201d438684eb09e2007600e808f004101d603283e500e902061f28065229a01ac36385f91c9e01d632a8e68802f01ac03285f9002e01d43bd8789064a24e415585ba80eb01ac01180650bf201cc22c844d01021e342758541003a075c03a4081802e24fc03586c7004601942fc8459089a0fac1f283e907ce13ac27886d109c2150449989370f2a24d4248852507221b142538e5d15f62be449388311f821b7c3d180d10baa178449d4017810e0eac0358023002e1aac3e2870d09d613c40104017804601cc367801700e100861f583e900ca17e43ca8391003a008422c844d0a8201cc0538108803b1164226854100ca0f94049401780d61b1c03285f907d6005c00e802107ce0aac78285e105fa1d04040406b804601942fc875508b611341f283e7020a0214043806b01061b2c04484f30c6a1e4453d84db0e8211047e084af00c6139434b84a913d2023405488c101de257a054c0830d96113422d8105010e18d403285f9010a1e441f3802314f61d04257808909e61d541f2844100c6136c0358fc10d2e12a44f483bd01861afc43c8f310c1623e420781d4811b008c04484db0106030c481860b12d10226043808500ca1e642fc4083810e0214063802300ca17e43aa807307ca0f9c4c0898312761a6418e808912e2110435f8063010621dc45f879f03821bac08a88f10d5e259a044c0c71302021449d831d00ca17e43aa808713061a6401184db12ce1afc4388f3f148a13944ae4087820a01942fc83e5229a393c0448655010d021608280650bf20f9c0428309011a030c792849e811b01cc04682c50ea5023603285f9010a116c3bf84530c86031c4c281050e4a1e2c1f2808d1c9e271432b8b04811b0194039845907ca114c3668f9d0e1e2bf40e6808c810b0414011807308b611341758635010a02cc3a94085810a113408280650bf21e14364845907d60f9400b801d00420f9c2f08f050e820bf47e080a90a82024c047c07303ae023a042c0fd004601cc04281548127024c69d410580ca0f9469f865d022103f6195802281f3077c80c8e3a818f0e2c01180730b860b04059c0851fe902a622d844d0d661adc31a408f80e61164226854100e90226032845b07ca114c32c408780ca0f9457b40818da23f02011c089010203f4011808900ca17e4039845b08b20f9400b801d00420f9c36386d10daa13d426e87810f0e3f0451982ab0e0e1bdc047810d01f2089415f83a11e3101f60ac807c81030fac1f386090bea18344c08f4b1211008e05480650bf202fc07e80b3021e1b447e080230e8a0f643ca402387d60f9c05480bf01fa01942fc810f0da23f0406885e10112043422d802307d2020406380f881030fac1f380a9017e113407e80b300ca17e408786d11f8203442f086d507ca02245198459217a01cc0828795010e0204118408780e60af422d84590dee021c1a183d4820b02a405f844d01fa02cc03285f9021e1b447e080d10daa0f9c1f280891466116485e807307d6005c1f4801d00421e0c1c887430252047427d808f020a0aec0a3841304920994065826302ee083c08b81628253113407e80a9017e01942fc810f0da23f043a183eb07d20e443c183e7016603442f083e5011228cc22c90bd00e6005c00e8021044a023c2fd81210392051c08b8a1501031c342e38080822f) (ReplayFast.packedGroup 6 0x9dc3a38349139903e607a82a901a202c4028842b050e382c5b7804b0cba03cc3338e1302aa383485b90190166209c8c7902c81eb014419140d18cce0144068865d01e610ac07a81bf0e46345a07ac0511a1103ce70781bb16ed0346079866700a210ac237866b01a237e2079c0510cba0c92058ce3300a3424c237842b005e197432a80b101ea042407c804b00a202cc85b91030cce03cc08f843f04c23ab475984c303bd03ce32e814880a303cc07a82e101620424028811f04c210ac32e846f0c460a441118bb31f8a3afa08fc65d04c22eb2028c0e7087e105c122837b00a2006c148811f031e3b2c8dc40f381ea197432a80f304c22ee208ac667177903ce32a80f9157a06bc025810901ea02c4215865d01ce00bc204843f00720dec09080d7082e0644028898d04a2275c36185d90292058479384b10112134c4e189d1062a03cc08a87c30fea0e1c55f818e82c30dec00d80191d6a2cbc040818f1b52062c55c414984c23ac207cc0f5016210ac32e802f0caa11bc07c80b3220605240b08b43175a3d94333857d176244145d5416180fe31e20a4c2b919a503e607a80b10856195423780f90292098432e8409168a033c1a2414988de10ac32a865d016203d408480f905c2098421f80d7024246fc03f8aa1031e047e12e81e481f3039c01780f9168e2ebc42f827f1769042607a80b108de10ac017865d021205240599103023d052607a81491d5e19741308b948293042407a86550242035c0b081491a820984215865d08de188c1118e7703be0c72111c02f04fd07be12e8d32829310ac23790730c96204440a81491dae20ac8769007091d058607a8109016210ac32e811f84c20b2a084c0f5016200bc215846f021202cc881811f00fe2e442da8b510205047e237842b005e02cc8818cb70b6a040c12e87bc821303d4058842b01ce00bc32a846f08120424220811f02c207bc7578b3f10be09fc5c941ef97222d0c2da80cf212e27543e68f2482c310ac5cb8b47175e41cc42f8815215a2ed208fc66b0cba08c42da8222821311bc215802f00fe048406b80f90212199c08f90730b6a2054081882b0292054c0ae848f203215cc0b081ef078e320208fccbf0b3a0f4c0f7814901461ebc414901914ba32e2084ceaf196d03e603f8c7c81eb02c4237842b0cd61974017865501ea042405980f9023e2e0c5c38b8905a22e140aa83c485a300bc237827f8aea3d9208fc655087e00e4090864d2342118c793901d096211bc215866b01ce00bc04f8f650f5a199c2b98ed71036349c2528edb0a96436414285d30e821912084d1031a4103e607a80b1085619ac32e865508120dc489687af1052199c69380f917062e2459e901922ce2e1207cc463023e10fc6558cb1203a406430b8109195903d6058865501ea10ac335802f0cba027c3d7866703b620a46938e3f1c7a38e430e80f881eb11bc215866b005e027c7b287b1102a41cc5be8e39194a160c2ba80b3214238ea058c65d016203d4130900d16a5088e21584091f620f7c03f80cf04fd03d605882a9005e10ac32e8655012a11bc1f1809f1eca1eb43d88ed71036205483982d11db643b407d854b044615441ca80f50baa0a243f187e1107a1304339849310461fda168c2a904c208c2058c65d01624034073866b0cce29c40638b868163195416880b1016610ac02590b7005e197404f866b03b60cf471f40b18caa0b44017842b0cba11bc04f8f650f5a19ac0ed8ed7103638f471f861d21da03ec05885511c750b461be80b3005e10ac2378f650cd615f48b9836305a10df62cc80e7005e027c3d8866b0cce20548b98d2720e61c8c71f8ae316fa329484f83d11eed0dee06b83798242475a1b8ccaf023e2e1a1a2cf511f2e42443e6848b0312006c2564299890e47ca087ced71036043c87641e585320f0409080d71f4617441a2817703c90dbe64e807f16e90db664d807f16e50dae5ba836790be2cea0c7c2a9138a063a1b1c42508de06fc39191c71a4d0d6e2ce89d286af1094170880317ee317a1a9c73b21f50d3e38e86348697212486243439ec6406219ece3b036e38f2058c48700963b5c40d80b121da0a140bd8647082a163a199c1b71c190cc60ae91c88657185c7e2409d80963b5c40d80b1013a43b2038c5ab00e10b965bb82e516e90b6e16d8c30865341641ff4327805a10d468a41e78e9a19220c6c65d19a105860f381ef031a0f4c66d40d582c2035478543258cd637fa191c66b1a090b2e1658e70863b199c73f43198cd6393218bc6551b090c4632a8d248613195472943058caa2e22181c65519610bfe2bd8d2685fb099c6ae42fb9fa6072a176c6551ca10b8612f82e085d7197472a42e582aa2dea170c66b0cba0b82171c66b18e10b861368d2285b7055469342d19c7e06dc71d42cf8cba38f2165c6551d62389c839880317ee3ab2162c65d195d04262438108857f19ac5c142bd850a3ea215dc5191ad90ae603f8bae83d7122c1064013891612cc230850d0b16411c8c68fb30c3e43340f58013002218e443242b789160abe23082ae850f0a1c5b7423184622e52159c61720d50abe286820c83c7188c0f1424f849e349c1d88d188557161c2be8e2c854f1c0c0ad8446850f325c03f8df8846332ec03f8e3c83bb188c24381dd04610a0e1f685b107be09fe22089d482cf))) (q (q (ReplayFast.packedGroup 6 0x118c7ad843b00aa3d6482b848308320ad430b84d9233a092417b82f105e60cb426a82b3035a07a41358176859301ac6a2829980d609843358d1c84ff19ac615427d82ba1e6c2838d4884b311c423a8cc284ab02bc2d58102846331ac63941dd88ce144c00b406b84c201aa0e8c57f224d07260178d0c80d701ac14c418f830207420aac6691ab104f622a8a470c9101e62d580ae80d704f403580790026403469c40799d5e099c03c413d8026347c0098fdf169d03fe42480b881f742cc73340c598ee03145f240b9891605ec05c83530ab903ce8ab911319c501ae130806b0026347a035c0131aa209b4035407b8656354a035c06b04fe01ec009826b1a5a3f7c5a7815d01421eb476b90ed02f6004c76d90ff050a118c02580f30b7e16e40ee8ab31aa60b648318ce880f7004c6a8801300f6109c69c407b80d609b413f826708f6025c3148637002609ac696815d01421eb476b881b21da03ec2a5827d0baa01ec5798e09005e19a473681551cce141c7c584bf0aa21e6c42986a1031d01ee84c807980263432035c079084603fc7f886290462004c217807b168201ac5d140ff80f2102451986290462004c2138cb51cca099c704912d0f5a21243348e6d104a42748bd873b0e8e05ec7338dcd08ee141c2bc855c80f318a4118801300f201ec170826700f201ec3148231002601ac7ef8ba280d7118c00b86170916462c2048013055208e41258fdf14ea209415086f10c8e08a412c826b074a3fa4696813d00d60acc09b815d05921b544fc407b8026102401c843f01e63c9c2588c7708c6185c2458017209e462c1d386f121de437428f407984ce18a411880131fbe0b4403c8e1d2132399203cc0130c5208c413382db0916185c204804f104a0a8484e917b1eea191c12a82290e8e1d0412c826b226603fc69681c9004a0574319807900f6473c501419188c60642170cfdf16810b465c7909916e1095616882db1c4638747048db322b605642c283b30f661f5c12a81c285b732d484c8c9885a34264165c6691cd90af682e868f0a3e19f42e642b98cd2315a159d0dd039508c614c8230849f34b412783af1b7d0a66136827e850f26dc2fe89ba847308e45c0823516e109fe0098be4847308e411b8dfc84a308e4105423180263552111c6550cce3ae2103c66b170907f632a8d4083cb19545cb41df8cba2e520edc66b1699031e23081fc8027031c00941bb82b2357a0cac1af14d60eb40bd82bd0561004e8b982670025058632a8bd2821f19ac61840f5a0b21d2c28b40c784b6004a057c467056501363358c2e80270b84009804d17b5018e3358c1680270b8402680af0cba031c215801315321e943d4882b08de123c2b980f50532018c62f40f5809a02bc32e83cd05c23194031c26100c5031e0578a990f4a004c237842b0f5220ac087848e80c7018c07a80130cba0134170866b02c230ca031c0af00c6092c11b842b05c2004c05580db15321ea441587a5009a11bc80c8667021e0652009c1bb015e2a643d3881302361ea4415865d01ce013417080c703b6077c54a8bd1187e317c14d885f0166004c36e8c5a83bf076c06381bb015e2a64237842b0f4a206c44785d3009a0b8484b8839179d076e06381bb015e2a643d38813023610ac23787a51036223c2e987a910561974073804d05c2406433381db17a2122c77f41dba12e2f345418bc70d222f52063c65d009a0b840639178837f199c63341958cd626d461785971a4d031e0578a990f4e204c08d804d05c205240ca80e7009a0b843358667185e2a240634195837602bc215846f15321e9440d9151097a1ea4415804d05c21b7433390190cd602cc6938c31178a065486041bb815e0f3402682e117a60b8405783cd009a2a643d388130236310454b865d18ca039c0dd866718ba1a4463441bb81ea02bc54c87a91056039c1e6804d08560b8436e90190166217c63040f5809a02bc1e682e101e9064613581c8831f1bec30a418ba20a199c59c40af815e098402682e123250586333804d08560b8433582da829319ac614411fa1b20ffa084c66b166103e655b8bce81eb19ac61a40f388c63f32068d00d178d02be02682e101a2197459b804d05c203cc03f8bd100961954632842b08de199c63380f501663b7c05787cf216e05ec6018a6918bd03d6170804d0cce319c079807f17a2039c215902d02f643b43dd8ed71026209c8399019187e368c62f40f3809a0b848bc40d1a2e60134170865d166e316c03f80d117a21954839835718c9034659b900d187d02c60c48fa4809b424c02640518b2e279a026c65500a201345bc865d16ee02c407a82a9138a10ac237866704ee2db40ae80a10f5e20a480c910b16ea0b941b380b2809b03d403f804d007210fc05880510caa10ac33380d11e4e128468a8c6f1a2e09dc0aa8d071a22057419a40d18cce197403f843f0856130c7178c9f1c62012c0ef8e2b0aea42dc05980d706b502c602680f50552271402880b114da2dcc32e866716ee1a445bd40b180a201348068d0e814b19ac5b5404d81ea0aa44e280d10162014404a842b08de0f8c07c80310cba02947b38f5501e6199c3d687b10f5e076c2b9820710362054414836d06ca406485185230bd616b41b780b30fee1044206885f090e0dac02684bd0d8a128c65080d722b21b6437086e52182) (ReplayFast.packedGroup 6 0x3a720a2ce9d08fe00cc76c800921720984723403182aa4394076812500020554241814d183a326470f8031028a444a0a6c00118ee0494000814d02b22f920a6c0ed0b6a00cc092800102aa120c0a6911302061eb42118f611aa505360008be481db09b4092800102aa03b461d8cb51c123994241802f222605148728e66828b1eb421e8f6081a30154231847d01a2421a092c141000233f2088c5ff0c1a0512000c26d000103e623a81810afa1562068d0570876106486e400182aa050400084b70222034407c81250862053484c8c7e82c711c42be8f3522aa108c25e8f58829b10c40a5810304aa16d416d4125806208b464240f981a204440aa8001090605041078bc3086216d401980f9178103460aa84830002083c068811102aa000425b814118da03b464b8c83197244b401784710afa18ac3da800d1eca1f742ff860d0405034608880d10001044600081b7024a04440aa8001096e05342338617086219d4218847503d2058c0be814b207e095415580f682c711d46bb8d7d02ae060481f8f34829b04940888155000212dc0a08ce308ce185c218867503d236dc6d781510a6e453a092c001036e05040aa8001096e04440d281250862053413b80dd02c630840c0843d1351058e21880330b6a19ac55b8c30829b10c41498c2117e6306479a814d02c50a4e21880330b6a19ac55b8261186104963358261180d044600081b702aa000425b81250222119c30b80ed052609dc6848475005e35fc0be814b1db2028c14f80070f5a1414870429382aa120c0008111024a050425b81a501da0a4c2118a850bb60b2c8968d088597120c20c84b708ce039c3d687b30fae199c165814b016e39ec391817122950b2e25b80e71b0e36346c881810afa1c8c2cb914307560782149c4b7052611d47068d7903023cd40a5903e852712dc073866b225a1ebc41480f71e6a199c2b98d8d1c7639ec21e817d0e4626a416181e0824b00040db815500020444092827705960522092c4b7024a40345fc814d186d049625b900d17f230f461b817d0afa02dc3ea916904c230a2088c0010282403467c400182aa4394088800102820494172803105e2326c1498cce85e300c48ad87b10f5e2054414843104564692172c141000204440928bc305ca2f3a092cc8519163234019827c82230004076866b04c23292000c15521ca0444000812505e20bcc23a8431063a38940c08f35215640fa18ec431006219ac2da8ab704ba3932179c15521ca0004088812505e210c417988291e6a34c471281571c2d0bce3d78813229e46040ab8e0485e3307c62c82e580660a4e2da8431156d0496000811102aa0a4c241843d08623b7c414882710263d848c08c20800304440aa800105964394092866b04ba38e2092c48300aa10f47ac84bd024a05642b5866b04ba38ea092c66b04ee30a2000c15521ca044423a800117ce03b472b8e6f1c16055c0c0857d005e3d9476c85ff0c1a41ea076c15500aa10f47ac814108c63d6c26c904d04c20372000c11101ce055424180550282160c000843d1eb2106425e80ed02b215ac70684631eb6049426a8179034a0e5c6be40ed85ca306a000c11108ea0554241800102b200bc05191030f5a108c7b0866b01da098471d40018222160c0738155090601540a0843d1eb212f41728c37187a056c0c08f6114f21f543ec88271082002400081c31e6a3f641ac860d03fd0b9621e841908c63d6c09284d5023205e40d2839713de0604600411182aa439408842d9890600e421d8419066d04460a0847501ce055408882d905ca36d401984310cd608ac6e088150cce20ac6f6848f07921c942b9843d03c10b96088814105ca1ca412e8dac85cb0b640888141006610c4335822b102a20ac80c825d1b850b2e0aa814105950b660a0815502220b2c335825d1b750b2e21e80551eb2118c7ad827709b2037482641118282039c0aa84830c2e04445678db5180a36dc6d7857502ba0b2c6d884310686453a165c50708c63d6c12284a119c62c2429641118282044401982d903d20b2a088c14102aa04446e780ed181d04460a0815508ea120c02a843d1eb212f4088912d0f5a21240768dd10aea141c2ab866b0e7629246dd40ed80aa10f47ac84631eb6415c07684d90b5607c4776919c822310f420c80e71816304408884631eb6049426a811902f206940c789ee85b308b460742cb8066304413ec4311ed208aa076c055087a3d6426384cf090610640738039024a03b4012424588c60acc82b415582aa06b60358d4482ab09b4130814100d602cc3358dfb185609ac0178ae501ce346404f87b1102a08ac71a900d087e39042c18039066e3c9c250827c828309b40a0848305b206b412282e102a9091615489c5048906b60a08055087a3d6426384cf06aa0b640d682771562024c0aac1551a3d06b60a08055087a3d6426384cf06aa0b640d68d2d04c20b2c558809317ca43940aa8d271c8e202c72442cb95ea38dc04982ca848b10f402a8f59098e0d542678093090610642cc84670c2e105c1228ebb052a0f0410f8fe485c3009c0eb42db8cce328216cc26101ce050402a843d06aa3d64168c4cf098e1124049c48308320ad42ce8f7d01260782164c66b1bf505060358d4500d609840d6827f0282342c0f4c431213106b680682c90876015439f82610592)) (q (ReplayFast.packedGroup 6 0x3e5c05c884b0f5e444c5a54045800e15d42388299004600bc00086370cd610dc11b801d00f6123c0228047049620a441587af0f52455c03682a1015644f478080e1039e07340c48a17144e2b14564831b0fc9013626384cf0125001e01182990002001c0268bd7040d01367a7805b0906185c14d8f971e0205ec07d8b670b06013207dc05b05363c0424190fb1f2e00bc30b91050aca06742b3908701e60a743d88423102a46043338b98809b00bc0738b67222605643d687b10f663b4c40a87d70456070c5c98463210e141413b88531a621be41a88635204e0acc5b040078532008c00080070b06160402682a1046e10dc89e8f01232e03840bd818901f603fe0a985090131013602d848301ce185c14d90971f2e43ec78085d30bb6013407f91050aca421c6eb40ff9e9e120c30b8df11ba210e43a09087053a03b480f400780460a64000800704960a8411b913d1e02465c07081cf038a06244fb815301f719ac6c14007846e10dc01784830c2e0a6c87d8f01000e118c84385050aca09dc698815d10a641f437c80090163433c31a400785363c0402d8f9702f6425c2e98237086e00bc0268d3d220a067407987ad0f623b4c3d48f8f0cce001c8b28d90809b08dc21b802f023616d484188171032040c00480450fba1e7439c815902ba081430880b100d9008e0118261009903b623182b30a3a0ca205cc05b05363e5405c8f00804703b40118299000210dc11b80fb049603fc2ba8133024a050621c8a290b3a1122099c0ed01fe00ac13e8299004603ec0a440ff80460a6400080ff01d90496070811d887226ca07fc0fb17ae043a07dc237086e120c30b829b00f63c0432480fb01fe04262da882e81ff30f43a381fa81f7421c2b28be881db0a64011800101da2cd40c58bd681db0a6401180010212141c2ba84711e9e016c24180e70c2e0a6c84b8f951e0219242ed80b9109a20b480c8667084610c459c829d16661d04263846320b2047a011c26101da290411b8437005611d40219189003a19ac22487a5004630c2076c00101a3098408440b1862a3d72054c7ab0872004419b40898cd62dfa03dc5070aea11c414d801d086e010480c8f95042a03fc4134051808601f2027c043006708dc21b907c806300bc7b240239dae4114195401da20210dc054400184da008c6868089023a01ec000801d036e00cc07281dd1e9e008c027912d0f6a1f740188b1d213219a477384231d4a07c47ac8a2d00a20a848bd85d1099e44fa018c0890162047403d8001003a00cc011912d0f5a3b4c3da87dd01ca143c0db81dd035e3d3c027848b213219a47738423001a3d6415a8a2d0d822b2c6cf8213099e00c203dc089003a000480681b703ba02c4011807f1b16399c71b8e09029605fc017823501461ed43d687dd1da619a485f8e6d001a40e4057401d811202c40008023003a034407d81af06ba34340768669054201ec6ac40eda29e1eb47698ce9235242e2068c0890162047401180011a1a354403f80ed2166354a044c02317c900760118d0d0112047401780b101a206bc019802306ba028c3d98845024a4394334801c824b04946a8401d800200cc7a78023009e122c30b8b1d1cce3a942319057210e00748fc85b900e6457c26a81f50de21e3a092ced5094247e469c411d8046000407dc07f1a3d034604480b10066008c000848b0c2e03447328e090c2e122c06880fb0c2e122c068807f1c6e03b611a802f02b2028c3da87e90f661f5c2bc81950265022605881af000200cc7a78023009e01fc2458617151a313c61d84631eb6415c21d8245210e007416c84d922be12c426a90d9056a3e0c5fe8c5103ea1bd4378824901120cb40a7857902e60e143c9824f13fd02c60118001213a33f2019c1ad00470004011866b00fe3412011c26d004500c625a861710d2165c0d380ec804700cc00080310046013c21e8f59099e43940d7807f0c2e112443481408047008c0f480b081db013c03f8fa914160a8c08e86d30a0502f657380bc8197108c80c4023806643943358023000201fc84e81851b81008e0588033006200043358521005e01fc84d80cb19c603cc0d580230db614243d984631eb6211480540b18066439407680b1000200cc018804f00fe04920a0c1a722f50496218918110222054424882b0cd62fd40b18c3081db00cc8728001006200cc0768be7201a2f82076c66b0a42013c03f848b0c2e30a42318f5b210e007424b851f03ea1bc4224915f202502c6000807f213a06ca019c0b103d200ca058c00100d601fc13f403380d602c40004031800242cc076803100020774019822b103220543db882b0cd610c403f883f222610c403f917681db000485980310002013c03f848b0c2e03b406881dd0cd638ec71c8c2908e215f42838159005e028c1a587ac81db01ac058c66b00fe064471a4031800202c4059400184da04940aa8031000203b425b8be5029633a2076c031036e000463b826b028205540188125096e069413080dd02e2263c062c17d030233b2018c03100023542018c15521ca03140aa8617006211ac14f80ed07da120c02a82bd087a3d6424d851f03ea287a062c125000200c41408d2d08d608640aa82790136120c21e8d53018a06042bc8f610faa29ac68f403181da04940008155028200c46658e1d189e08cc87281450302) (ReplayFast.packedGroup 6 0x5c06d8d2d00da365c0a8806280db34b40ae806382ee2642018c0e30c2e120c00082610496001c11c801701b6421c231803114ea29dc031403184d6038c30b84830002098412580070472005c06d908708c600c458c8b1b00c70acc4db8617050e18d42f586a9014a26e2018c2610002005c12580db000e08e469680e302ba264400080db0c2e120c8438137135e00bc04f87b10f521ed43f480071a5a118c10c918b006201b415889b1050a018c09e406d869a0d444d680cd1379018e8868d6f011100c643f8ca90162108c8c4401781c60004130824b000e08e400b8ba3013209ac0038d2d005e00045af815301461ecc3eb87ad1da61ed43ee87e91702016c231806d174a00c403191d91ae62d94006817b039a07140ff9027069a27ca04cc001000e038c00b8a7501a1005e02d80e308c60004130824b000e08e400b809904d602e2032c4831e0243ec0c980648173001c6cb8e47000234b40a891d9054235cc07081cd038a03b204cc2610002120c1508132802f043c071800104c2092c003823904d6005c0038d2d02ba118c02d8483000247641508d7301f6038200bc0071b0234b40ae8463002e141402d861700da35cc0bd8099084602e2087c00104c2038c23180170496001c11c810f024a0342099c05b227a41e40704125a1e62b4c0708124821f118c00b805b0906001c0008d2d02ba043c7bc80e0821f043c5ff412597fe0564087c135132103ee80481cd01db27c415689f281c700fc0038d388113118c04440d1887202c205cc463005e027c3d988451b32054c52a800d0fb616ac31a89c907fd02c623184830c2e462c15990870c6a100c1ff80110d661074052c5db20ed0226159834f20ed01e602d8f96807f001c01f8be480c7016c1508f75042a03840bd818922ca2d7a01fc03f0002001c5a7403f836a046a018c579032900ae38081b1076205ec22b835e800f01ac015800704c20b22003c02b000e098403140078056000400382610149001e0158007006200fc2418617231619ac6fc80e70212112201fc007005600c401f866b0046324a01fc43701ce02c42d5917e8063120c30b918b01ce01347cf87ad1dae00c403c8f49050a191c2ed803e80f3039c3338109194100c601880e7009a12dc64b8d7901c60cca018c0e7009a09dc21b84b7004631fc64a815104aa0b6a015c00100d600ac0188261011100c600080310056034201fc48308ce185c84090750b7e3f72018c007005600040188079017210c413584830846106401784b701ce027c3d681d7007e144428780928173120c01884230832001c07384670c2e28b47f980170a2201e42a68261096e000405c863508460a7402d841901ce01cc8d384cf01c202f205cc4830062108c20c800701ce119c30b8a2d1fe6016c1308001017101e60008261000e00ac0764031800e00ac000803104c2426403c80ed836e081a03cc26b005e12dc24180e70c2e027c3d6803f23161a44224403f967e2d6c1fd8b8a8063001c01580e7000201340ed402b805601e4035826104fd00ae21b80ed08e2001c25b80790056000401880fb04c2092c06d8251136610e401f4109815e16fc2dc8fdd01c900fe5e3803f17f103ee0038f4f01ce119c00b85110a1e024c00380790062039c0268148806301e4015803104c219ac21a8bc4806301e400380e700020134128803081db10dc03c800708ce039c0768261210206dc288850f152630c461e90d9015e19a463140ed81da01e40038483046e16d456c820f179d03b603c800701ce01340db810e80f3001c130843700f102e68ec8d7301c2073c0e2810680f308dc03d8079089102c67a784830c2e16a483a4093a1b2086a03dd07b20f9013624186172316119c02d90970536005c7ca85db1e02143c1098ff320ea087c35582c30b2e1e62023c4370239001e00382610645011621b8f648047010c2198ef30c0241f2003c001000e008c13082be8047008c21b8237008e0134022866b046e10dc003829900020984655824b1c72039c21c8a2d053a26cc26784c701c2024c17f8140809b008c0278023000e0a64000804d086e08dc125831900f6036c84c89b3087232da03dc29900db00045eb404d808a08dc21b84830c2e462c073804d00da02a465b406d8906185c14d91051e0243ec2b2908706ed013624186172316039c6678e6f00b60a6c84b8f97210e3c042ed8de70a0a05ec13b8cff0132368421c80ec800f0004003826103b5010652e8b98800f001c0118437046e010402382e2808310dc011802f1d8208dc21b80230082011e021907c808308dc011800705320114023807b00da44b424186172316039c3d887a92202010405485810906039c66d84391eb210742ed804c80f7011c11b806d005e027c2318237086e1ec43d787a9105244042478009088600bc30b87db0b5618d413b86f910a60574639406d997210dc24185930996456464180ff02f643043338cbe808f120c30b918b01ce011c2c1806c808f120c30b918b01ce011c036cc8901523232023c237086e00bc30b911302b2440c3d884430f52214c88086670df20024020804708c602c2023ccb9197e132c2c887472096287c50886a30f1d011611b8031886e0422003c023053200040038045008e15d42388031084628b414e8f4301c2039c16840478a0e15d4238805b005e)))) (q (q (ReplayFast.packedGroup 6 0x148421c9125053a2a6c263899f0d1e147c8a486f50119011672a848500b641e421c9125053a3fc478180c909ae092c3f34041803a0104000919e80830074175826d00820114000812b058a11d48f48001018501160208bdd008a47a40a34041829a010404089c5000e0c22040cbdd060600a40218081062d0106020814d800245ca095c00122dd010602082ea808b11d40d9404188c6187450c8309032a15d423880290089007600e804081ff19740008b528083195407a865d16a5001e003804081eb00045aa403f883200fa00ec65500390326231886c81530b041618338807f118c2df803e80bf05e44d14041887212043d584cb0b262b1c20c801100be417c2f184030d12113c80b8569032e1d3c8d891111efd00fe30c82b2803b010400e80a9019200fc07a825f17d903d66818f8d01ea359201fc0c9007d03ee32e8e9681eb44543d78829086e3cd2076c73b14910326020801d0cba0a6c00080a9017a016c06480ed182603d47c68c5e81eb10dc2c184711e6a209c4248439029903b614d80a9017a016c064800101ea1ec406587a904b603ec7c680011c5603b46d340fb9e0200040ce8d62819715d423887ad0f5e212441480cb029903d6014815081db10dc11b9101038e03fa05ec01302dd02a63ef8861007f004c6a6401d8082097c05e80f5007e197400989c501da312c63291dd00863094231801318962a5c054801d18c103b607682731ad103b64e280ed087203ec231812b09021064054412b9a2a010c00e8d6481f710dc02185211c5e199c00e82371d723ad45f1859d0902132c8ac80fa81db004c02180331c3100fe05e812b04b619744e28001007e10dc014804308ea3d9483e8575046e38aa01fc001002611d40038b110cce3a641e989e510b600fc6ca86a9237603b43d6901b1f89001e243800708721062095c0010086097c095865d18be096c00e8c2282bb1d243a0877b20b246d2095c001002602f412f89c50cba312454a800681eb19740ae400788720ad4241859309962b1c00385db222203d478440bd84be036432e80bd02c604ac23a91e917d904ae23a91e90002160c0218013189210e421b90b713a6317c2c881be817b02f463e8583002604ac0008bd1222a1ebc4148001087210dc333901913a6337c2c88cd682df00046a541639a060004680415d98fa000463d412b998e000466240bd991e0004648404f890a016c26784cb0179010612f8655008206dc620404184b609740278b8b16de07940ae81f70f6621140008b950e0604ac5c986610081013e32a825b02c605bc0da8001009e32f20dac16f0cba075c7fb912c82df384400081d482c7097412d81c102de058c0008d4082c7058c0da829b222a1ebc41480130cba397c7808437046e05ec79a80ff039905be6ea800102dd070600981af019e070455a800102d9058e00980291c22381c7018001053601e40ae8e0f1e0236c4381858302c6214c7068509033a35e20edc1e50002077a0ebd10f1975075632e8e0e839b363c0ce8e76838339844308dd4836f000432e8c3e836b197473e41b388e632c20ccc471033106b6009819280db106c54d806c813b11ec04e40ed88ba03b47e9419988ea47120c8d173033206440d5c001062106668b9866b0321065632a8c34810b167404241938caa39120c8cd1f0002195c6ab418b8a1602820c2c01300763d4c68e417fa05618ba0b9c6cb083d05ae217915082c7141c2ba80a681d303a456f415587f61eb48c340e981d205aa0a9c01317910546680911317d5014623f8050829f15d42be8de880a300a4028414d853a0b34780414980aa126424a83930049029e0ae8a37014d04f60f8813c810f141c0ac85790f35014e792808700a5051601c8f5b080a112c8128f80820310e443185bd224a168c820407580ea015426c810103aa46720a0cb23043504f611a9128826f10e414e41358e6e3c3c2e28406825b118c82840fb81f62fb2092cf4f1625043e8968efb0661042600086670ca6355a07dcd5f02a633c2076c5910989039624582a503cd038e7a7819881731a4c05c40d1890226aa039c6cd00e5033628a84d080d300a403440a98152169205cc685068d02de2c88f28815f0964742847f198102960598dd8802f005c05280af190e377a058c48300aa018c21e82b5206501ae3b6806a80bb120c15a841900b902be2bf85771bb902962c3887d0af6379a04cc4bd0ad5024e36d857d2305017602e90eb0619005e00b8d5881133f8c696402f856a00ba036c10100490006133800080d71dcc3bc8a5080cb01945328775149d01963b7876d0ed22932031c6cd04a5013644887fd06a20d644df403f8e8e16543cb403193f2182c504402fa15201747ac401799660702003c1970e9a15b2000c26d0002001c686400180d6001c6a280070002005c01f8c3b000e2a3c5468261185a042415c400184d600bc00b84b7007e120c00380011a5a00c413082390496036c0db80e50a22143c031806502a2028c4c887b50f5a14ec29a87dd009a19a403680af24160b842d590d904062a740968ad280db333405b8ea4809b2ba40264065896e2b2c566809280c7362c65a8e6702a214dc8a94031802e119c8ec80010062038424182e1036e119c1508064809b21fc0494031855227140264017800e2f9413580310002098412580070472) (q (ReplayFast.packedGroup 6 0x3c0d5919f001f097c130800f003a008c00884330cba2fac6b18f3510521ebc034914e8023009c00880270166096c06784330059009e32e88611a01008e12d8013001e008c01b8d4a8047003c011801d004e27147a781af091210cc1478a39034206740cf865d00663fac1f08103094216ac32a8f990842176c2ef858b024a132c082874b0776007c0668695016a1b4c7c990950d7900ce32e8032806f3af40228146806719546328a5d037d008e00e89c50cba217c32a8df314ba199c6fa401d84be009c00784330066007401b80010332010401180470caa466c64840478002195466c4041886600dc0008199010a0324219803700020664042810d0081007600e865d17a200040b0401d801e195432e825b003900ce013800f086600cc01b80130002011c32a8aaf198d011e219810d006e1634000804184ce33ea019c65d004e00cc0a8815280671974013800f00261954019804308ea090c08c8f84803b0074000810d184900ce625800102dd009e12f8026805b18a41414027801e10cc4e28027000200cc75e8037053601043ef802d008e013c88a87b10196205408d825b1c55013e0008ebd1a01011e00980b31d2611c488b402d804e003c0198ebd017a27140078027006601042198001006e1f7c245829b1d7a00b41f68f4f1e0210840bd819d0bbe0cfc07990c902061eb43d987af061e3b4c3eb88451052013c2c191170386435c22183ab0c5a1dbc0978dab155a011c05b404f84b64802020c0130866000401b8ebd1d1a01e4027804108e23ab2027cebd000210cc01b80131d1a0a6c7808b0d0916067c21085df2192132c3338eb30b22412c76380478daa0822022c01314ba1984626403382c6009e013865d001e10cc4e28033008a08fc32a80470caa004c016885f10c23a5413e82671c31011e68185dd222d011605f80450caa37ac02385b504ce38a2023c4330376040a022c0130caa470a020cde90082085c41487af1cb2453a019c65d04c22faa013c00f0caa009c63e8433006e099c19340278caa2fb200ec10d1845003e00e800f16990076007801d0102003c100801d801e009c0c2802704ca003c0228001003a009c019801302023902022c027001e011c061403f807e01b2013c00f006603bc027804508c2016c31182a11eea07ac6b980e1004e087a027c0ef001e013c04980131c8a194407b409381de414c027c0ef0066003c0d68f4f090a11844e2821b028210e4099913d1e02449402781cf038a168c04990cd020d00ce0078033030a03ba023c01323ce064a019c00f029a03bc007801301b600cc65390530026329c649824b086e08dc08e403381de003c0098033007a45b47a980f68067003c06d8047008619540198e00808f004c0078c2b0416092c02340f7a02a390a077c00f003a030c00083208187003c00e82ec801f003c0ed800f01fe2714007801d0186197432a8a7d17721a4408a40c386e6000432e8bac802b000432e80118026352a007c25f018600040cb8013001e0074008816d000201e400a865d1ba639dc21b8f3510521ebc0348fa6802b0004265865d1ce203bc00a400f818600440cb8013000200743ef80f70166197474682b71d26003c0b98d9481ef1f7c00080f70cba05cc6ae40f79f1a000432e8d011ac6003c677408f88c207aa034c15703dd00460cb80c30022000432e8cbb086e2c0c57f8068802b1cac73f4011832e004c0618001003a27140478183002202cc0db80130052000423a80430cba10dc51580f70cce42dc0de8e991d26203c67340118306118404780d90002120c21c821b1ea6400442e8011002a10742ed90250b92433434b86b9031a18dc148820d04ba3e8c289907f02e23b248a08231070e26544c989a3134a1d5c1ac83fc831b197421b8a5b0365060e0478001031a000432e8abb1bd1023e0da808f0306000400981b78cba33120c1c08f08ea3dac230801300023e7c3d68ed71f0a19746ca818303c63a4a047c5990002120c21c821b011e3d4a0dac001031a197421b800116562ca403441b3808600040198db8832f058c06141958002004c32e8c4882e7118428981ea82c70004095c65d17d5023e008803d056a106420e885d0bb64094866808f2046444412681d32009030e06181fc824b162c27e411982f60c4a061c01d138a0464061812b002605cc32a81250d22058a0b9c0130caa03ea0b7c0131891030e08c801d0186197413088611ea610e410d84b3028200f489290251e02417c17a83f70a06165c111414188720502061c65d0185058e3338e9a82a32abc5e841198232004c32a8d4c828f004c3288c4a8257004c1ba4119803a197408c409389663d4c21c821b0b320da4049411f8d9a05ca08cc0c31ea600f4130811f02321ec43d491cd221e3a2208fc65518c904668968d12819319543338ce08187098405fc6551d61024e2dc85bf0966118c05f871721b101060a78eac803b010400e809300020ba2049c01d00820c12022c00100260112020c01d0082004c0d68001008b1974721404180820074022808180020b3a022c01d0402010600e8041029a0114040804f890a016c21c829d009e038401d806c81033e34175826d05d609ac2428133008a038429080930872449414e81790232032426a899a808b19740228e551f1a0202046c4630c36423408f4081890a) (ReplayFast.packedGroup 6 0x21147e5833b06be06e4038404b8026038406380108077054c4d1403980c60aea01ac43f00720764200822721b50086290817902661cd44d18183076205ec5008fcb1f420e6425c825704f5004e00980c8803b0004081825d04c60d0405e803f027a3e8a009c013004200d400e80ed08fe02cc06e814b194500d60768013004200d402880dc806b060423f80130156008407080dd01d2328a010c0c9006a004c0768001004204042bc8507014e01d401d81328043004401c843f108e1284200844b23ee008201dc47f009601f41318150806b004480680e0802700ec00980cd0192000408080ed018a0382009c03501ba00040088355019a119400991d0806b037401d80cd029a004421f886308ca00e400082d304e209d4069813301063c4c0298683047a46bc08680348077004480680010156033401d81a5003a097c06f8265029d00ee259900d007611a40b3853902d2438c358859701be1cc4138885c8307091c876416394e60212031c4cd00c502be055847b015d054e52e8734829f092c0a989a682473bf4095410d831e060c07d4011800203bc08080111d9e04340c680c2818b3fec3dd8843141e09a409940638e8e121c3248f37052a3b1c36a917c802303bc0318011016f01d4883810080c745cc02ac25f019900d62cf801713bd004606e80ef020206440088021099e131c25e835521ca10f4241805500c60aa409189c501da03248fa80e1006a0a2a045c65b016d00d615a85971d8e2b6c0f0401181ba00440c8401d818a058a008c1010042133c241843d150a0ad41aa805500c610240a780cd006a034c00e84df0116138c008828a831f1bfc38180f8831b096c019417f80521c0c0bf4145844a072a074c0e9028906160fa813483071c0408341738b663bdc15387a68273097409940718fa601c409c417182f60cec7e54135807a04d2009caa9002502e634580b882df146c3dc402b82b600aa0b6c46305650416244810482c7063c07941618c9e0402044c3070bc64612005c00b0111054e005823882a3002c0e4414f8016276a0a4c00b0465051e0058d70828b002c78e414180163a9a09fc00b164104ce0058d2c825b002c62a412b8016314a092c00b1bc504860058adc823f002c606411d8016315a08dc00b164904660058ba6822b002c710411180163a1a087c00b1d45041e0058ea88207002c6f041018016355207fc00b189d03ee0058e9e81f3002c75040f78016314207ac00b1d4903ce0058dde81df002c69c40ed8016354a073c00b1aad03860058d5081bb002c5a740cd80162f92065c00b1ab103260058cfc8187002c68f40bf80163aaa05ec00b1b7d02de0058de48167002c67440b18016366a04cc00b1b39025e0058d7a8127002c6cb40878016367a042c00b16bd02060058d9280f3002c742407580163512039c00b173501b60058e1480d3002c622404f80163a0a026c00b1615011e0058e8a808b002c5d140418016387a01fc00b1b6500de0058e1c8067002c686402d80163072013c00b151d008e0058c76802b01fc0c8400b8016003e13081908017003c00582d50322439c0c8825f0255002e32e800b1a7d004676382dd0f2d002e005814d0021004e2418f810bb6015421d811f1eb200e423288630b7a17140a4807500e5002e00880010cba07bc12d800f0022000400a807f0cba002c0118c8f0026331402a843b1eb212f4019858302b22a841698039193e07dc3d687b310922114872801d19ae11c4283810f010e3f642ab8cdf09421be439d83c3028a1e4200ac25b04ba003c00a843b0022120c00080551eb212f4011800b0066148432e8dcb004e15ac007801500aa10ec08f80111eb2197416980010072199c2418a4921ca00743a48eb6804f120c00784750a4200046dc90e503ee37bc3d6814f0a0e21240768556802b005400840238066148432e800f05a60044000803901ae009c21d80550906047c42b904d204204fc1e0825d05be34cc011804d074a2922013c00f01ae009c00780110002197400982d30cce00b474c403384b60044000800f006610ec80684c30cba003c008800100aa10ec08f8f5909060b4c01c86671d6600743a490648067004c00780110cba00048068e8c803b133c01f400b801e0b4c03f8011000200e400e803704ea197462d8a9517a2025c23a803300aa120c872802106f6317c25e84cf1826141c07c818110a229e43e0800b1446199c87b828518ce184c3248749007f3aec058403784b6097c01b801d001e01fc0088001087e197462d8d331826308c5e8815b0b06004c624848321ca317c0c08f610faa1f64413884103863b7c0888fd8806f003c06b90670065008e78980228067097c0ca8010803b40340074011801e403400e80110caa004c130866b1c8900b62ce80d70072048421f8379094a46fc26190211fae0a340d48fe4804f0904048401d8caa004400980fa8023039c0078039004e0044007802d025a007413680dc804f45cc00ec261003a197405f401d803a00b432e80270caa00cc1308df28067003c03f826102b2015421d8cdd1d6a211c2508f5b0896026420d4027801e009c32e865504c23192016c00f00aa0dec0c840278876034c43191eb0b79008e02a843b20790076872800e802310e414e84c708c6016c242803f0805003e32e800f16a6195407a800f8cd6))) (q (q (ReplayFast.packedGroup 6 0x9c00391e501ee048c408881b004a01a451e86951fa6176c808402580060aa44e2801508ee05ac4ee84bd0ba6219c6ba402384c2008a004c0cd04c20014289800901de008e0318100803b005408f8a7302050026259846121790016004825f000a003c0954005800a00740778009002a008c007811502920112011c00905fa001400e800301de01fc011401d8012007413981008013096c002825f0012007600182a9138a033c0c483d30b3a02ec03a91b711050026001807f002a03bc539802301fd0016001825f00f2004c8f2802b04b600140188015085e01a402780a500da01440ac85b30fa604e2002c00304b6097c015802500f2004c8f2829b00960aa44e28137156a0ad478084bd099e038c763817b0daa001407f811f007203dc01685b30006141c245825d149204cc39d82a71096156a002c0e1002a00a404f87b10f521ed43ee801d008208dc2d980050fb60b5c0048067021602a200ec003002a00a404f87b3108a1ec43d487ad10921ed42b8829b0916141c01b803f046e16cc3ed801d14920024099873b02fe11142af40378a0e05642bc8fd90ab61be48ba402b802600040804025800601e400991e50002097c00a8423087200940188115046e00aa018c03100760052018c003002a02540188f9f0f5a206c11b8041006e01b47c5804908ee10443098128807703fc08f8069007200b40248173027100c600a8f9f0f621ea47fe806d0b6601ea015c12b01f6040c088842d2229009600180790026012c15489c5008600f421c805f0536122c12f826f058200ac17a805903e63ed40128131027603ac005803b043a2854018402b800601e4009804b0552271402182c104de00f421c805f0002097c03e901108a2188430f813520b20184015816f061a136c026407d9e4a08a410e8a151dca002c018405f80060c04434805f235d01e600182a9138a033c0c483d30b3a02ec8db81ed22220a5c03a82c7018200f4108844b080e13b420140118bce0042025c003009611e408b811a80ef012c23c811a802300440014075800601fc14b83c31e1901ce0ad842f0b4218043e940718bce0402031ca730029017e30f85e480af000c8e0819080a73d3c2dc8f030112178c3438f01060205b40d3405180f215e4052404d8daa0f3a025cf4f0099011651a914e802b005406e40438536122c7ca80c12236015c0cd823a807717141fc82fa8073047c2bc80f6802b005400140238322097c066802301ba0324080911504ce1ec48cc8032806b040403a800108f2039a011c25f01ba29cc06640038006008a017c30b05f2049c03b402b899205ba010c1090239000e001801381ce003c0b04011828211e408840078256193c0964003800204040108011000600e401d801302be001c0214013802600840088003007200ec0228133006a1ecc42287ad0056026c0bb8aed0b26121c00080ab005e038438185090a621284311825b01b6050c39a81850e8e113c068809d00e9011601c800300220084131815f000e00ec021c0dd006607e403a403b83220b4c6d14039804200e4099802f02aa03b201cc25d032100be00980b2805700448fd8011201a0084009802f026600d401587ac806b3e7c06e402f800209748b9402b81660fec076402180aa0532009c14d00020404009800310b60a2a009c001020200440098439015e10fc21182a90042000c7b586370516167406e80430056096c7cf888d15161ed43d687b10216200476b87a91f0a3e3c0bd80f1072a088418f91ab02660d841448ef70fc60484177402b84b600ba009c00102020044001828b0b3a0f4c8db82a9138a3dac000801309060ad40f0825d14923f1c0ae40138042096c0088003051616741e991b7005603740a88075013e1ebc0fc8013008100ae15489c501ae00aa017c04f03f200da010c021029900ae04881871fc90086001801101aa0332009c7bb1da220743d3847b085e3ba40b5854b045e15448e540038002040432f80c30192015404d80110026000415489c50156008412e8147005614840ba8003006a036401c813f016204444d084390f56068c017801b0ba100e604d852102ea051c06c813300021c0c01d4035a1ca01d2001c0550026008412e809b028e00ac000800301622c3c0c5817b006900ae00880a10f5a3b5c7698039009600ac0be8045194602b42218285025e0cec0288fb90f55014624382af009d011602291d500e5012e0088ed70072121c8d18093010a162c2868b9e80734394806804f2346024a01ac0030f5a3b5c76d828501fa196c043402b81264754040402180aa004400980010a32012c12e8133004200d401c8119022244543d584cb0f6a1ecc00c82bb10021f5c015810680730154025801304ba04cc381802102b2148404d80ab02f20364000803a806b015404d80ab0026008406c825d0266012c0ac85210a32000423d80350232328c0bd8a670e6a041c380805e806b015404d80ab0026008406c825d0266012c0ac85210a320004381818b02f6299c39a805e80430044009825d0266015402581590a42026c00082a9138a43940108111009a00d458784510f6a1ecc01c88010fae011c173817103610086008843f0026097409980550096056404d800105522714028813f006a114401c81070e020082028c1590a42026c3818b0f03161ed43d9817b1002) (ReplayFast.packedGroup 4 0x2e408386950da63e4c05a832f0045003e001829b091240bc002875a8013000c24490110bbe0022005c0030912072c2b2902e800f000c02d87ab0872001c02e400980060a6c0028eff149208a43ad400785ee430a002c00704be002400280208013097c0038005023a196c09540078006001c12f825d0266001400a80290026000400480ef003a055c05187b30fae002c0bd819d14e6041c0e8810e8017000c0098001000e03bc14d8f01016d00264e58002800f003c004800303123d4412f8261000d002613080150052003c02b825f04ba04cc00280090016028c3d98845004e0092004c0090005003e001800f0013118428981eb04c20022007c00f0006097412f8005005615cc00b8113033a3f2c86f8d73003205e47d0402b8006097c12e8133000a0054080808b0c9e00ac07c80bf023a029c039829b0a0e011c78880f48057196c0804027819603b47de80e08013002432d86530281009608380fb2392043a004c005001202fa011c06b00c9004603b80028013193c0834005800600142cb825f0012033c0c481652061002600180050b2e01fc01180ef096600bc001802301de0014004871f0e260aa44e28011087228f410d90f1224900461308011000600142898023011e03ba011c003000a002438f871304c20aa44e280150046)) (q (ReplayFast.packedGroup 3 0x25c89687b10f521ed43ee829b055227140b18a99002e03bc04081f11e02174400340098012000400880e68013040402a814b002a00a4051807104b60024315800d0f6a1f740198017802a01540148ef88013002407640118c6e005c00c8161000610e48928005026e131c7c6848500220aa44e28463011a014c10d81450c69006602a864f002a001407782610162052c12d80450229005e001864f0069004e004800f84c201c2005c055002a00fc0fc80a48013188c00780030536012c15489c501ca00240828489205e1d2c8088fc50002015404d801f0036169c11482150f56132c556800b0ac603bc211846d00de) (ReplayFast.packedGroup 2 0x191000600043ef800e80030004002825b001500160008005002603ca002c001000a09840814005800615340008055002a29cc0778137099e000c0028a39034e193c1d488250249000612d8003001200140088099000202c403f801500aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25378 : (runProg 6 (evenMask 217) (s25378,get4 s25378 0) p25378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h52 h56 h74 h85 h86 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u22 22),Z5146,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1760,Z6927,Z1760,Z1760⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7510,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u86 Z1141 86),Z6028,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1995 101),Z7057,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2935 121),Z7768,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4280,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),Z6558,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R (R Z7199 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3174⟩,⟨⟨Z733,Z4700,Z733,Z733⟩,⟨Z1545,(R Z6821 u104 104),Z1545,Z1545⟩,⟨Z2449,(R Z7335 u104 104),Z2449,Z2449⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z5354,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z6954,Z1817,Z1817⟩,⟨(R u101 Z2740 101),(R Z7543 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z4008 u8 8),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u85 Z1190 85),Z6160,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2117,Z7094,Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R Z7807 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4460,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1403 27),(R Z6620 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R (R Z7232 u10 10) u74 74),Z2329,Z2329⟩,Z3197⟩,⟨⟨Z770,(R Z4765 u8 8),Z770,Z770⟩,⟨(R u91 Z1590 91),Z6855,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2493 57),Z7383,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨Z1027,Z5644,Z1027,Z1027⟩,⟨(R (R Z1867 u104 104) u116 116),Z6999,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2850,Z7654,Z2850,Z2850⟩⟩,⟨⟨(R Z350 u69 69),Z4112,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u86 Z1239 86),(R (R Z6230 u10 10) u74 74),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R Z2193 u44 44),(R Z7137 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4552,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1481 85),(R Z6740 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2376,(R (R Z7255 u10 10) u74 74),Z2376,Z2376⟩,Z3239⟩,⟨⟨Z796,(R Z4827 u8 8),Z796,Z796⟩,⟨Z1640,Z6886,Z1640,Z1640⟩,⟨Z2585,Z7428,Z2585,Z2585⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u86 (R u85 Z1125 85) 86),Z5782,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u101 Z1936 101),Z7029,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2873 56),Z7739,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z405 u104 104),Z4184,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1355,Z6454,Z1355,Z1355⟩,⟨(R u108 Z2257 108),Z7172,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z699,Z4616,Z699,Z699⟩,⟨(R Z1525 u22 22),Z6774,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2412,(R (R Z7282 u10 10) u74 74),Z2412,Z2412⟩,Z3271⟩,⟨⟨Z822,(R Z4891 u8 8),Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6907 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2641 u116 116),(R Z7465 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z909 u22 22),Z5180,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,⟨(R u56 (R u52 Z2664 52) 56),(R Z7523 u104 104),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨(R Z1170 u21 21),Z6056,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),Z7072,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2939 121),(R Z7774 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨(R u91 Z1391 91),(R Z6570 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),(R (R Z7205 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3181⟩,⟨⟨Z752,Z4728,Z752,Z752⟩,⟨(R u27 Z1554 27),Z6827,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2458 u44 44),Z7347,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z5375,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1822,Z6972,Z1822,Z1822⟩,⟨Z2753,Z7555,Z2753,Z2753⟩⟩,⟨⟨(R Z295 u69 69),(R Z4024 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1201,(R (R Z6186 u10 10) u74 74),Z1201,Z1201⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7110 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),(R Z7816 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4476,Z618,Z618⟩,⟨(R u91 Z1423 91),Z6661,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R (R Z7238 u10 10) u74 74),Z2345,Z2345⟩,Z3201⟩,⟨⟨Z774,(R Z4774 u8 8),Z774,Z774⟩,⟨(R u91 Z1598 91),(R Z6862 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,Z7395,Z2537,Z2537⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u116 116),Z5711,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7006,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2856 u120 120),(R Z7662 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z382,Z4128,Z382,Z382⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6247,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2200 108),Z7144,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,Z4568,Z671,Z671⟩,⟨Z1496,Z6747,Z1496,Z1496⟩,⟨Z2380,(R (R Z7260 u10 10) u74 74),Z2380,Z2380⟩,Z3246⟩,⟨⟨Z808,(R Z4846 u8 8),Z808,Z808⟩,⟨Z1647,Z6892,Z1647,Z1647⟩,⟨(R Z2589 u116 116),Z7438,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3437⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3837,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R (R Z5962 u10 10) u74 74),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u101 Z1940 101),Z7036,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R Z7745 u104 104),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4216,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1363 27),(R Z6464 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z706,Z4640,Z706,Z706⟩,⟨Z1529,Z6792,Z1529,Z1529⟩,⟨Z2429,(R (R Z7290 u10 10) u74 74),Z2429,Z2429⟩,(R u56 Z3275 56)⟩,⟨⟨Z826,Z4988,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6912 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z7476,Z2646,Z2646⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z922 86),Z5203,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1788,Z6941,Z1788,Z1788⟩,⟨(R u52 Z2671 52),Z7529,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z192,Z3883,Z192,Z192⟩,⟨(R u85 Z1178 85),Z6080,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u57 Z2067 57),Z7080,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z7786,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4384,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z6592,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R (R Z7210 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3186⟩,⟨⟨Z757,(R Z4752 u8 8),Z757,Z757⟩,⟨(R u27 Z1564 27),Z6842,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2467 108),Z7361,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z999 52),Z5381,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1830 52),Z6977,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u86 Z2797 86),Z7565,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4044 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R (R Z6202 u10 10) u74 74) u104 104),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2145 108),Z7116,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2977 121),Z7840,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,Z4516,Z645,Z645⟩,⟨(R u91 Z1427 91),Z6719,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z7243 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3206⟩,⟨⟨Z778,(R Z4788 u8 8),Z778,Z778⟩,⟨Z1622,Z6873,Z1622,Z1622⟩,⟨(R u52 Z2553 52),Z7401,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3757,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u116 116),Z5750,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1892 101),(R Z7011 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2862 56),Z7676,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z390,Z4148,Z390,Z390⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6308,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2207,Z7160,Z2207,Z2207⟩,(R u108 Z3090 108)⟩,⟨⟨Z679,Z4585,Z679,Z679⟩,⟨Z1504,(R (R Z6758 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2389,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2389,Z2389⟩,Z3260⟩,⟨⟨Z813,(R Z4860 u8 8),Z813,Z813⟩,⟨Z1651,Z6898,Z1651,Z1651⟩,⟨(R Z2593 u116 116),Z7448,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3446⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,⟨(R u86 Z1133 86),Z5984,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1960 37),(R (R Z7041 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),Z7756,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4236,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z6536,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),(R (R Z7186 u10 10) u74 74),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z718 u74 74),Z4656,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1536,(R Z6798 u104 104),Z1536,Z1536⟩,⟨Z2433,(R Z7299 u104 104),Z2433,Z2433⟩,Z3280⟩,⟨⟨Z830,Z5074,Z830,Z830⟩,⟨(R Z1734 u38 38),Z6917,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2651 52),Z7482,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z927 86),Z5334,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1812,Z6948,Z1812,Z1812⟩,⟨(R u101 Z2732 101),Z7537,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3988 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1183,Z6122,Z1183,Z1183⟩,⟨(R u121 Z2100 121),(R Z7087 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z7795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z596,Z4424,Z596,Z596⟩,⟨(R u27 Z1399 27),(R Z6606 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R (R Z7227 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3193⟩,⟨⟨Z761,(R Z4759 u8 8),Z761,Z761⟩,⟨(R u91 Z1580 91),Z6847,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2474 108),(R Z7372 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 Z1008 52),Z5545,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z1846 108),Z6986,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2808 56),Z7646,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,⟨Z1232,(R (R Z6222 u10 10) u74 74),Z1232,Z1232⟩,⟨Z2160,Z7132,Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z7852,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z656,Z4532,Z656,Z656⟩,⟨Z1446,Z6730,Z1446,Z1446⟩,⟨Z2362,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2362,Z2362⟩,Z3210⟩,⟨⟨Z787,(R Z4794 u8 8),Z787,Z787⟩,⟨Z1630,Z6881,Z1630,Z1630⟩,⟨Z2573,Z7408,Z2573,Z2573⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3803,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5773,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z7022,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2869 56),Z7720,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z401 u104 104),Z4164,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1329,Z6362,Z1329,Z1329⟩,⟨(R u108 Z2253 108),Z7165,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3105⟩,⟨⟨Z686,Z4596,Z686,Z686⟩,⟨Z1513,Z6767,Z1513,Z1513⟩,⟨Z2404,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2404,Z2404⟩,(R u56 Z3266 56)⟩,⟨⟨Z818,(R Z4867 u8 8),Z818,Z818⟩,⟨Z1655,(R (R Z6902 u10 10) u74 74),Z1655,Z1655⟩,⟨(R u52 Z2604 52),(R Z7453 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3488⟩⟩,⟨⟨⟨Z179,Z3864,Z179,Z179⟩,⟨(R u86 Z1137 86),Z6010,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1970 37),(R (R Z7047 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),Z7761,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4260,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1382 91),Z6545,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),(R (R Z7192 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3158⟩,⟨⟨(R Z723 u74 74),Z4676,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u86 Z1540 86),Z6804,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2439,Z7310,Z2439,Z2439⟩,(R u56 Z3284 56)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5082,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1750,Z6922,Z1750,Z1750⟩,⟨(R u52 Z2655 52),Z7502,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z906 u22 22),Z5151,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1761,Z6929,Z1761,Z1761⟩,⟨(R u52 Z2661 52),Z7512,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R u86 Z1147 86),Z6032,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1996 101),Z7058,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2936 121),(R Z7770 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4284,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),Z6559,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R (R Z7200 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3178⟩,⟨⟨Z739,Z4704,Z739,Z739⟩,⟨(R u86 Z1546 86),Z6823,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2450,Z7338,Z2450,Z2450⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z5358,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z6956,Z1818,Z1818⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7545 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4012 u8 8),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1193,Z6168,Z1193,Z1193⟩,⟨Z2122,Z7107,Z2122,Z2122⟩,⟨(R u57 Z2953 57),(R Z7809 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4464,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1404 27),(R Z6622 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,(R (R Z7235 u10 10) u74 74),Z2330,Z2330⟩,Z3198⟩,⟨⟨Z771,(R Z4766 u8 8),Z771,Z771⟩,⟨(R u91 Z1591 91),(R Z6857 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z7385,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3743,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z5671,Z1029,Z1029⟩,⟨(R u37 Z1879 37),Z7000,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u120 120),Z7657,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z352 u69 69),Z4116,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u86 Z1241 86),(R (R Z6232 u10 10) u74 74),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R Z2194 u44 44),Z7140,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4556,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1482 85),Z6742,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2377,(R (R Z7256 u10 10) u74 74),Z2377,Z2377⟩,Z3240⟩,⟨⟨(R Z801 u8 8),(R Z4828 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1641,Z6887,Z1641,Z1641⟩,⟨Z2586,Z7429,Z2586,Z2586⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u86 (R u85 Z1126 85) 86),Z5788,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u101 Z1937 101),Z7030,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2874 56),Z7740,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨(R Z1356 u74 74),Z6456,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2259 108),(R (R Z7173 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z700,Z4620,Z700,Z700⟩,⟨(R Z1526 u22 22),Z6778,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2418,(R (R Z7284 u10 10) u74 74),Z2418,Z2418⟩,(R u56 Z3272 56)⟩,⟨⟨Z823,(R Z4892 u8 8),Z823,Z823⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6908 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2642 u116 116),(R Z7466 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,Z5184,Z911,Z911⟩,⟨Z1773,Z6936,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7525,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1173,Z6060,Z1173,Z1173⟩,⟨(R u101 Z2000 101),Z7076,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2940 121),(R Z7775 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨(R u91 Z1392 91),(R Z6572 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R (R Z7206 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3182⟩,⟨⟨Z753,Z4732,Z753,Z753⟩,⟨(R u27 Z1558 27),Z6829,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),(R Z7354 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z5376,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1824 52),Z6973,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2758,Z7558,Z2758,Z2758⟩⟩,⟨⟨Z300,(R Z4028 u8 8),Z300,Z300⟩,⟨(R u56 Z1208 56),(R (R Z6194 u10 10) u74 74),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2141 u10 10) u44 44),Z7112,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2974 121),(R Z7817 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4504,Z621,Z621⟩,⟨(R u91 Z1424 91),Z6663,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,(R (R Z7239 u10 10) u74 74),Z2348,Z2348⟩,Z3202⟩,⟨⟨Z775,(R Z4781 u8 8),Z775,Z775⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,⟨Z2541,Z7396,Z2541,Z2541⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3752,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u116 116),Z5716,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1889 101),Z7007,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2857 u120 120),(R Z7665 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z384,Z4136,Z384,Z384⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6262 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),(R Z7146 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z673,Z4572,Z673,Z673⟩,⟨Z1500,(R (R Z6749 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2381,(R (R Z7262 u10 10) u74 74),Z2381,Z2381⟩,Z3251⟩,⟨⟨Z809,(R Z4847 u8 8),Z809,Z809⟩,⟨Z1648,(R Z6893 u104 104),Z1648,Z1648⟩,⟨(R Z2590 u116 116),Z7441,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3439⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3841,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z5966,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u101 Z1941 101),(R (R Z7037 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z7746 u104 104),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4220,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1365 27),Z6474,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),(R (R Z7182 u10 10) u74 74),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z707,Z4644,Z707,Z707⟩,⟨Z1530,Z6794,Z1530,Z1530⟩,⟨Z2430,(R (R Z7291 u10 10) u74 74),Z2430,Z2430⟩,Z3276⟩,⟨⟨Z827,Z5015,Z827,Z827⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6914 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7477,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z5276,Z924,Z924⟩,⟨Z1789,Z6943,Z1789,Z1789⟩,⟨Z2700,Z7530,Z2700,Z2700⟩⟩,⟨⟨Z193,(R Z3976 u8 8),Z193,Z193⟩,⟨Z1180,Z6084,Z1180,Z1180⟩,⟨(R u57 Z2076 57),Z7083,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2944 121),Z7788,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4404,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1396 27),Z6596,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z7212 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3187⟩,⟨⟨Z758,(R Z4755 u8 8),Z758,Z758⟩,⟨(R u27 Z1565 27),Z6843,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2468 108),(R Z7362 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,Z5405,Z1001,Z1001⟩,⟨Z1831,Z6979,Z1831,Z1831⟩,⟨(R u86 Z2798 86),Z7566,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4048 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u86 Z1228 86),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u108 Z2154 108),Z7122,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),Z7841,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z647,Z4520,Z647,Z647⟩,⟨(R u91 Z1428 91),Z6721,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R (R Z7245 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3207⟩,⟨⟨Z781,(R Z4789 u8 8),Z781,Z781⟩,⟨Z1626,Z6875,Z1626,Z1626⟩,⟨(R u52 Z2554 52),(R Z7403 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u85 Z1069 85) 86),Z5760,(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u101 Z1894 101),(R Z7013 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),Z7680,(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z391,Z4152,Z391,Z391⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6318 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,Z7161,Z2222,Z2222⟩,(R u108 Z3094 108)⟩,⟨⟨Z680,Z4587,Z680,Z680⟩,⟨Z1507,(R (R Z6761 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2392,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2392,Z2392⟩,Z3263⟩,⟨⟨Z814,(R Z4861 u8 8),Z814,Z814⟩,⟨Z1652,Z6899,Z1652,Z1652⟩,⟨Z2594,Z7450,Z2594,Z2594⟩,Z3456⟩⟩,⟨⟨⟨Z174,Z3860,Z174,Z174⟩,⟨(R u86 Z1134 86),Z5990,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1961 37),(R (R Z7042 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2924 57),Z7757,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4244,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R Z6537 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),(R (R Z7187 u10 10) u74 74),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z719 u74 74),Z4664,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u86 Z1537 86),Z6800,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2435,Z7301,Z2435,Z2435⟩,(R u56 Z3281 56)⟩,⟨⟨(R u65 Z859 65),Z5077,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1735 u38 38),Z6918,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7486,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z928 86),Z5341,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1813,Z6949,Z1813,Z1813⟩,⟨(R u101 Z2734 101),Z7538,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,(R Z3996 u8 8),Z247,Z247⟩,⟨Z1184,Z6130,Z1184,Z1184⟩,⟨(R u121 Z2102 121),Z7089,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),Z7796,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4428,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1400 27),(R Z6608 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R (R Z7228 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3194⟩,⟨⟨Z764,(R Z4761 u8 8),Z764,Z764⟩,⟨(R u91 Z1584 91),(R Z6848 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,(R Z7374 u104 104),Z2477,Z2477⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z5550,Z1016,Z1016⟩,⟨Z1848,(R Z6993 u104 104),Z1848,Z1848⟩,⟨(R u56 Z2811 56),Z7647,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z347 u69 69),Z4088,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1233,(R (R Z6224 u10 10) u74 74),Z1233,Z1233⟩,⟨(R Z2168 u74 74),Z7134,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2982 121)⟩,⟨⟨Z657,Z4536,Z657,Z657⟩,⟨Z1447,Z6734,Z1447,Z1447⟩,⟨Z2365,(R (R Z7251 u10 10) u74 74),Z2365,Z2365⟩,Z3211⟩,⟨⟨Z789,(R Z4796 u8 8),Z789,Z789⟩,⟨Z1631,Z6882,Z1631,Z1631⟩,⟨Z2574,Z7424,Z2574,Z2574⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3805,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z5774,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u101 Z1899 101),Z7024,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R Z7733 u104 104),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R Z402 u104 104),Z4168,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1330 u10 10),(R Z6370 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2254 108),Z7166,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z687,Z4600,Z687,Z687⟩,⟨Z1519,Z6769,Z1519,Z1519⟩,⟨Z2405,(R (R Z7278 u10 10) u74 74),Z2405,Z2405⟩,Z3267⟩,⟨⟨Z819,(R Z4869 u8 8),Z819,Z819⟩,⟨Z1656,(R (R Z6903 u10 10) u74 74),Z1656,Z1656⟩,⟨Z2632,Z7460,Z2632,Z2632⟩,Z3491⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨(R u86 Z1138 86),Z6018,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z1971 37),(R (R Z7050 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),Z7762,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4264,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1383 91),Z6546,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),(R (R Z7193 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3168⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨(R u86 Z1541 86),Z6805,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2443,(R Z7312 u104 104),Z2443,Z2443⟩,Z3291⟩,⟨⟨Z883,Z5083,Z883,Z883⟩,⟨Z1754,Z6923,Z1754,Z1754⟩,⟨(R u52 Z2657 52),Z7503,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z5154,Z907,Z907⟩,⟨Z1762,Z6932,Z1762,Z1762⟩,⟨(R u52 Z2662 52),Z7516,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z186,Z3876,Z186,Z186⟩,⟨Z1148,(R (R Z6034 u10 10) u74 74),Z1148,Z1148⟩,⟨(R u101 Z1997 101),Z7068,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2937 121),(R Z7771 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4292,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1389 91),Z6562,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R (R Z7203 u10 10) u74 74),Z2276,Z2276⟩,Z3179⟩,⟨⟨Z742,Z4708,Z742,Z742⟩,⟨Z1549,Z6824,Z1549,Z1549⟩,⟨Z2451,Z7341,Z2451,Z2451⟩,Z3300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),Z5363,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1819,Z6957,Z1819,Z1819⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7552,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4016 u8 8),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1194,(R (R Z6174 u10 10) u74 74),Z1194,Z1194⟩,⟨Z2134,Z7108,Z2134,Z2134⟩,⟨(R u57 Z2954 57),(R Z7811 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4468,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1421 91),(R Z6624 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,(R (R Z7236 u10 10) u74 74),Z2341,Z2341⟩,Z3199⟩,⟨⟨Z772,(R Z4767 u8 8),Z772,Z772⟩,⟨(R u91 Z1592 91),(R Z6858 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z7387,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1032,Z5674,Z1032,Z1032⟩,⟨(R u37 Z1880 37),(R Z7001 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2854 u120 120),Z7658,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨Z1244,Z6245,Z1244,Z1244⟩,⟨(R u108 Z2197 108),Z7142,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4560,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1487 85),Z6745,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2378,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2378,Z2378⟩,Z3241⟩,⟨⟨Z805,(R Z4836 u8 8),Z805,Z805⟩,⟨Z1642,Z6889,Z1642,Z1642⟩,⟨Z2587,Z7431,Z2587,Z2587⟩,Z3433⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨(R u86 (R u85 Z1127 85) 86),Z5850,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1938 101),Z7034,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2875 56),(R Z7742 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u1 Z417 1),Z4204,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1357 u74 74),Z6460,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2260 108),(R (R Z7177 u10 10) u74 74),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z701,Z4624,Z701,Z701⟩,⟨Z1527,(R Z6785 u104 104),Z1527,Z1527⟩,⟨Z2424,(R (R Z7285 u10 10) u74 74),Z2424,Z2424⟩,(R u56 Z3273 56)⟩,⟨⟨Z824,(R Z4901 u8 8),Z824,Z824⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u116 116),(R Z7467 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,Z5199,Z913,Z913⟩,⟨Z1786,(R Z6938 u104 104),Z1786,Z1786⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7526,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨Z190,Z3881,Z190,Z190⟩,⟨(R u85 Z1176 85),(R Z6070 u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u56 Z2028 56),Z7077,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2941 121),Z7784,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z570,Z4312,Z570,Z570⟩,⟨(R u91 Z1393 91),Z6580,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3183⟩,⟨⟨Z754,(R Z4741 u8 8),Z754,Z754⟩,⟨(R u27 Z1559 27),Z6839,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z7357,Z2464,Z2464⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z5379,Z985,Z985⟩,⟨Z1825,(R Z6974 u104 104),Z1825,Z1825⟩,⟨(R u56 Z2764 56),Z7560,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4032 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1210 56),(R (R Z6198 u10 10) u74 74),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7113,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2975 121),Z7834,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z640,Z4508,Z640,Z640⟩,⟨(R u91 Z1425 91),Z6684,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z7240 u10 10) u74 74) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3203⟩,⟨⟨Z776,(R Z4786 u8 8),Z776,Z776⟩,⟨Z1620,Z6871,Z1620,Z1620⟩,⟨(R u52 Z2544 52),Z7399,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3754,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1039 u116 116),Z5735,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1890 101),Z7008,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2858,Z7673,Z2858,Z2858⟩⟩,⟨⟨Z385,Z4140,Z385,Z385⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6264 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),(R Z7151 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z674,Z4580,Z674,Z674⟩,⟨Z1501,(R (R Z6752 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2382,(R (R Z7263 u10 10) u74 74),Z2382,Z2382⟩,Z3257⟩,⟨⟨Z811,(R Z4848 u8 8),Z811,Z811⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,⟨(R Z2591 u116 116),(R Z7445 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3441⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3854,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z5976,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R Z1957 u104 104),(R (R Z7038 u10 10) u74 74),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u56 Z2879 56),(R Z7747 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z455 u74 74),Z4224,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1372 27),Z6512,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2264 108),(R (R Z7183 u10 10) u74 74),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z712,Z4648,Z712,Z712⟩,⟨(R u86 Z1534 86),Z6795,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2431,(R (R Z7292 u10 10) u74 74),Z2431,Z2431⟩,(R u56 Z3278 56)⟩,⟨⟨Z828,Z5020,Z828,Z828⟩,⟨Z1712,(R (R Z6915 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u52 Z2649 52),Z7478,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z5282,Z925,Z925⟩,⟨Z1791,Z6945,Z1791,Z1791⟩,⟨(R Z2722 u21 21),(R Z7531 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3980 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1181,Z6092,Z1181,Z1181⟩,⟨(R u121 Z2093 121),Z7084,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z7789,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4412,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1397 27),Z6598,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R Z7213 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3188⟩,⟨⟨Z759,(R Z4757 u8 8),Z759,Z759⟩,⟨(R u27 Z1570 27),Z6845,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,Z7367,Z2471,Z2471⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z1002 52),Z5409,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1834 52),Z6980,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2800 u120 120),Z7643,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z326,Z4052,Z326,Z326⟩,⟨(R u86 Z1229 86),(R (R Z6214 u10 10) u74 74),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u108 Z2155 108),(R Z7129 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),Z7846,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z648,Z4524,Z648,Z648⟩,⟨(R u91 Z1429 91),Z6726,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2359,(R (R Z7247 u10 10) u74 74),Z2359,Z2359⟩,Z3208⟩,⟨⟨Z783,(R Z4792 u8 8),Z783,Z783⟩,⟨Z1628,Z6876,Z1628,Z1628⟩,⟨(R u52 Z2557 52),Z7405,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z5762,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u101 Z1895 101),(R Z7014 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7685,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z393,Z4156,Z393,Z393⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6328,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),Z7162,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z681,Z4588,Z681,Z681⟩,⟨Z1510,(R (R Z6762 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2401,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2401,Z2401⟩,Z3264⟩,⟨⟨Z815,(R Z4862 u8 8),Z815,Z815⟩,⟨Z1653,Z6900,Z1653,Z1653⟩,⟨(R u52 Z2597 52),Z7451,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3469⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R u86 Z1135 86),(R Z5998 u104 104),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1962 37),(R (R Z7043 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),Z7758,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4248,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R Z6538 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),(R (R Z7190 u10 10) u74 74),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z721,Z4668,Z721,Z721⟩,⟨Z1538,Z6801,Z1538,Z1538⟩,⟨Z2437,Z7304,Z2437,Z2437⟩,(R u56 Z3282 56)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5078,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1736,Z6920,Z1736,Z1736⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7487,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z5342,Z933,Z933⟩,⟨Z1814,(R Z6951 u104 104),Z1814,Z1814⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7540 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4000 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1187 85),(R Z6138 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z7090,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),(R Z7803 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4432,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),(R Z6610 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R Z7229 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3195⟩,⟨⟨Z765,(R Z4762 u8 8),Z765,Z765⟩,⟨(R u91 Z1585 91),Z6850,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2480 108),(R Z7375 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1021,Z5611,Z1021,Z1021⟩,⟨(R u108 Z1853 108),Z6996,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2813 56),Z7649,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z348 u69 69),Z4096,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1235,(R (R Z6225 u10 10) u74 74),Z1235,Z1235⟩,⟨Z2170,Z7135,Z2170,Z2170⟩,Z2998⟩,⟨⟨Z660,Z4544,Z660,Z660⟩,⟨(R Z1469 u21 21),Z6736,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,(R (R Z7252 u10 10) u74 74),Z2368,Z2368⟩,Z3233⟩,⟨⟨Z790,(R Z4797 u8 8),Z790,Z790⟩,⟨Z1632,Z6883,Z1632,Z1632⟩,⟨Z2577,Z7425,Z2577,Z2577⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u85 Z1123 85) 86),Z5776,(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u101 Z1901 101),Z7025,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7735,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R Z403 u104 104),Z4172,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1331 u10 10),(R Z6371 u104 104),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2255 108),Z7170,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z691,Z4604,Z691,Z691⟩,⟨(R Z1521 u22 22),Z6770,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2406,(R (R Z7280 u10 10) u74 74),Z2406,Z2406⟩,(R u56 Z3269 56)⟩,⟨⟨Z820,(R Z4874 u8 8),Z820,Z820⟩,⟨Z1657,(R (R Z6905 u10 10) u74 74),Z1657,Z1657⟩,⟨Z2633,(R Z7462 u104 104),Z2633,Z2633⟩,Z3495⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨(R u86 Z1139 86),Z6024,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u37 Z1972 37),(R (R Z7051 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),Z7766,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4272,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1384 91),Z6552,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3172⟩,⟨⟨Z726,Z4688,Z726,Z726⟩,⟨Z1542,Z6819,Z1542,Z1542⟩,⟨Z2444,Z7315,Z2444,Z2444⟩,Z3293⟩,⟨⟨Z898,Z5085,Z898,Z898⟩,⟨Z1758,(R Z6924 u104 104),Z1758,Z1758⟩,⟨(R u56 (R u52 Z2658 52) 56),(R Z7504 u104 104),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z908 u22 22),Z5156,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1763,Z6934,Z1763,Z1763⟩,⟨(R u52 Z2663 52),Z7522,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨Z1158,Z6044,Z1158,Z1158⟩,⟨(R u101 Z1998 101),Z7071,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),(R Z7773 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4296,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z6564,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z7204 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3180⟩,⟨⟨Z751,Z4724,Z751,Z751⟩,⟨Z1553,Z6826,Z1553,Z1553⟩,⟨Z2455,Z7343,Z2455,Z2455⟩,Z3302⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨(R u91 Z971 91),Z5366,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1821 52),Z6958,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7554,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4020 u8 8),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1199,(R (R Z6177 u10 10) u74 74),Z1199,Z1199⟩,⟨(R Z2138 u44 44),Z7109,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2956 57),(R Z7815 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4472,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1422 91),Z6656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R (R Z7237 u10 10) u74 74),Z2342,Z2342⟩,Z3200⟩,⟨⟨Z773,(R Z4768 u8 8),Z773,Z773⟩,⟨(R u91 Z1596 91),(R Z6860 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z7389,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1036,Z5677,Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z7004,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2855 u120 120),(R Z7661 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z381,Z4124,Z381,Z381⟩,⟨(R Z1252 u120 120),Z6246,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2198 108),Z7143,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z670 u69 69),Z4564,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1493 85),Z6746,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2379,(R (R Z7259 u10 10) u74 74),Z2379,Z2379⟩,Z3245⟩,⟨⟨Z806,(R Z4838 u8 8),Z806,Z806⟩,⟨Z1646,Z6891,Z1646,Z1646⟩,⟨(R Z2588 u116 116),Z7432,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3434⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3835,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z5866,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u101 Z1939 101),Z7035,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R Z7743 u104 104),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R u1 Z424 1),Z4212,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1358 u74 74),(R Z6462 u104 104),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2261 108),(R (R Z7178 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨(R u86 Z1528 86),Z6788,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2427,(R (R Z7286 u10 10) u74 74),Z2427,Z2427⟩,Z3274⟩,⟨⟨Z825,Z4942,Z825,Z825⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6911 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2645 u116 116),Z7474,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z920 86),Z5202,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1787,Z6940,Z1787,Z1787⟩,⟨(R u52 Z2667 52),Z7528,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨(R u85 Z1177 85),(R Z6072 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7079,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),Z7785,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4380,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1394,Z6590,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z7209 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3184⟩,⟨⟨Z755,(R Z4751 u8 8),Z755,Z755⟩,⟨(R u27 Z1560 27),(R Z6840 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,Z7359,Z2465,Z2465⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5380,Z989,Z989⟩,⟨(R u52 Z1828 52),Z6976,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7564,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4040 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 Z1219 56),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2144 108),Z7115,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2976 121),Z7836,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z642,Z4512,Z642,Z642⟩,⟨(R u91 Z1426 91),Z6704,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z7242 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3204⟩,⟨⟨Z777,(R Z4787 u8 8),Z777,Z777⟩,⟨Z1621,Z6872,Z1621,Z1621⟩,⟨(R u52 Z2552 52),Z7400,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u116 116),Z5736,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1891 101),(R Z7010 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7675,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z387,Z4144,Z387,Z387⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6296,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),Z7158,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z675,Z4584,Z675,Z675⟩,⟨Z1503,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1503,Z1503⟩,⟨Z2388,(R (R Z7264 u10 10) u74 74),Z2388,Z2388⟩,Z3259⟩,⟨⟨Z812,(R Z4857 u8 8),Z812,Z812⟩,⟨Z1650,Z6896,Z1650,Z1650⟩,⟨Z2592,Z7447,Z2592,Z2592⟩,Z3443⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3858,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1132 86),Z5982,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u37 Z1959 37),(R (R Z7039 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2915 57),Z7754,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z512,Z4228,Z512,Z512⟩,⟨(R u27 Z1377 27),Z6534,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),(R (R Z7185 u10 10) u74 74),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z713,Z4652,Z713,Z713⟩,⟨(R u86 Z1535 86),Z6796,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2432,Z7296,Z2432,Z2432⟩,(R u56 Z3279 56)⟩,⟨⟨Z829,Z5066,Z829,Z829⟩,⟨Z1726,(R (R Z6916 u10 10) u74 74),Z1726,Z1726⟩,⟨(R u52 Z2650 52),Z7480,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z926 86),Z5333,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1799,Z6947,Z1799,Z1799⟩,⟨(R u101 Z2729 101),Z7536,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3984 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,Z6096,Z1182,Z1182⟩,⟨(R u121 Z2096 121),Z7085,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z7794,Z2946,Z2946⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4420,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),Z6600,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R (R Z7214 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3192⟩,⟨⟨Z760,(R Z4758 u8 8),Z760,Z760⟩,⟨(R u27 Z1572 27),Z6846,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2473 108),(R Z7371 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z1005 52),Z5415,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1837 52),Z6982,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2806,(R Z7644 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,⟨(R u86 Z1230 86),(R (R Z6221 u10 10) u74 74),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u108 Z2157 108),Z7131,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),Z7847,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z654,Z4528,Z654,Z654⟩,⟨(R u91 Z1430 91),Z6728,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2361,(R (R Z7248 u10 10) u74 74),Z2361,Z2361⟩,Z3209⟩,⟨⟨Z784,(R Z4793 u8 8),Z784,Z784⟩,⟨Z1629,Z6877,Z1629,Z1629⟩,⟨Z2560,Z7406,Z2560,Z2560⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 (R u85 Z1073 85) 86),Z5767,(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u101 Z1896 101),(R Z7015 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7691,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z396,Z4160,Z396,Z396⟩,⟨Z1307,Z6332,Z1307,Z1307⟩,⟨(R u108 Z2252 108),Z7164,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z685,Z4592,Z685,Z685⟩,⟨Z1512,(R (R Z6763 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2403,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2403,Z2403⟩,Z3265⟩,⟨⟨Z817,(R Z4863 u8 8),Z817,Z817⟩,⟨Z1654,(R (R Z6901 u10 10) u74 74),Z1654,Z1654⟩,⟨(R u52 Z2600 52),Z7452,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3472⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,⟨(R u86 Z1136 86),(R Z6000 u104 104),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1969 37),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),Z7760,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4252,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1381 91),(R Z6540 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),(R (R Z7191 u10 10) u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3155⟩,⟨⟨(R Z722 u74 74),Z4672,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1539,Z6803,Z1539,Z1539⟩,⟨Z2438,Z7309,Z2438,Z2438⟩,Z3283⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5081,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1737 u38 38),Z6921,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7488,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5349,Z936,Z936⟩,⟨Z1815,Z6953,Z1815,Z1815⟩,⟨(R u101 Z2738 101),(R Z7541 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4004 u8 8),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u85 Z1189 85),Z6158,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2112,Z7092,Z2112,Z2112⟩,⟨(R u57 Z2951 57),(R Z7805 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z608,Z4436,Z608,Z608⟩,⟨(R u27 Z1402 27),(R Z6618 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2325,Z2325⟩,Z3196⟩,⟨⟨Z768,(R Z4763 u8 8),Z768,Z768⟩,⟨(R u91 Z1586 91),Z6851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2485 u104 104),(R Z7376 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3337⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3724,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1026,Z5616,Z1026,Z1026⟩,⟨(R u108 Z1859 108),Z6998,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2815 56),Z7650,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z349 u69 69),Z4104,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u86 Z1238 86),(R (R Z6228 u10 10) u74 74),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2181,Z7136,Z2181,Z2181⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z665 u69 69),Z4548,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1470,Z6738,Z1470,Z1470⟩,⟨Z2374,(R (R Z7254 u10 10) u74 74),Z2374,Z2374⟩,Z3234⟩,⟨⟨Z793,(R Z4826 u8 8),Z793,Z793⟩,⟨Z1635,(R (R Z6884 u10 10) u74 74),Z1635,Z1635⟩,⟨Z2584,(R Z7426 u104 104),Z2584,Z2584⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z5778,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7028,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7738,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R Z404 u104 104),Z4180,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1354 u74 74),Z6390,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2256 108),Z7171,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z694 u10 10),Z4612,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1524 u22 22),(R Z6771 u104 104),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2408,(R (R Z7281 u10 10) u74 74),Z2408,Z2408⟩,Z3270⟩,⟨⟨Z821,(R Z4887 u8 8),Z821,Z821⟩,⟨Z1658,(R (R Z6906 u10 10) u74 74),Z1658,Z1658⟩,⟨Z2639,(R Z7463 u104 104),Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,⟨(R u86 Z1140 86),Z6026,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u37 Z1973 37),Z7054,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),Z7767,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4276,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1385 91),Z6557,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),(R (R Z7196 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3173⟩,⟨⟨Z728,Z4692,Z728,Z728⟩,⟨(R u86 Z1543 86),Z6820,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2445,Z7333,Z2445,Z2445⟩,Z3294⟩,⟨⟨(R Z904 u22 22),Z5141,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1759,Z6926,Z1759,Z1759⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7509,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25378 ok25378)
